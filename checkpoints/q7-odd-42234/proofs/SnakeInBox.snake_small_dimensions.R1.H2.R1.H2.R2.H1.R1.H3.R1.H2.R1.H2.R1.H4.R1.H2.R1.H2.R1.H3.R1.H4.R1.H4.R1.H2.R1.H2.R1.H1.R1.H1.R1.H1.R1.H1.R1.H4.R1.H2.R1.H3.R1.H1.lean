import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2463183 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129722695761) (lf 155653) (lf 155653)) (node (lf 123708011454621) (lf 14227767313) (lf 123708011454621) (lf 123708011454621)) (lf 104466155389082) (lf 8265082710607389065360)) (node (node (lf 918828892453732484) (lf 3195139) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663433) (lf 131953878499386) (lf 26940786663433) (lf 26940786663433)) (lf 35738356260897) (lf 53332555816989)) (node (node (lf 117110136316053) (lf 3178813) (lf 117110136316053) (lf 117110136316053)) (lf 3288719403) (lf 125907840311491) (lf 9445746397715736690848)) (node (node (lf 981886983952629915) (lf 14227767301) (lf 981886983952629915) (lf 981886983952629915)) (lf 270246767524986916) (lf 1053955576194228418) (lf 128108407095464))) (node (node (node (lf 1597603) (lf 132507057856689) (lf 1597603) (lf 1597603)) (node (lf 6644129827) (lf 1032209) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 51132995510293)) (node (node (lf 1433759) (lf 3326221) (lf 1433759) (lf 1433759)) (node (lf 128105521160357) (lf 123158724870216) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744801) (lf 105181121517887267174711324)) (node (node (lf 18143619768341) (lf 3195211) (lf 18143619768341) (lf 18143619768341)) (lf 16040452267) (lf 598087) (lf 468429893160960036)) (node (node (lf 12684861595) (lf 1032197) (lf 12684861595) (lf 12684861595)) (lf 1515687) (lf 15906480331) (lf 68727060930605))) (node (node (node (lf 1122439) (lf 679987) (lf 1122439) (lf 1122439)) (node (lf 88255274378863047984037892) (lf 98967321215016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472885) (lf 6308905030)) (node (node (lf 3422724115) (lf 3195163) (lf 3422724115) (lf 3422724115)) (node (lf 129205167038635) (lf 125358956118106) (lf 129205167038635) (lf 129205167038635)) (lf 4765294659) (lf 8523604047)) (node (node (lf 101715631349909) (lf 3178861) (lf 101715631349909) (lf 101715631349909)) (lf 91882494649641645356941328) (lf 468418346611146760) (lf 60480119652422)) (node (node (lf 3468267126628559306774) (lf 13422362631) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 66524816023577) (lf 14027448523) (lf 139104396091621))) (node (node (node (lf 237573) (lf 69826438225983) (lf 237573) (lf 237573)) (node (lf 8412526040113556504708) (lf 116560312827956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956063) (lf 51133398278171)) (node (node (lf 46732801122323) (lf 3309863) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315267629) (lf 15301853284) (lf 7315267629) (lf 7315267629)) (lf 55530236715075) (lf 436900847076114464)) (node (node (lf 10404224882845128286226) (lf 139269) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3959857203) (lf 8560262142083443753096) (lf 66528037642341)) (node (node (lf 53330676293663) (lf 16912449543) (lf 53330676293663) (lf 53330676293663)) (lf 34638710399003) (lf 53331750395977) (lf 7584210991)))) (node (node (node (node (lf 286739) (lf 508967238280806448) (lf 286739) (lf 286739)) (node (lf 8265006124671624773776) (lf 15033171985) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738222026781) (lf 6107603027)) (node (node (lf 253959) (lf 3293443) (lf 253959) (lf 253959)) (node (lf 57727649128485) (lf 109964048269376) (lf 57727649128485) (lf 57727649128485)) (lf 35738221944865) (lf 68725718605901)) (node (node (lf 7822230220957683957892) (lf 3211583) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228243499) (lf 125908377215173) (lf 6778806307)) (node (node (lf 2214830107) (lf 15033171973) (lf 2214830107) (lf 2214830107)) (lf 270246767524872212) (lf 5167996997) (lf 130307900137643))) (node (node (node (lf 172037) (lf 141303419314385) (lf 172037) (lf 172037)) (node (lf 11476983971) (lf 102264782405656) (lf 11476983971) (lf 11476983971)) (lf 95509714816837451367415836) (lf 414377900465750036)) (node (node (lf 1187857) (lf 3260687) (lf 1187857) (lf 1187857)) (node (lf 8560081976655523119240) (lf 13422755912) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728433) (lf 69825498701915)) (node (node (lf 31337759301641) (lf 3211601) (lf 31337759301641) (lf 31337759301641)) (lf 8781505959783715651750) (lf 113812943986883) (lf 130307766132901)) (node (node (lf 846764701413228692) (lf 1105937) (lf 846764701413228692) (lf 846764701413228692)) (lf 1564823) (lf 1062963875027697860) (lf 13429734148748914294828))) (node (node (node (lf 1122313) (lf 8389492828) (lf 1122313) (lf 1122313)) (node (lf 99517145063587) (lf 116559507521576) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971869) (lf 51682550005782)) (node (node (lf 5570224147) (lf 3211553) (lf 5570224147) (lf 5570224147)) (node (lf 129205167022243) (lf 138553095848026) (lf 129205167022243) (lf 129205167022243)) (lf 5033746499) (lf 123710025195679)) (node (node (lf 119309428072601) (lf 3342701) (lf 119309428072601) (lf 119309428072601)) (lf 106114751783081) (lf 119310502125705) (lf 60479716769830)) (node (node (lf 14966595743) (lf 14630469639) (lf 14966595743) (lf 14966595743)) (lf 12953526453) (lf 13893198023) (lf 139104396091565))) (node (node (node (lf 630813) (lf 69826371108926) (lf 630813) (lf 630813)) (node (lf 3154452519) (lf 15704948788) (lf 3154452519) (lf 3154452519)) (lf 11732696719620923932702) (lf 423388948615217178)) (node (node (lf 46732801187861) (lf 3309867) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686315) (lf 1917054) (lf 11879686315) (lf 11879686315)) (lf 46734412161093) (lf 141302345490649)) (node (node (lf 87421711769747) (lf 10200743941) (lf 87421711769747) (lf 87421711769747)) (lf 3959840787) (lf 1486237360290619458) (lf 66527500738601)) (node (node (lf 53330676293657) (lf 10200743953) (lf 53330676293657) (lf 53330676293657)) (lf 279256166205636634) (lf 101553310987325458780586000) (lf 8523735087)))) (node (node (node (node (lf 1204357) (lf 132507192107217) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 1916945) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 680003)) (node (node (lf 647215) (lf 3211529) (lf 647215) (lf 647215)) (node (lf 3837174995301750325256) (lf 125357211287616) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292768064398032928) (lf 53332555767837)) (node (node (lf 2080563219) (lf 3350935) (lf 2080563219) (lf 2080563219)) (lf 7449600047) (lf 8412670170696942895236) (lf 59930162520133)) (node (node (lf 2214830101) (lf 1916933) (lf 2214830101) (lf 2214830101)) (lf 846777897163456660) (lf 6241787981) (lf 1071986469458493610))) (node (node (node (lf 1220741) (lf 9445818464107210014928) (lf 1220741) (lf 1220741)) (node (lf 55528088969251) (lf 119856968712216) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472891) (lf 118761551593620)) (node (node (lf 663569) (lf 3195157) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 123159530176596) (lf 1400875) (lf 1400875)) (lf 141300197630113) (lf 6510338079)) (node (node (lf 252219172996694024) (lf 3178845) (lf 252219172996694024) (lf 252219172996694024)) (lf 62126769446959) (lf 1646665) (lf 129757943210148)) (node (node (lf 4228128799) (lf 11274616839) (lf 4228128799) (lf 4228128799)) (lf 35737953542185) (lf 6376005711) (lf 139104396091627))) (node (node (node (lf 79791760605864921497911300) (lf 68726725247036) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125906229436579) (lf 15704850472) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401632412) (lf 123709622395033)) (node (node (lf 10134659219) (lf 3326241) (lf 10134659219) (lf 10134659219)) (node (lf 1053944578930204834) (lf 131956428636256) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6644392003) (lf 122610177917086)) (node (node (lf 7969822186296669536392) (lf 3309935) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 132503030833321) (lf 128106595131529) (lf 7047258185)) (node (node (lf 12819095703) (lf 15301640199) (lf 12819095703) (lf 12819095703)) (lf 12953526425) (lf 16040714439) (lf 9298240007368016167084))) (node (node (node (lf 1417361) (lf 141304224555201) (lf 1417361) (lf 1417361)) (node (lf 11342766243) (lf 12080627764) (lf 11342766243) (lf 11342766243)) (lf 106115691405471) (lf 14899962058)) (node (node (lf 86321931657363) (lf 3309873) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686309) (lf 16912449656) (lf 11879686309) (lf 11879686309)) (lf 97926090784102505085681668) (lf 141302345490593)) (node (node (lf 120407060603027) (lf 12080021509) (lf 120407060603027) (lf 120407060603027)) (lf 31339638579237) (lf 120410282221763) (lf 62129453998121)) (node (node (lf 88521357631641) (lf 12080021521) (lf 88521357631641) (lf 88521357631641)) (lf 105016045559979) (lf 123709085573325) (lf 131957436268750)))) (node (node (node (node (lf 1335431) (lf 141303419363537) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 983057) (lf 2886000675) (lf 2886000675)) (lf 35738221977629) (lf 1744981)) (node (node (lf 1695889) (lf 3195149) (lf 1695889) (lf 1695889)) (node (lf 128104447402149) (lf 138551351017536) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744829) (lf 68725718556701)) (node (node (lf 10671562903) (lf 3260741) (lf 10671562903) (lf 10671562903)) (lf 12819243183) (lf 4899528771) (lf 59930430971941)) (node (node (lf 6241361941) (lf 983045) (lf 6241361941) (lf 6241361941)) (lf 103366241058964) (lf 7315628109) (lf 68727060930661))) (node (node (node (lf 73735) (lf 9445818464106941382832) (lf 73735) (lf 73735)) (node (lf 55528357437477) (lf 131951596797976) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021037) (lf 118761551593620)) (node (node (lf 1712273) (lf 3211543) (lf 1712273) (lf 1712273)) (node (lf 102816082665643) (lf 14228062292) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595480224) (lf 8523604059)) (node (node (lf 88520954929289) (lf 3342685) (lf 88520954929289) (lf 88520954929289)) (lf 62126769446953) (lf 44535120437257) (lf 7449944135)) (node (node (lf 6375596059) (lf 12482723847) (lf 6375596059) (lf 6375596059)) (lf 66524279119913) (lf 6375989319) (lf 130307900350669))) (node (node (node (lf 7379454313395251101828) (lf 17181941948) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125906229502117) (lf 11275321384) (lf 125906229502117) (lf 125906229502117)) (lf 35738356244527) (lf 123159866572952)) (node (node (lf 1220629) (lf 3309861) (lf 1220629) (lf 1220629)) (node (lf 3020251173) (lf 15705342052) (lf 3020251173) (lf 3020251173)) (lf 13624729795) (lf 53332689952801)) (node (node (lf 50031738724379) (lf 57349) (lf 50031738724379) (lf 50031738724379)) (lf 8855234388183685070992) (lf 7969930299079227113608) (lf 7584161833)) (node (node (lf 1318945) (lf 16107044871) (lf 1318945) (lf 1318945)) (lf 101716973658265) (lf 53331750412365) (lf 9298240007367613317292))) (node (node (node (lf 1679493) (lf 141304157438144) (lf 1679493) (lf 1679493)) (node (lf 1384489) (lf 119859250413626) (lf 1384489) (lf 1384489)) (lf 12819325087) (lf 122060489179290)) (node (node (lf 117108525670547) (lf 3211577) (lf 117108525670547) (lf 117108525670547)) (lf 15906218149) (lf 112713432342723) (lf 1153045214564909264)) (node (node (lf 120409073901723) (lf 12885426181) (lf 120409073901723) (lf 120409073901723)) (lf 29140480991253) (lf 129206509461699) (lf 128108474212521)) (node (node (lf 123705863954585) (lf 12885426193) (lf 123705863954585) (lf 123705863954585)) (lf 104466222637226) (lf 123709085556937) (lf 1974385))))) (node (node (node (node (node (lf 286725) (lf 62129722499121) (lf 286725) (lf 286725)) (node (lf 123708011454617) (lf 14228267092) (lf 123708011454617) (lf 123708011454617)) (lf 1548349) (lf 8855378520966094717072)) (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (node (lf 31338833174537) (lf 12483231802) (lf 31338833174537) (lf 31338833174537)) (lf 35738356228129) (lf 51133398294605)) (node (node (lf 117110136348821) (lf 3277117) (lf 117110136348821) (lf 117110136348821)) (lf 3288719399) (lf 125908377182403) (lf 1153045214162190496)) (node (node (lf 981886983818403986) (lf 14228168788) (lf 981886983818403986) (lf 981886983818403986)) (lf 270246767524986900) (lf 1053962173398221003) (lf 131957033337000))) (node (node (node (lf 873787397950718084) (lf 141303419347153) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3615787041520735256611) (lf 1187966) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570810909) (lf 50583239802948)) (node (node (lf 1695903) (lf 3162383) (lf 1695903) (lf 1695903)) (node (lf 128105521225897) (lf 125357748158536) (lf 128105521225897) (lf 128105521225897)) (lf 106115557171361) (lf 1826911)) (node (node (lf 13745439023113) (lf 3244363) (lf 13745439023113) (lf 13745439023113)) (lf 12819226791) (lf 5302181955) (lf 486444291670442020)) (node (node (lf 10805813397) (lf 1089662) (lf 10805813397) (lf 10805813397)) (lf 1515671) (lf 14027432133) (lf 68726792429645))) (node (node (node (lf 1237127) (lf 6577340466) (lf 1237127) (lf 1237127)) (node (lf 88255274414894044026257412) (lf 102265856147496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139101174472877) (lf 6308904982)) (node (node (lf 5570207763) (lf 3244315) (lf 5570207763) (lf 5570207763)) (node (lf 102816082649251) (lf 15705260122) (lf 102816082649251) (lf 102816082649251)) (lf 5033730115) (lf 8523603999)) (node (node (lf 119307817394325) (lf 3195245) (lf 119307817394325) (lf 119307817394325)) (lf 97318524526761) (lf 119310502125765) (lf 60480119652390)) (node (node (lf 10805829787) (lf 13422878792) (lf 10805829787) (lf 10805829787)) (lf 66524279021593) (lf 14027448519) (lf 132507057823949))) (node (node (node (lf 368645) (lf 8523726942) (lf 368645) (lf 368645)) (node (lf 8412526040113757855876) (lf 119858847760436) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705583) (lf 52232909905947)) (node (node (lf 29139004497941) (lf 3162411) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009381) (lf 16108044400) (lf 4094009381) (lf 4094009381)) (lf 46734412128323) (lf 53332622835744)) (node (node (lf 10404368998033204142098) (lf 1187845) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3557187619) (lf 1663051) (lf 62129454227529)) (node (node (lf 35736342732825) (lf 16912539772) (lf 35736342732825) (lf 35736342732825)) (lf 33539064487963) (lf 62127843418185) (lf 69826572574799)))) (node (node (node (node (lf 548883) (lf 508967238012370992) (lf 548883) (lf 548883)) (node (lf 8265006124671624741008) (lf 15033573472) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723839311931) (lf 5704933443)) (node (node (lf 647175) (lf 3326211) (lf 647175) (lf 647175)) (node (lf 2066251531580122365960) (lf 116561118134336) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 292768064666533936) (lf 68725718605853)) (node (node (lf 1237015) (lf 3244351) (lf 1237015) (lf 1237015)) (lf 7449468971) (lf 125908377247941) (lf 811075)) (node (node (lf 1946378261) (lf 15033475168) (lf 1946378261) (lf 1946378261)) (lf 103916265447589) (lf 6241755211) (lf 131407411765419))) (node (node (node (lf 303109) (lf 141303419314353) (lf 303109) (lf 303109)) (node (lf 93469629776035) (lf 105563317338136) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187765) (lf 50583239688212)) (node (node (lf 139273) (lf 3293455) (lf 139273) (lf 139273)) (node (lf 8560118005452542083208) (lf 138551887888456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728417) (lf 53332690034719)) (node (node (lf 18143619751945) (lf 3244369) (lf 18143619751945) (lf 18143619751945)) (lf 1450033) (lf 109964519030918) (lf 128108474179749)) (node (node (lf 1302559) (lf 1187975) (lf 1302559) (lf 1302559)) (lf 1368215) (lf 1695823) (lf 13429788193594314162220))) (node (node (node (lf 40134926082057) (lf 8389492796) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905424130211) (lf 119858042454056) (lf 125905424130211) (lf 125905424130211)) (lf 7084401006900703232156) (lf 123709622493385)) (node (node (lf 3422773267) (lf 3244321) (lf 3422773267) (lf 3422773267)) (node (lf 837765199746654370) (lf 14630764634) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570617411) (lf 123160269373646)) (node (node (lf 6789122479188201341064) (lf 3162479) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132503030849705) (lf 119311039013061) (lf 1908841)) (node (node (lf 10671579287) (lf 14630838362) (lf 10671579287) (lf 10671579287)) (lf 12416622761) (lf 14966972619) (lf 139104127590605))) (node (node (node (lf 630829) (lf 69826371108926) (lf 630829) (lf 630829)) (node (lf 3154436131) (lf 131953475846196) (lf 3154436131) (lf 3154436131)) (lf 11732696719070832476190) (lf 414381199000682522)) (node (node (lf 83417800140907063963435012) (lf 3178801) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11611234469) (lf 16107110512) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 123710025179297)) (node (node (lf 102815008792731) (lf 10201636888) (lf 102815008792731) (lf 102815008792731)) (lf 11289668610479358230546) (lf 113813212455107) (lf 57731139051561)) (node (node (lf 87045020344130017658339344) (lf 10201735192) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 279256166205571098) (lf 101553901283135817486237712) (lf 13503584177088541343790)))) (node (node (node (node (lf 1335429) (lf 141303419363561) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 1917073) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 679955)) (node (node (lf 9961593105864873607174) (lf 3227913) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3837174995301750308872) (lf 15705047104) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292766964886405152) (lf 68725987057741)) (node (node (lf 10256524826167014998022) (lf 3178821) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 4058562945784431853606) (lf 8412670172895966150788) (lf 59930162520101)) (node (node (lf 4093911069) (lf 1917061) (lf 4093911069) (lf 4093911069)) (lf 103366442524836) (lf 7315529805) (lf 129758144315562))) (node (node (node (lf 1351813) (lf 9445818464107210014896) (lf 1351813) (lf 1351813)) (node (lf 55528357404707) (lf 123155503644696) (lf 55528357404707) (lf 55528357404707)) (lf 103916399665325) (lf 14497259668)) (node (node (lf 1187977) (lf 3227925) (lf 1187977) (lf 1187977)) (node (lf 1342097980676988962) (lf 125358553464916) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 7121298999747529801888) (lf 69825498701903)) (node (node (lf 252219172996677640) (lf 3195229) (lf 252219172996677640) (lf 252219172996677640)) (lf 35737416605737) (lf 44535120453701) (lf 127558718357668)) (node (node (lf 6375612447) (lf 11275395112) (lf 6375612447) (lf 6375612447)) (lf 35737953542169) (lf 7449747535) (lf 132507057873101))) (node (node (node (lf 110512261243017) (lf 141304224653501) (lf 110512261243017) (lf 110512261243017)) (node (lf 99517413531813) (lf 131952670539816) (lf 99517413531813) (lf 99517413531813)) (lf 9298010295745849426076) (lf 123159866671304)) (node (node (lf 10403094675) (lf 3178789) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064422562) (lf 15033368672) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 3615931174303144902723) (lf 1843297)) (node (node (lf 7969822190145161576584) (lf 3252619) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 132504104607917) (lf 128107668971721) (lf 7047258153)) (node (node (lf 14966579351) (lf 15301927012) (lf 14966579351) (lf 14966579351)) (lf 12416524441) (lf 16040845519) (lf 8855504637150434525356))) (node (node (node (lf 1679505) (lf 141303419248833) (lf 1679505) (lf 1679505)) (node (lf 11745435815) (lf 105565599039546) (lf 11745435815) (lf 11745435815)) (lf 12953575599) (lf 14899962010)) (node (node (lf 99516071190675) (lf 3162419) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685025453) (lf 1032312) (lf 12685025453) (lf 12685025453)) (lf 97926681079912863791333380) (lf 141302345441489)) (node (node (lf 120409073885339) (lf 12080685108) (lf 120409073885339) (lf 120409073885339)) (lf 31339638579221) (lf 129206375243971) (lf 66527500509225)) (node (node (lf 106113677910173) (lf 12080783412) (lf 106113677910173) (lf 106113677910173)) (lf 105016045559963) (lf 123709085573321) (lf 131957436268718)))) (node (node (node (node (lf 1597575) (lf 132507191877809) (lf 1597575) (lf 1597575)) (node (lf 3422871587) (lf 1187960) (lf 3422871587) (lf 3422871587)) (lf 68723839311925) (lf 51132995625029)) (node (node (lf 1302663) (lf 3244301) (lf 1302663) (lf 1302663)) (node (lf 128104984289447) (lf 12885934144) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744825) (lf 105180088500219139439820828)) (node (node (lf 10671546515) (lf 3293509) (lf 10671546515) (lf 10671546515)) (lf 16040468655) (lf 4899528771) (lf 59930162274341)) (node (node (lf 6241624093) (lf 1089656) (lf 6241624093) (lf 6241624093)) (lf 846777897163456660) (lf 3984911095072614334532) (lf 62129722662989))) (node (node (node (lf 188423) (lf 9445818463007429755056) (lf 188423) (lf 188423)) (node (lf 55528894308389) (lf 10201530392) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021021) (lf 6376022087)) (node (node (lf 1204243) (lf 3227927) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 138552693194836) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933327044768) (lf 6376087583)) (node (node (lf 119307817394327) (lf 3162463) (lf 119307817394327) (lf 119307817394327)) (lf 91880723694654925561987088) (lf 468418346611163204) (lf 7449894983)) (node (node (lf 4228112407) (lf 12483354682) (lf 4228112407) (lf 4228112407)) (lf 66524279119897) (lf 7449731143) (lf 130307900350637))) (node (node (node (lf 237585) (lf 140754468831420) (lf 237585) (lf 237585)) (node (lf 6641602578041397330052) (lf 102266661453876) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356244511) (lf 1794139)) (node (node (lf 29138736029715) (lf 3162407) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234859) (lf 131956697071716) (lf 7315234859) (lf 7315234859)) (lf 111063963566275) (lf 53332555735073)) (node (node (lf 50029859659795) (lf 1105925) (lf 50029859659795) (lf 50029859659795)) (lf 8855301943827497320592) (lf 8560226109437932765320) (lf 8121032777)) (node (node (lf 53328528793629) (lf 16107233392) (lf 53328528793629) (lf 53328528793629)) (lf 106115288604825) (lf 53331750412361) (lf 1957999))) (node (node (node (lf 1417373) (lf 141303352131776) (lf 1417373) (lf 1417373)) (node (lf 26940786663461) (lf 123157785346106) (lf 26940786663461) (lf 26940786663461)) (lf 864796144299262110) (lf 53332555817045)) (node (node (lf 117110136283283) (lf 3227961) (lf 117110136283283) (lf 117110136283283)) (lf 15906349229) (lf 117111478853827) (lf 1013431976446263456)) (node (node (lf 120409073868947) (lf 12885991488) (lf 120409073868947) (lf 120409073868947)) (lf 33538930286629) (lf 129207314800843) (lf 132506789159081)) (node (node (lf 123708011454623) (lf 12886089792) (lf 123708011454623) (lf 123708011454623)) (lf 104466222637210) (lf 132505178579145) (lf 62129856946257))))) (node (node (node (node (node (lf 155655) (lf 508967238281003088) (lf 155655) (lf 155655)) (node (lf 7084274890716363292816) (lf 14630469649) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738222026805) (lf 8855446076609906966672)) (node (node (lf 385041) (lf 3227907) (lf 385041) (lf 385041)) (node (lf 31339370061861) (lf 138550948364346) (lf 31339370061861) (lf 31339370061861)) (lf 35738356162593) (lf 68725718605909)) (node (node (lf 6641530511650192507012) (lf 3309885) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228259887) (lf 117111747322053) (lf 827491)) (node (node (lf 981886983952621714) (lf 14630469637) (lf 981886983952621714) (lf 981886983952621714)) (lf 252230719546621972) (lf 1679437) (lf 131407546245323))) (node (node (node (lf 1089541) (lf 141303419347121) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 92369177608216) (lf 11208532131) (lf 11208532131)) (lf 95507501207548606221221916) (lf 50583239802900)) (node (node (lf 1695919) (lf 3211535) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 15705112648) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728441) (lf 6510338139)) (node (node (lf 31337759301653) (lf 3342667) (lf 31337759301653) (lf 31337759301653)) (lf 16040452263) (lf 581699) (lf 486445941139210276)) (node (node (lf 12684894365) (lf 139271) (lf 12684894365) (lf 12684894365)) (lf 12819161239) (lf 15906513101) (lf 68726792429613))) (node (node (node (lf 1368199) (lf 2072701) (lf 1368199) (lf 1368199)) (node (lf 88255274414894044227608580) (lf 105564391079976) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 139101174472861) (lf 5503500310)) (node (node (lf 1812127763) (lf 3277083) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 131956025983066) (lf 129204361715875) (lf 129204361715875)) (lf 5570601027) (lf 105785658228184424664121374)) (node (node (lf 119307280490633) (lf 3244397) (lf 119307280490633) (lf 119307280490633)) (lf 106114751783085) (lf 128106595147973) (lf 57181181886502)) (node (node (lf 10805829783) (lf 14227767303) (lf 10805829783) (lf 10805829783)) (lf 11511056563710483300376) (lf 14966989007) (lf 132507057823917))) (node (node (node (lf 630789) (lf 8523726910) (lf 630789) (lf 630789)) (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 423388948615282762)) (node (node (lf 46731190542357) (lf 3195179) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234853) (lf 1917048) (lf 7315234853) (lf 7315234853)) (lf 55530505150531) (lf 53332488618016)) (node (node (lf 10404369013426501156891) (lf 1089553) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3557187603) (lf 1486230763086635074) (lf 62129454227497)) (node (node (lf 53328528777241) (lf 1032199) (lf 53328528777241) (lf 53328528777241)) (lf 34638576115739) (lf 62128917192781) (lf 69826572574767)))) (node (node (node (node (lf 548899) (lf 508966138500743216) (lf 548899) (lf 548899)) (node (lf 8265006124671490523280) (lf 15301640209) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 33539064504365) (lf 5704933395)) (node (node (lf 385055) (lf 3350935) (lf 385055) (lf 385055)) (node (lf 3837174995301750325284) (lf 119859653066816) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 292768064666533920) (lf 53332555767885)) (node (node (lf 1677910035) (lf 3277119) (lf 1677910035) (lf 1677910035)) (lf 4228243495) (lf 7822338331541218279556) (lf 811043)) (node (node (lf 4093878299) (lf 15301640197) (lf 4093878299) (lf 4093878299)) (lf 103916265447573) (lf 7315497035) (lf 130857723322570))) (node (node (node (lf 565253) (lf 132506789224625) (lf 565253) (lf 565253)) (node (lf 1351717) (lf 109961363914776) (lf 1351717) (lf 1351717)) (lf 106115557187757) (lf 119311307415701)) (node (node (lf 270353) (lf 3326223) (lf 270353) (lf 270353)) (node (lf 8560118009301034123400) (lf 13422805064) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115288670369) (lf 6510338127)) (node (node (lf 252219172996694036) (lf 3293521) (lf 252219172996694036) (lf 252219172996694036)) (lf 35737416622121) (lf 113263121064070) (lf 130307497435301)) (node (node (lf 2214846491) (lf 10200743943) (lf 2214846491) (lf 2214846491)) (lf 104465954029718) (lf 5436465227) (lf 13429788191944442740780))) (node (node (node (lf 79790579942186610048679940) (lf 8389361724) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 99517413499043) (lf 123156577386536) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401697964) (lf 123709622493337)) (node (node (lf 5570256915) (lf 3277089) (lf 5570256915) (lf 5570256915)) (node (lf 1053937981860438178) (lf 125359358771296) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644359235) (lf 123160269373598)) (node (node (lf 7969714099905612644488) (lf 3211631) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132504104607919) (lf 128107132035269) (lf 7584161893)) (node (node (lf 12819095707) (lf 15033171975) (lf 12819095707) (lf 12819095707)) (lf 12416622745) (lf 16040714443) (lf 139104127590573))) (node (node (node (lf 9887797121271134814212) (lf 141304224686305) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10846892702916925472774) (lf 12080578612) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12953575611) (lf 423388398255423514)) (node (node (lf 83418980732527781374738436) (lf 3211569) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992683) (lf 138554572243056) (lf 12684992683) (lf 12684992683)) (lf 55531042054213) (lf 141302345490641)) (node (node (lf 120407194837147) (lf 11274616837) (lf 120407194837147) (lf 120407194837147)) (lf 1482805) (lf 120410416455883) (lf 66528037642313)) (node (node (lf 87046200935750735069642768) (lf 11274616849) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 270248416591036442) (lf 101553901350691461298487312) (lf 132507192090831)))) (node (node (node (node (lf 1597573) (lf 132507192074449) (lf 1597573) (lf 1597573)) (node (lf 3422855203) (lf 16107044881) (lf 3422855203) (lf 3422855203)) (lf 68723570860061) (lf 6107586627)) (node (node (lf 1302673) (lf 3326217) (lf 1302673) (lf 1302673)) (node (lf 97318121824421) (lf 131954281152576) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421873) (lf 68725987057693)) (node (node (lf 87421443301523) (lf 3195205) (lf 87421443301523) (lf 87421443301523)) (lf 11879702699) (lf 8412670172896167501956) (lf 55531981545509)) (node (node (lf 6241394717) (lf 16107044869) (lf 6241394717) (lf 6241394717)) (lf 103366442524820) (lf 6241755205) (lf 130857655943338))) (node (node (node (lf 1613957) (lf 8892402629997261095088) (lf 1613957) (lf 1613957)) (node (lf 55528894275619) (lf 125354526933016) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 118761551593620)) (node (node (lf 1319057) (lf 3277077) (lf 1319057) (lf 1319057)) (node (lf 1342104577880981547) (lf 15705210964) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 9445602264933595545776) (lf 69825498701855)) (node (node (lf 88520954929301) (lf 3244381) (lf 88520954929301) (lf 88520954929301)) (lf 62125695672361) (lf 40136939708425) (lf 129757741613220)) (node (node (lf 2080595991) (lf 12080021511) (lf 2080595991) (lf 2080595991)) (lf 66524816023605) (lf 6375989323) (lf 132507057873069))) (node (node (node (lf 6198790635083801870468) (lf 17181941996) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125905692598437) (lf 11275272232) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808193998979228) (lf 123159866671256)) (node (node (lf 10403111059) (lf 3195173) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 138553498501216) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 53332690051153)) (node (node (lf 7969822190145161560200) (lf 3187075) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 132504104607913) (lf 128107668906121) (lf 8121098345)) (node (node (lf 14966841503) (lf 1916935) (lf 14966841503) (lf 14966841503)) (lf 106115288703145) (lf 8781650092566125297862) (lf 9298240007368015970476))) (node (node (node (lf 1286277) (lf 141304157569248) (lf 1286277) (lf 1286277)) (node (lf 11745419427) (lf 109963645616186) (lf 11745419427) (lf 11745419427)) (lf 12953575583) (lf 122060489179290)) (node (node (lf 117108257235091) (lf 3309875) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906250925) (lf 16912466044) (lf 15906250925) (lf 15906250925)) (lf 97926681115941660810297348) (lf 123709622460577)) (node (node (lf 102815008776339) (lf 12482723845) (lf 102815008776339) (lf 102815008776339)) (lf 33538661834789) (lf 129207314784459) (lf 132506789388489)) (node (node (lf 123705863954589) (lf 12482723857) (lf 123705863954589) (lf 123705863954589)) (lf 103916399583387) (lf 132505178595529) (lf 131957436039342)))) (node (node (node (node (lf 1335443) (lf 141303419347177) (lf 1335443) (lf 1335443)) (node (lf 6644097059) (lf 16912449553) (lf 6644097059) (lf 6644097059)) (lf 68723839311917) (lf 51132995624981)) (node (node (lf 1433735) (lf 3260685) (lf 1433735) (lf 1433735)) (node (lf 128105521160359) (lf 116561655005256) (lf 128105521160359) (lf 128105521160359)) (lf 106115691323553) (lf 105181121531399715726983196)) (node (node (lf 711652314142883974) (lf 3342661) (lf 711652314142883974) (lf 711652314142883974)) (lf 11745452199) (lf 5302198343) (lf 486445941139456068)) (node (node (lf 10805813403) (lf 16912449541) (lf 10805813403) (lf 10805813403)) (lf 12819308711) (lf 14027432139) (lf 62129722662957))) (node (node (node (lf 319495) (lf 811091) (lf 319495) (lf 319495)) (node (lf 55528894341157) (lf 138548666662936) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138605) (lf 5570617367)) (node (node (lf 1543675923) (lf 3277079) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 14228111444) (lf 102815948431523) (lf 102815948431523)) (lf 9445602263833815416992) (lf 69825364451407)) (node (node (lf 119307280507017) (lf 3318163) (lf 119307280507017) (lf 119307280507017)) (lf 91882494582086001678942224) (lf 468414498119122952) (lf 7449894951)) (node (node (lf 6375596055) (lf 12885426183) (lf 6375596055) (lf 6375596055)) (lf 35737953443865) (lf 7449862223) (lf 139104127639757))) (node (node (node (lf 368657) (lf 16980476092) (lf 368657) (lf 368657)) (node (lf 8412490009117514285188) (lf 105565196386356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823350956091) (lf 52233044189211)) (node (node (lf 46730922074131) (lf 3211559) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703013) (lf 15301804132) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 53332622934096)) (node (node (lf 50031738740763) (lf 1089543) (lf 50031738740763) (lf 50031738740763)) (lf 8855301943827497287824) (lf 8560262138234951729288) (lf 8121032745)) (node (node (lf 35736342749209) (lf 983047) (lf 35736342749209) (lf 35736342749209)) (lf 864792845361676440) (lf 62127843434569) (lf 8523751535))) (node (node (node (lf 1679517) (lf 3162371) (lf 1679517) (lf 1679517)) (node (lf 31338833174565) (lf 125356808634426) (lf 31338833174565) (lf 31338833174565)) (lf 1581121) (lf 53332555817037)) (node (node (lf 99516339658901) (lf 3277113) (lf 99516339658901) (lf 99516339658901)) (lf 8707709976289488486564) (lf 125907571876035) (lf 1153045214564909216)) (node (node (lf 837756402579759250) (lf 13422362629) (lf 837756402579759250) (lf 837756402579759250)) (lf 33538930286613) (lf 129207314768067) (lf 131957033566408)) (node (node (lf 106113677893785) (lf 13422362641) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 132506252353741) (lf 62129856946225))))) (node (node (node (node (node (lf 286727) (lf 508967238281003056) (lf 286727) (lf 286727)) (node (lf 8264866511433774596240) (lf 14630920282) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738222026797) (lf 696403)) (node (node (lf 647185) (lf 3260675) (lf 647185) (lf 647185)) (node (lf 26940786647049) (lf 12483280954) (lf 26940786647049) (lf 26940786647049)) (lf 35738222010417) (lf 51133398294557)) (node (node (lf 7822122132367603810436) (lf 3162431) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449485359) (lf 125907840344261) (lf 6778806339)) (node (node (lf 1286173) (lf 14630821978) (lf 1286173) (lf 1286173)) (lf 270245118056103956) (lf 5436448843) (lf 131407546245291))) (node (node (node (lf 73733) (lf 132507057660081) (lf 73733) (lf 73733)) (node (lf 11476967587) (lf 98966247473176) (lf 11476967587) (lf 11476967587)) (lf 95509714830349899919622172) (lf 46734747664404)) (node (node (lf 927837191354318982) (lf 3244303) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123428) (lf 131954818023496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557105825) (lf 53332690034767)) (node (node (lf 18143619768329) (lf 3178833) (lf 18143619768329) (lf 18143619768329)) (lf 16040583343) (lf 647239) (lf 130307766132933)) (node (node (lf 12684861589) (lf 1187847) (lf 12684861589) (lf 12684861589)) (lf 1564839) (lf 15906480325) (lf 13429788193594314358828))) (node (node (node (lf 1630343) (lf 68726792364093) (lf 1630343) (lf 1630343)) (node (lf 95119098552483) (lf 109962437656616) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971885) (lf 6308806678)) (node (node (lf 3422740499) (lf 3178785) (lf 3422740499) (lf 3422740499)) (node (lf 129205167055019) (lf 14630715482) (lf 129205167055019) (lf 129205167055019)) (lf 6644342851) (lf 123710025195727)) (node (node (lf 119309428007061) (lf 3309933) (lf 119309428007061) (lf 119309428007061)) (lf 132503030849709) (lf 128107668906183) (lf 60480119423014)) (node (node (lf 12819112095) (lf 14228185172) (lf 12819112095) (lf 12819112095)) (lf 11511308769138242289688) (lf 16040730831) (lf 139104396091597))) (node (node (node (lf 368669) (lf 8523595838) (lf 368669) (lf 368669)) (node (lf 2751782947) (lf 125356405981236) (lf 2751782947) (lf 2751782947)) (lf 11732417495893935505438) (lf 423388948615282714)) (node (node (lf 46732801155093) (lf 3244331) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315365933) (lf 16913350780) (lf 7315365933) (lf 7315365933)) (lf 55531042021443) (lf 123710025179345)) (node (node (lf 10404369013426366930962) (lf 1187973) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 3959840803) (lf 1486237360290627659) (lf 66527500738633)) (node (node (lf 53330676293661) (lf 1106046) (lf 53330676293661) (lf 53330676293661)) (lf 279256166205636650) (lf 62128917192777) (lf 8523735119)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419363565) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1335331) (lf 15302008932) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 745555)) (node (node (lf 647199) (lf 3178761) (lf 647199) (lf 647199)) (node (lf 3837174991453258285064) (lf 123158187999296) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292768064666468384) (lf 68725987057749)) (node (node (lf 2080579607) (lf 3309887) (lf 2080579607) (lf 2080579607)) (lf 7449468967) (lf 8412634141899923931268) (lf 1876069)) (node (node (lf 6241361947) (lf 15301910628) (lf 6241361947) (lf 6241361947)) (lf 103915996881045) (lf 5436448837) (lf 130857723322538))) (node (node (node (lf 1122437) (lf 141303419117745) (lf 1122437) (lf 1122437)) (node (lf 29139809902627) (lf 116558433779736) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187741) (lf 14497259716)) (node (node (lf 401425) (lf 3178773) (lf 401425) (lf 401425)) (node (lf 8560118009301034107016) (lf 119860995244116) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197695649) (lf 8523620447)) (node (node (lf 252215324504653832) (lf 3342673) (lf 252215324504653832) (lf 252215324504653832)) (lf 62125695688745) (lf 113263053914246) (lf 129757943210180)) (node (node (lf 2214846487) (lf 10201653272) (lf 2214846487) (lf 2214846487)) (lf 1515577) (lf 5436465223) (lf 132507057873125))) (node (node (node (lf 79791760533807327459983364) (lf 68726725247036) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692565667) (lf 125355600674856) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697948) (lf 119311307448473)) (node (node (lf 3025491222364862709779) (lf 3293473) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1053944579064430763) (lf 15705309280) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570650179) (lf 123160269275294)) (node (node (lf 7969822190145161576596) (lf 3285391) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106114751766697) (lf 128107668906181) (lf 8121032805)) (node (node (lf 14966579355) (lf 15033491552) (lf 14966579355) (lf 14966579355)) (lf 12953526441) (lf 14966972615) (lf 9298240007368016167116))) (node (node (node (lf 1286289) (lf 141304224686273) (lf 1286289) (lf 1286289)) (node (lf 96218610196643) (lf 138550545711156) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405487) (lf 122610245001371)) (node (node (lf 83418980840616371454885892) (lf 3244337) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906218155) (lf 16107159664) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 123710025113761)) (node (node (lf 102814874558611) (lf 11275378728) (lf 102814874558611) (lf 102814874558611)) (lf 33538930286643) (lf 129206509478091) (lf 66528037642281)) (node (node (lf 87046201075363972919820304) (lf 11275477032) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 279255615845777434) (lf 114912858317001) (lf 132507192090799)))) (node (node (node (node (lf 1204359) (lf 132507192074417) (lf 1204359) (lf 1204359)) (node (lf 6644080675) (lf 16107315312) (lf 6644080675) (lf 6644080675)) (lf 35738221977645) (lf 6107586579)) (node (node (lf 1433745) (lf 3178765) (lf 1433745) (lf 1433745)) (node (lf 92919941079177) (lf 12885884992) (lf 92919941079177) (lf 92919941079177)) (lf 106115691421857) (lf 68725718556749)) (node (node (lf 10268893331) (lf 3227973) (lf 10268893331) (lf 10268893331)) (lf 11879702695) (lf 1630279) (lf 59930430971973)) (node (node (lf 4093878293) (lf 16107217008) (lf 4093878293) (lf 4093878293)) (lf 101167217803412) (lf 7315497029) (lf 1941613))) (node (node (node (lf 1105927) (lf 9445818464107209818288) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 15704719384) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 14295793812)) (node (node (lf 1450129) (lf 3162391) (lf 1450129) (lf 1450129)) (node (lf 1342104577746755618) (lf 131955623329876) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 9445602264933595545760) (lf 6376087631)) (node (node (lf 119307280507029) (lf 3277149) (lf 119307280507029) (lf 119307280507029)) (lf 62126769446957) (lf 44535120453641) (lf 1062977070777794724)) (node (node (lf 4228112411) (lf 12080701492) (lf 4228112411) (lf 4228112411)) (lf 31339638497305) (lf 7449731147) (lf 139104127639781))) (node (node (node (lf 7379382255801213173892) (lf 140754468831420) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125906229469349) (lf 138549740404776) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 119311240331416)) (node (node (lf 84672462880915) (lf 3227941) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288703019) (lf 15033417824) (lf 3288703019) (lf 3288703019)) (lf 13624713411) (lf 53332690051105)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (lf 7084346957107568115856) (lf 8560262142083443769540) (lf 7584161865)) (node (node (lf 8191210140627843104918) (lf 1917063) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288703129) (lf 1712209) (lf 9298226494919463764140))) (node (node (node (lf 1417349) (lf 141304157569216) (lf 1417349) (lf 1417349)) (node (lf 783718705347707014) (lf 116560715481146) (lf 783718705347707014) (lf 783718705347707014)) (lf 12819325103) (lf 14698496154)) (node (node (lf 99516339626131) (lf 3178809) (lf 99516339626131) (lf 99516339626131)) (lf 12684992677) (lf 97926681115943859833552900) (lf 141302345441441)) (node (node (lf 120407194820755) (lf 12483338298) (lf 120407194820755) (lf 120407194820755)) (lf 33538661834773) (lf 120410416439491) (lf 132506789388457)) (node (node (lf 106113677910169) (lf 12483436602) (lf 106113677910169) (lf 106113677910169)) (lf 105015911211163) (lf 132506252353743) (lf 131407344681134)))) (node (node (node (node (lf 1597587) (lf 132507057856721) (lf 1597587) (lf 1597587)) (node (lf 3422904355) (lf 16912621692) (lf 3422904355) (lf 3422904355)) (lf 68723839311901) (lf 46734814781461)) (node (node (lf 1695879) (lf 3293453) (lf 1695879) (lf 1695879)) (node (lf 128104984289445) (lf 119860189937736) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744817) (lf 105181121531399715726917660)) (node (node (lf 1253401) (lf 3162443) (lf 1253401) (lf 1253401)) (lf 12819226795) (lf 5302198343) (lf 486445941139456036)) (node (node (lf 10537361557) (lf 16912523388) (lf 10537361557) (lf 10537361557)) (lf 1564857) (lf 13758980293) (lf 68727060930637))) (node (node (node (lf 581639) (lf 811059) (lf 581639) (lf 581639)) (node (lf 88253503491431971867082756) (lf 10201579544) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557138589) (lf 6375923735)) (node (node (lf 1812111379) (lf 3162395) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 123159932829786) (lf 129204227498147) (lf 129204227498147)) (lf 1597507) (lf 69825364451359)) (node (node (lf 88520954912905) (lf 3342687) (lf 88520954912905) (lf 88520954912905)) (lf 91882494649641645491191824) (lf 468418346611163144) (lf 7449665575)) (node (node (lf 6375858207) (lf 12886007872) (lf 6375858207) (lf 6375858207)) (lf 66524816023593) (lf 4058707078566841499718) (lf 139104127639725))) (node (node (node (lf 630801) (lf 140754468831420) (lf 630801) (lf 630801)) (node (lf 8412526037914533249156) (lf 109963242962996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823350956079) (lf 51133398278219)) (node (node (lf 46731190509587) (lf 3227943) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094042157) (lf 138553766936676) (lf 4094042157) (lf 4094042157)) (lf 46734143692867) (lf 53332622934048)) (node (node (lf 50031738707987) (lf 1106053) (lf 50031738707987) (lf 50031738707987)) (lf 8855301943827363070096) (lf 8560262142083443769480) (lf 7047028777)) (node (node (lf 53328528793625) (lf 1106040) (lf 53328528793625) (lf 53328528793625)) (lf 1531963) (lf 62128917192783) (lf 7584211023))) (node (node (node (lf 1679533) (lf 3187075) (lf 1679533) (lf 1679533)) (node (lf 22542605918217) (lf 15704997946) (lf 22542605918217) (lf 22542605918217)) (lf 35738356260913) (lf 68725987057755)) (node (node (lf 117108525703317) (lf 3309881) (lf 117108525703317) (lf 117108525703317)) (lf 1433647) (lf 117111747289283) (lf 1153045214564843680)) (node (node (lf 981871590655615122) (lf 13422862408) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538661720085) (lf 981897982156300482) (lf 131957033566376)) (node (node (lf 123705863938201) (lf 13422960712) (lf 123705863938201) (lf 123705863938201)) (lf 103366643761306) (lf 132506252353737) (lf 62129856716849))))))
set_option maxRecDepth 524288 in
private def p2463183 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2172623c6070c4931160ef86e298871abc4314c418bce201261fc5e7101930f62908744987710c44fb4c39879212f261bc4eb0e3930d6308887e98671a8c3384c3190da2152617c4dd0c6d30b63cb885c98571a44614c60b0c1a2c6a613c0d9072d30960f180e30259308e00788dd1103255c4404c2183ce2c9e5938092983f0b8c16e8492983b038c1c14c1b81ce2e5260cc3b5182f0d842028380912f225c0364c158d461bfa609c46d096530463038c08981f1d9c6014b2186ca21fe43f8b20981b115c20184b8981714843204c0981ce1892603c41b109930160738382980713b438e486988ba21a248fc955123d113e26b859f0a251136227807b08992fde4378bf698031f1c42a4bc58bfa2f125b9c44516e52ffe2d285a30e5d2ff65fe87cb10a92ff65c6885497e7080437e47cd90aa1f2c3e68bf297ef21543e487c717e70204222885897bb0edc5e4c04b02652f0e1ed820302a52ede3288700970711041ca4b8186aa12d25bec7970e5d2dde35286de9603142431c488d83b2054a242c999090a0f0c1dd83c112da25c44bc83af1602100c5db8b808e932da44c64485911a25c40878485134201844b0802b0052009c1c28b63026620fc5be81ef118e21fc451890716ee119c18683110e9218fc4314b7d92c225643578ba510c62f3c3f488ad8126119c454894f12192236087848512f20f244d08999021600a40138b97026626045e18b69131a22b44ca8b7d10de21cc4464b7d83b225e41e4806112c22df40f788c710fe228c5bb8457179212ec1aa896c96fb0f245d28457075a09945c148ad82161f745b7886308ae18fc1d682650e8d22364d08999131221d45d28457179226445fa896c890b26840158029004e12144b883890266100c240841b03d221944ce89890fba21644368994890b26844cc89630052009c0128b97026626040f4898917862da44c68bdd090a2df44ce4485915a0764425888d132a1f745b78863090a1a8c40585d70dfd2f764cc8b69131a009c01489a1026607a44c48bdd133a21b45f9899512da2dbc1e5825708ba0e4c21b897497bb2684456847d108a212c4468876915b00ac013848109122fdc5ee488d8ff22da44c6806500c600ac013879717f625b4149848516ee22b43d4888d12912fee12b87770e612ca6594893297e721b45f9876f13292fe6290874097ef21945b487dd131a26544c88bf584ae1ddc3d7873097032da45c04bf3878200ac0148027052604cc19c81e9132a21b44c44bb18b622ec25f8c3d517392dfe1ea8b7e9277255449d4bef869212ca5edc02d004e1db45ed4b8b805a00a45c54bed88560e4a5f5c3d506aa12ca5f4c093111a22b25f3c41107d12f962f386e297c7183c352866697c305ec33c4bdf9082189a5eec29312d92f6e2f3854097b310dc42e4bd782f610025eac7c301012f4e2208858979f1f9c4314b01875e2c045e74bd188820e4a5e7c963004a2e5c4c08b69131a095c1c9843d087e0204220850b133a2f3639a8bcb8f2e212a580c75b172e25f45808980979300ac01383c9075a09943ae828e978f14243974bc58f8620ea5d7c7c7175d2f0e3ad8b0112f92f063ee8bbf8e0a1d025dec52117771c143a24bb98e0a1f743a68742976f1d3c5c043238646029a5dac5170e812ece35986e3176316cc4314baf8f920202580c74b0e9e1d744c68b0112d92eb6282862e917f255445f4bab90ce16f44324ba988062162452c09302c62294460c95711812e9e3cc874d16992e9635788669747140c5c4c56b09b52e0e1e484bb13422e0c357896d10c60d545c44ba18c8216ec4314b9f8fc6218a5cec35509752e6e21b83fa97330e3c39a4b97805a00a45cac6070c4d2e4e205884c96fb216442a844708922df25c8c43107f52e3e27f862e971b1f340404b8b8d1e18aa5aac02d00522d525c4c7dd13292e1e3518866970b1aa44334b838eba00ac013828e96ef25844ac886710ca16f45bb4b8196da26325bfc35509792df63e5808096f710141f34b7987960eb25bbc7e901252dd621d885c96e7110c0404b7190da1f0442b4b6f8fba21925b4c70516d12db612b839296d713f40114b69805a00ac3904b678cfe21325b2c51f0e81237e4a988de96c70d845b0c02b00520e125afc7750a1215825aec7b710ad2d6e29386410b7a1d02441c093110622925acc60f0d6e2d5e293864096a70f245a94883910623941594b558c12189a5a9c44109792d461b0841107012d3e2768720969b1c1438f4b4b8a1618b41cc843f169310f40404b478e661cc42d387c501012d1639987310b4e14325a0c5d116812d0e164879496830c9c0534b3f8afa0b240114b3d8b42215259dc0d90c492ce61168734966f0fec0ea8672966b05ec3394b3388e20fea598c4ed0c452cbe07086249633003c11e8b18965b10ec5894b2b8f1e1e5417d85a101012ca64ab88c8964f2294592c06d1133220c44c4b2390fe0384590c87d001d2c7e2be8792963b03a458dc00f163301b443e8955112d2c5e3b0871e962b228c4aa892696271efc3de8080962310ac1fd4b0f8f322c3620d884a9617003c049888112ae2292584c8a501252c1e26b878c960b0f4c0a94b03820218d2580c50915ff095c3994afd8eaa29aa57dc755156d2be657c8add0e9a2baa57cc74f0eaa2b6a57bc03101a6067c0be80950101) (ReplayFast.packedGroup 6 0x355e3d987b50101355616083f89aa7066442648a39146024a6a8c56f0f19353e17782cc9a9b0b941c04d4b8a7e150426084f69a931a546a3c4231099351635a88669a87038c21183829a8306641c1489f80da24f444f4d3f8d7234f630786409a7720f438e4d398f2e1cd269bc67f155d34d641985a5107134ce26e853a9a631c1455948819102003a48dc93d1235226619d806d113223b2697c06d09e2226c48bc953122d24564ab89149a5b10c442b4d2b845a2f82691c0d3033e042268ec22704c1346e029814a9a2308a41fc4d0f8cfe2122686c0530ac12c562f58b150125342616483f89a0f08b41c04d0589fa1cba67ec7dd0e0a1c7c4038743045a33de1958be184ca0a9259fc5171a4504e65018983079e2ae455e81390e962bec3a7875b1a0e0d545598a9d1a122cfc68781d91406260c55886e30bae2dac1fd842f095634325b5c1c3033a081a59fc35500a607f415787c504aa341209cc3cf02720eb41328abd167e2acc5b58a9d0a421d143a3883d0fb61f743208ab5156e1abc3d783550eee2ac4439883296d72cfc55983cf02720eb41388273157a280c4c1877916d61f6c3ee8ab7156a0d546848d130f5e2f5455888350582175c67e81d90dc52dae1d68265138e280c3a188630e8e1a8c35786b90a2e2ac45578b6b014e07ec0bc81d696d72ad44e389831a3615ec5f08022967f0f3c09c83ad04ca1c1459f8c3d15392cfe38283cf02720eb41328abd1406260c67b8743156e1f6c1aa877b1a262ad45588bd50d5e0b0467e81d90dc6175c41c883509561ecc1fd819d010104e61e78ab902160eac09c874b15f61d3c3ad8d0706aa2acc54e81d9055a342c029804914c228bc1dd813082730eac1e78a0313062dac68e8b3f156e0d543bb84bb096a0ab40e281a5085a04e40408bc5040d2cfe0858abd0fba2cfc6888a9d1a4f148468a4d1d96d60eac08583cf157a271c50189831566347455b8355097612d40e281a5085610b40408d27153a33bc35186af156217f4694c2030cae1be2693c77b055a0a9c0298261003a047268ec705157a1f7459f8d1117f22a7259fc7dd138e260c43186a30d722cfc5574d1196d60f3c55e8983022e014c43186af1562080c32884b71a3a05525b5c3ab02160f3c55e8a0316d62adc1aa887315621abc4318cef0fb62a743bd82ad1a22014c0e284ab040e06741fd4b6b8756042c1e78abd138e260c3ee8d271566218c35186af0d722ac45578d150a2e148454e8b6b167f34a459f8ab49a53271c5018d2915692dae3288b6a9a53047406a84010cf20b1c2bd80a696d71de408b8053055615741258b6a9a2b34543a04d27957a1f741e7870510c61abc558887117822aec31d879910861c7c425822d06ea2fb45304d2589ba348e2eb85589a43201c116832b0549347e201884a9a3b10ac21781089a371c145598ab509fa34662bc84da9a2f183c5574d15907a1912689c8730bfe20e2688ca03130612ec259886f080610bc2168abb109602043cb85fb1069342650189830d5e34245588d0f840221cc2ff8d0d8f8a20ea685c3cf08562db259fc1790236100459f86789a13280c4c186a30d5e2ac443984b7085e10b404085fd0dfd341e50189830e962bec3a7875d0eb62acc5248a9d06aa12cc217842d0f8a34160408d038a0e1cba680c26519ff042c1d64cfd9406260c25d84b310de100c2178abb01021ecc426878d0cfe15d45574bd588020fe40d08b2a8fa310ac25947c58f8a2f523e7c7cf00fe1f4267dc33b0126228c4754cf98e3e1c9438384f099ef1c143ee874299eb01f403d87d299e72164678c6730ce20bec0d08b3d010133be2908646997f1a5465f884c99db1b0c4334ceb949a2b4456b8a7b067211742454b4188f22d02674c6ad0dc6339e2d7864099cb01f403f844a99c7075423d4ce18e9e1d1266fc3970726069c0834cdd94fe102c5494b45968a00d43994c038e0a300a66dc7b114a133661258730864701141914cd7806200d431a4cd585e6112a451c9551145334e26b858099a300c40d38bae999f00c401a8636929725544a54ccd86c20e02665c2650e89332619c880c991302e405985170a423222663c74d0e3933163d78a12998718fc29f4cc19082189265fc1930dbd32f61e784bc997713b43154cb987b612ca65bc1e90dc932d605c80b3135602642af856109f614ba659c7dd0e8132c61e582ae995f012c29e4cad8fb62192631c45708ba318a655c60f181532a63ee8ca0994f14842f3853a994b14e41494ca38eea2f1a650c6a910c5327e22e8864993b1edc5094c9b86c20e0a64cc7751075229e4538092992f14843224b5387820eec4fd8b5313e53256085814a9927024c454894f117a044a648c77713dd323e2648564991b183c3214c8b879212ca644c55913fd321e3cc871c990b042c3234c8388222132640c10b0c8531fe3ba8705141d31f63cc884898f71fd43c64c79880612ca63bc10102a931d622b886698e71f744314c4b8a2e312a638c4810dbd31be11d8b4c98db31a441b4c6b8fb6218a634c7970e39319e073838498cb179c36e4b53816e02d45a94c6387f627da630c6071815317e06c8c4698bb100c4264c5b84760e2262cc1e90dbd315e30386a30c853156303864298a70ce44034c518fb620d2627c40307013136303862298971f6c3a04c498806)) (q (ReplayFast.packedGroup 6 0x37364608b0889a313446e68a4d149e29245208a4b06c2183c4d8896d13da219c23284631b9f19ec42186250cce199438387090dba02fc2d68b0a9b9b0ee45308a6514c619ec3048ca10cce219c0ae84630b0d13466e2886710c61194231858706c22d8c2688a4d149e29244f689b11496183c320867b0cca190c42185bb0c46189426180bd1b971c24585458794c229944da89f114c619ec30486410c4a1b7c33386430b76064405f8121161222c407544d190ce118c232886306c2372c55989d1141a2b34560860f0c8219ec42186650b761b742688587161223942b24dcb96c60d84433846308ca1da411d83810806103c20684b7096a0764195828d0526099401e80ab075a042c6e58c8d155d372e6e48abf0c12190a6e4c6df17661a345934dc59b8a371e6e383bf076a29026e3ca45077229726e2c86708ba2a2c5228a5d151e2a44546860706c208ec1c0867b07c2199a4f1c40513c5370e6e186af0d722afa6e1cad70d4a2b2a6e0c2bb0f2136fe569867f158d36f62e285cf0abd36ee5228765152936e61648bd49b6f266456989dd14322bac51d86df0dba07940ef8db58bca177c5934db38a96153c41a4db1820610fc1ca4daf8786012c1494dad95ae19fc5654dab95c21da452c4da98f8a02046d3c50b0e69369619083250455368e1648d570f1d36866ab878c9b3f02942e5879513b60b2a6cec5cf0b96136a6cdc5cf0a5d36660e7817c9b0b36145714d978ba61fd46cac0a10d9d1b360198031072d1b2e36680a30d95364e04f809b0d9d3646409881d0f19363e0e9811c9b1b14142ac4d8b89f615626c4c7650ede2b726c3c0b300b136163cc8ad89b07266c50d80809b03140c2be86370f1a276c33b87b915ed273e4e7884910961044532867f14c535fe174878e9afb24cc33f89ae8fb3135c27f87d8972300745c84d7b808601141d64d7980fa05f23ecc78d13b61f6268ec78f17fb1cd44e9c22713a52f0611d8b50972303ec4f3c397072a0bdc12e49cf939e21224f1c361076208ec1c049df8a0615f426d49db8f1a0bbc3ca49d783d20ef424949d385d6096a4e7ca7b0cfe29e24e5c2391699271e4388bfc93871d345e04023932e008a4ddc983137526de4bd89b69367267c4d949af931626ba4d5c99b135526a64d189a892b7264c4ad495792fe255a4aac97312a9254e4b58952929f263c4a7494392de250a49ec977127924ce4c3893292cf11b45c840a792ce029a496c967125924864b28920808300bc020403792ba00da488c025122126fe0198d1c92bf0c546bc4059805e016202ac02f00a9015e0178056809f02ac027404d81560132028c0ab00a1013e01c804e809b00e4026405180720142053c95f014d006e00d80a6803300640534017802e029a011c9db004526ee4e38022936f26fc01149b393c6008a4d7c9cf004526ae4ef80229353279c011495b93ae008a4abc9c3004525564db802292a726bc011494f93a6008a4a1c9b3004524f64dd80229267272c011492d9356008a490c9a90045027604e80228137026c0114047808e008a022c045004501060208022806f00dc011491192b6008a04fc09f0045010e021802280db2444036400f9222003a468c91111a122564888894812724f40494889927a222248cc93d1259233e49e88ce913b253c44e488b929e222a443c94f110d241e4a78918910b254c44248fb92a623ea46bc95311ad22ee4a988ba9167254c459489392a6224a47ac957128523ce4ab893291cb255c49048e392ae239246ac95711a922c64ab88b086d725541b548db92aa241a45bc95511c522ae4aa88da9153255445b436b91e60daa450c8f506d5024e4558092913b22a4049406d914201b244dc89b00d9222e44e806c801f222c00748899112003a443c887001d2216442800e969700d45a54c038ea2300a43ec02b10f933863828ce0984b0ecc6124b41808e2d02637c75318dd2fce4388bf2867f02bc19f433d815e0cf21a0c0af068107ae05681ea83df02b40f741ed815a07b2076c02901d903be01480ee867702bc19d42438056090a11fc02b047d09160158244848300ac12041138076044a136c03d04d913ce01684f289e300b427844f7805a13da27ac02d09e917a605885e8809f009c027404d804e01322f6c0b10bd917ae05885ea80a3009c02840eb805203aa68ec2eb1a3935e605b8d788a5f011c297452b808e14aa296c0470a59144601a851080b3010402c460181721802302c0b90c09180e05c8602820b00c408241078062041a084c03102110d6605b835886af02dc1ab435d816e0d721afc0b706bd081605a8204841702d4105405580820152106c0b50419015e0208056840f02d4103411d80860472286c0350a190d6e05b835a84c700cc1314209816a082213bc04504ed144e01a85128a1f00d42874515806a1452130c03304c10976019825c84bf00cc12f425b8066096a5b5c0b516d5348e0188d2299a7167c669444f806a113a43ec7050e161c34007824110fa25544694d7985d20d6a6bbc1e9076612326bac05302a535ce2bd86709a5334a437f4d71840212f26b7c7b110ad35b62e985c5107135ae41985c7107504e623681389ad3014c2af4d678d461bea6b2c05302a9358e3c486769ac3067425b4d5f8f5e2ad26aec5070e6d356e3dc878d0b3e1cba6acc1cf07f5) (q (ReplayFast.packedGroup 6 0x6441f686e105662ec44718b089cbb219c23184650806103c72e4e6b8fb608b41c280d915ce274c3c7872d0c6d39764338457179e2a644ce8a1d13c2196c58488a3164a231c5738e390e6a1e5c3d78e6315da07642f284b90656203271cce39157539663dd87349c7313742848e63155607ac2f08e37809615026f7caf10772218c725899d0ed239a42078e3699e70f7c67989a31446296455e8af30772216442a8cf108060bec7348ae10f9a1edc72c844a99e733cc6f74e0d8f3617944024dfb84761c1463787e91c7137be52486af1cb933ce6fd8cf31b770ee41d88dee99e737ec42c885505f6100c66783df1b761a8c67986730ce201cc04c8af71cd218dc50787b719a536ee6fd88590806215466783df10ce11746dd8e691c1a32743e64e0d999e3832734c23b199936ee42c885505f61e5c66789fb089633c40d081a70cee18dc2e584dd19a61edc3d88a911b76399e11d87249c1f11145b98b3d0b4e19dc70786369bf7333c4f78cf10d4637ea732c7dd15d9398e4ce8a1d0dbe1b8c2c88e6180da24e435048a586162292678c85919e2215272ec9831406397455987cd1cbf38f45454e5d9306280c4f18a8b1cb7379c55a4e598342069c33b86371caf172c6694e0f81a636622c4c6090c46199c332886710c605742c485b71c1d39561dc8609141226244e683610476210c72583850e0e1c2407480e110fe225c3418dca9ca71f745684e5189ba189a727c7b715d13936348868d1649392e1dc8de586c23792724c3850c3f20f430f87209c8f08bc11b8c289c8b19ec3048c089c87182c306887e9c831a347134e3f8c2e221271ec45d10cd38ee11d870518de2f3c71cc7211612165c5924e3784761c1463787dd0e42165c6f88e358f5601b44a44e338ee62a8a718c615108538be0f586e49c5b09a41338b0a9c57228c4894e298cfa389e2f086dc9c4b1374399872f05f2096a711ca551c262baa6f9c339091537962068de3846e0e026eacae30bce2a92268cdc309a237cc6ea8abb15922b5453789e1143a2bd43038de29bab1c3c6e18dd515ae26844f28abd159637945384de38cf61894333886701ce05746f14dd59b8637547108a689bab388c6ea8e21159d388e7108ac29bab183c433846508c611747108ab513aa284433d8c091ba938863db88549c3f221c45e4e1386720ec42454df389a2370c6f98ac914de2bd4700c60f06c2384c4214df39c02370c6f98af31596183c3208df5183208b457487b70a421cd470ec5091559386e39887330f2e1f042848aef155a1dbc70cc339187d37ce6e18e131be5385e07f86389c2b140c26d4e1390c620f4703c73b0c8137ce1b088430c1e261c503886708ba381a268cdc309a22b7c6f98ae09c1b283c6274e09865e202a6f9c98f141e219c22e8a91189f379c56c44d187be134430c8dc3189e2b2456a8a6f133a295c57a860f0476278c6f94c4f989e38065388e0114c9313e6278e0d1c1138462328e0f88c62c9a706c3610c1e210a6f7ce0b152d313e6f78dc31c1a313c704c9871496281c7044e0d94b2278c6fa4c4f989e27bc4b78a511bce37fc5224c4f907a186411d89e3189e25e46f9c6410c8637cc4334e0b9336286c6f38ae4989f219c22b89e3047620f41b086191c1a382c6f380b5016e286c25c83b9189d382e43380251c15383643389911c1719046f986429c13278c703ca8d1c0b379c5614e0381da221c45a4def9316282c6f78a4c9c0327cc4b98a691bce29746ffc45d174937f60af8b1a9bf7219c22e8a451bf3379c5284df79166226a6f9c1bb1be200fc23188630b76227445188b5119a37dc33386df02b237ca6fbc3610d0219f444b840d070e333405e83b701d937d64d18a2315d2379c54d4df387c207ac1db8ccc9be302c405686e29bdf278c5478dd99bce2b3a268c4d108ae37626f6ca070036005c00c89329bcb0d84303867b108619046f286dc9bd713cc007891c9bcb1334312862301c214cc2c78de49bb3370c4338dd89bd30d844214dcd9b9a05820c4c1af018a06240b04de790aa21642228b129bcb13cc489870d10fd378e231845d1ba9378645d88a69bbf1e5c42a4ddb83d6374e44588cc9ba30d844218385199a1c1c38480e901c2103443f88971b9f1a346e5c4ef0c45371638288428b0f1a9455744d19b8637642688ab915a6295456e8ac714da2a0c4f18a9706c208ec50c89dd1ba60ebc1e88c67147513466ec8dc309a229ec53b89b913ea296c53c867b0c12328462386670cca190c43386dd01d203846e844d19bb2370c6e2847d09a20ebc1e8886710c61194231858706c22d8c6e58a4d149e29244f689b11496183c6e74dcb90c6376c5598a01138a2abc517823b0c1e19041c288430b76036c3838dca9bb7376c073838504762b345608ddd8cf6311a6edc9ad13d228cc6ea8a309bb3370c5798ae115ae26844f28a2114b22a1c55e8acb14e208ec307867b07720d84311884309de139c31283810cce1c2405f818b081a2c6a268c4d115722b4c52a89dd14322b745638a8314da278c6e98a969baf231c0f54dd393c619ec11d886708ca118c6e983b71bab182433d86dd0dbe2ec444e88cd03d606243334dd38dbe076425b8403199913462688a7b14ee26e44fa8a790cf6182465086250cce199432188670dba1b7c0c880bf1ba306d40b085ad0622) (ReplayFast.packedGroup 6 0x28943578a45136225bc4b689ef13da1f6c5288ebf164a0b543d087a514a6293c3c6878f0aea274c040873103fa03fc3ba8d87148e3bc664a8cee9ddf16ec776c6470c8203240894eeb936225b44f6845d08c611941b084111dd6320c6a4884b199a0e0c34982e501b61abc592888b112e227c4318b09118a22dc4a387e302c61ea41f6823505653bae4d8896d13da10446418d491096333434982e51bb53ba605e86130c85376e5928ddb16113b9e00480ec9dcb0a2c7578ed707722ae41db83af1b013b8e06c86329d83176c3714d8194761abc50c89dd1436266422e846308ca115c32d836108220f7c65f8ebf1906212c4318ec10d261e5c3ed8b2515ca0b6c3d283ed15ba055c0b18d810ce619dc05d878f0b9626ac11482c5075a046400c4ee1845e0aca6edc6b31cfa2ec43498ddb0dc53b7e0148027090a04ba76dc5090e6d3b5e76d8ed69dbb18cc55c4edb86c2104450c8a011cd2283476cc0ab01620e0c06c863709ba14244fe87730a813b5e1b08b610cb63ae664186931a92118c2328361082233346f28ec5045e227c75c83ec9d93117423184651d913b5601f803b0c8d3b4e284862e9da333346f28ecf845e2c6a766cde516493b2e30980c50c853b266f28b2516121acc75f4ec78a0618ba762c3611bca0e0c44580bf1d8723140b14ebf91923afc5844ec1918a22fc44e88c70d663afe5d881eb0dc53abe1458eaf1d1a2b5a75ec3b915e53aee0d886de9d5f0a2c7578e8d1d693ae647482b29d6f228c64186970d32379444b4eb586c2104442583e710ca1e5c15887db0f1e2b3a757ceaf05152e863608ba09d6716ec3204eb18d822f3a757ceaf1d1a2932757c46308ca196c746898914122b4c756c3b906c21044641884b1c96333473783830b3208bc0708897117e22dc0b18eab85660fb2746c68f190539f63598e7c9bb3228c7468b0885170a2c6ec8a709c1f215442c8e0f19e13aa66da86dc9d4f13bc5934ea38fba29aa74cc0e5026537665328dd91749037e4518b091c9a387c312862309de139c44b80df11013766537845d1bb2297274bc8a3161239347488e1f0c493a4607280dd1d1b225c27188809d0b23945844df98e121c1c4404dd993e625cc6f38a6889a31abc62a428b8516134456a4cf3988e33ae2ca862689a329342688a8f076210147348acd07be21543e08cea8a4716f430386c310861c243838e8c89a3282c4c58dd885171344679852314ae2bd41458df91479387e305860d110137e607383b7133a28744f083610cb639bc6f28385045e3a5a6ddc22905950a2e52b828b07722bc2145ca570cb62bc450e89e105162a6422e8e9118310a2e08f899d143a278423e8dbb199a267450e8de508fa278408f8dbb1d4e118c2328e6f1b921acc5848e4d1146225c4478e8107a2115c1b084030c0e210c25a821d06560a2c31184e9009d36ee6f28e6f045e3a44742846508c621846e4452399e6148c2684d8381d2038444b889b10fe224c133804f051d148e6c18a5915e6288c51089e51342268c1b0865b077237447378de515c21f3454d840518320e0c11780e11b76148c739816307d1148e1dc83611446268c51089e51342374457087cd153610141c180e701c230641178de51cde116422d8e810d5a181c32186410226148c70f4dbb91862314442888b0d1a138a6c1cd831b7629546fc8dc69b7736ec6c14e7f8daa14ea73dc4ed0c4d360e1b0865b1cf611f46fc8e991b062d847378de5070a039c7518e931d2a3a9c23284630d5e372673f81eb1b913a9e1b0838501ce03846f28e6f16c2219443386b50d663a9c74088a31612223c46388eb112e230472681eb02c61b941f785e10bca0864027833f05153a9e183830b061e0a2c1f7828d02c61dcc4618ea59126013a751c36116c21da47508dd1007200f41474ea1815602bc1494d83974a115c23284631436266c35788631b061f8c5fb8aea9b073a6450c89dd114628644cc83611cde37946668385112e100c073858514760f4425b84b503fa360c17a88549d3f055c339476b89da1dac311883d169d3a76183830f05193a6e1858b269d33196c015823b045e08dc7378e931d2a3a5e7428e9110c211942318bcf1d013a564ae89a70f9a2742748c8670d661ad44328e6f045e00ac1b08e91046e00ac72687e916113a4e4b280a90f9a2832748cb2f1d1a182c3118e8f898e210a746c887110a231445381631d170c2c1f74e8990b619cc201815707d13a1e4518b09112e3934277862a9d0b39bc43188650d6a1acc2318e819146229c58488971c9a138c59788849cf739ec3578e809ba30d8411d87691c923742597c60d165d138e30584e30c453a0e26e87349d030d84433846508c611744fc89bd12f239bc6f28dc91cfe07ac0738ba9070539fe46388c91146393473ecbb10db939ee1b0865b13da26c4522845d080a219443386b50d6639bc1c183e907ce03844524e7989da1c9273bcc9d141d39d615f878e9bf325bc4f78df89ce71014738c1e1091939be1b0840f1bdf03a41c14cf389a233cc6f78af49cdb006c00b80449bdf1abc6f74e5d80960a426f7ca5715e237bc56f875d1576295c1dc886708c611944318e4b0cb637fc50e89e106c239ac72e8381070608bc7368e6f179e2c22737c8c111c60acc1f680bf02c539b6433846308ca28744f081990316)))) (q (q (ReplayFast.packedGroup 6 0xe0a6dbcdb7113a3d4c4668f4e9ec3276443789bc9ebf2a244378aa69eb7333c31786330ce619c406c819f01a605f426b859f0706028c04a84030b022c4c42e4f57845e03b41c24f5386c23d4a770c86f0f622a4a72acee107d900e6145803915aa2b4c72a8e8b90ce218c22e8a8f10de394a72acab1149a28244c489cd06c20a2c7ab8abf0d7a1afc72a8acd1e82392c7ad86830cba2c9479d8b091d1621927adc609149a0ee431184dd159e1edc39a822d13a633343c9878f0ac61f6c33583e110c93d5e52683b9156228244c489cd06c2196c7a08e4b1eae3d6c4328bab114a100c2028a8f10de2b443b78acf1eaa2b3411d838501c2187431088430e4a3d7638487070b322c6a452c36107060fa41f380e1037222927adca4d141226244e6845d151e21bc568876f0d823d1679d8f450b222c927abca4d156228244c489cd06c23d047258b2f1eae2a3c4378ad116de28244c489cd0d823d6623184651bb2181c38688429eaf2cbc7258f4106c211742028c1910ca2eac1f383e9045e0c2c0dc8dd89b6f219c231846510c61f8c44e88cd08ba0d847a78dd7081e0e0a01cc28b1b6e1abc433845d0072295c522886f1b9331cc529403990ce1174231846510c637241db80391576280c4c189811402271455c8a8b1c9621bc55b8ab50ede1f8c60e8b09164a16142cc859516e63d547338ab29eab1edc42e403990ce11744318f4910ce118c2328df1179e00e26e4c86708ba118c232886306c2372455d89811402271455c8a8b077221bc55b87e3113a23347258f4f1ea7103c6a04f4f83d636d43714dc990c6219c22e86911e92219c22e846308ca0ee47258b631be23b546e44f4590c23cec4028ea98b322c926dbc36105163d14357886708ca118c22e8db714ae27b44b689b114aa292452283bb01ce21bc5298e6f07061b742068db49b6f219c22e846308ca0edc6db8abb130228044e28ab91516392c4378ab7183a3aa26dbc3b710ce117423184651e9e2bc454b886f1bca047c6db4f51845e0e127a7cf431cfa00e27a6c7b70e6930761b0840f183900e607383b706c2392c5b18385045e3a5c01d8039025d3d161458f4514ae1abc433886308ba3d2e522886f0fba294a7a2c28b0d5e219c431845d1e8a2aec545886f1e353d166f8886310ce11747a28f4995e22a5c4378f478fba2baa7a2c86708ba118c23283b91c963d045b18dc90dbe1b744f089bd03d621bc46489d90bca2c927a1c0b1015a1b927a0c3b91cdd3cfe15983ee9e7b104c42582db07cd38263f28e089e7711942318b089e73176c28e853e9e6f2ec42dd853e9d5f1e944e54e2f88ba3cba145ceaf14da0a2c53889f1136a25c45328a411c5e1abc4338863197e119423187db1e661a4c79b8b09164a104c42587970f4a1e8417082e50eba299c5348a6b1b5e1e3c52f89d30eea1cc279bcbcf14e13cd607c81a89e67219c2318465109a212436e8e7d0826164c5934f1f87ce0fac1b481629d7f193c7694e2f944e3c7c53089f1136a27cc4b8897314ca38bc34986950d5e219c431846508c611743ed8a5d07a23afc59282d50826212c3cb87a50f42299c5348a6b0f1e274c39a8da90a1207f407f8d871de2297a717c9f1136a25c4532884d10922e4c20984150d5e219c23284631c5d3cc62ce86009e3f290478f8a6c9e5f102c796c1e909193c9e4f98017003600644aa4f1f94ca1a3c42688491cfa104c20a8f1f174938be73e88a31bb6231c2c98e2e9e3f1a3c4f889b512e211942318b09164a138c2c985970dba188c430883d0c1a1d7471687429d5f0a2c7578f1f1b5a320a78fceaf05163c7c7934f2b9d8a2b1a78fcf1f07720a2c7578f289a6f1a3c69b4f299b7e320a78fceaf05163c7c793ca4d1e4b3b145254f1f9d5e0a2c78f89cf939e2afc791c41106c2320c790c3e90cba219a4e7c4111bca39a455f846308ca28244c489cd07be273c64185990d162c9444f8b09128e1af45cf87a89e3f3abc1458f1d1d8a3bd64c28a051de9375e6f88e7d0dbe228c0c88dd69e3b3b1475cca05130a3ae278dc7dd156d3c662b2892500da26940074ee59d1a2abc762c67f19053abe7728a591d7a3abc7728a5915ae196c1458f19035906d60da80c502c506b6641841106c20e0c06c8de5157a39a45708d491442268434986371136142445983e9155a3b1405f81b5035a03b402581309e333abc7728a5915ae0a2c2658af29e2f06ec0d881309e2b06fc3568b089e271c143a987209e2306dc76244cb990635243498411157a39a45708361144227944d08ccd1bca0e0c117889b113e036445988e90c6e13742848aad0ee63c440768ed1009614f426684cb10853c4605f83ed1e130c241594ee59d5e196c1458ee51e122932787c8c102c53c361b084111e17320c42585991bca3c140c783e89e133c0c1dc8ad29e0f0d842088c83109616646f28d431e0b1a6c44589369e071044504898906c2320c4258d411e03166434d89391bca01b2772cee517493bfe00c89429d370d8466683e710ca0b9474d4efd803226aa6fbcdf701d93bee50089810cb62ae41dc8ef586c210446418d4907d2219c34986b51d893b96757828b1dca3bd452a4e278d26389a77cc21305b20aca77ac65b1dd60ebc1dd845d08c6119477a4ef79152044a77aca491de71abc2088c8310961a4c43187971a92) (ReplayFast.packedGroup 6 0x32fc79988631c4e1a3c3ed8a611f0e289c6ed83d105aa104c42587970f4a29a4533878f13a636a407f81fd1de13e1e4b889f10ee626d465f8f330d1e389c431804b1ec63cec70889150826148442586410a7a1e9430884f69f0b218c52f8a6513e226d44b88cbf1e661a4c3478a610fce3844209884b0f2e1e946518a669f07044c3214f8183d21242144c1ad051229ba7bfc79d100d3df638682670e853b26764878e9ef718bc7bcc4d71eef167c2874f758ce63dce7a78636851306b4538828905153db653284cb8d5e29c2144ca650d5e2e94431845d14ba21bc75141ad807229641448af319062b5c1dc8e8d0cfe132c0d64e1b8a4214ea6e8c89311350a2601c8a59144227944d08ad715e60ee41448abd1c3637445704e478dba06cc3724e1b80722bd4579828905163db401c8af50512386c56b8af3157a0a2c723887a9d0717942cb88049cff0e143158e4f845a3a0a723caf514b22bbc3b78f411c9e2ba41dc8a23144227944d089a306c23d542018b7307020e0c2c2822d01c2391c76887351086133426e85070c4639fc5564e1b80722bcc1458e1b1edb21bc54d8c19045a1f041ef8f4b19ca2ba439a873110261dd4583850c9cd718243114e1b90f62bbc56b8a5915e62af470d8a3f0772288c4d1836118aa042c57487b71eaa100c5b984a5070239ac1168aad0a0e1cd270dc3611e22100c7a542898072296457983b915ea0a2c7b6886f153610147348ae105121a8c4378a9b080a0d841dc838301b2306411687c114462b5c4d18dc30ce219cc31b885d0b3e068404082ed15d221bc54d8a2313462cac4098e1a851300e456b8a5915e62bd41458f6d10de2a6c144840507720d8451f861913ca268456b8c19070608bc06c8ee90c66193c5568f6f01da22bc43f8f718a323ca27b7c1e703321b7a70ec8a910fe14647764289877210147348ae1144227944d0836118b207a47258c1907063074371848d13ae036406d859108b2116c1448e1d1da23b3430a8ce916113db601c8af314b20a2c43d8af51ede3db45704e039dd2380a7b7c03914b20ee451189a306c23d2c2018b730706142c06c86369edb0ee41b0823b070a036471c4f6786c2183c6e24e39985e38e2730c3050521387630c8a21134239842ca85910c6e38dc70e4f618376033a7a5cf5515d13cae7b381ec844308841594e55913e23a420883611ca9220e5d58865045e06e418588829e230edc6024e5596a23c4472a4f298c221902792c3350f42201a78ec02900560e1a6dac0b11b693c0e44f823b1df7251c3d44ef58822320c6a4884b0d261e9444b4ef38f4a2c92775c15102a6068c1044ee582163152770c5171daf181c320488d8dc6042c4464ecd876e30747664e13880a384a6c0c5c90b01273e7708670807300e44e78d8115723a345694d81939e00e46c08f289d8b142475cc7751d6b1ebc3974d81939e00e452a8eb5076e0ebc56986af1b02219a75acad31d6a3a3455c4eb595a629547a58f2a9d37220479d49cf80723a6c4c48a09149a0ee44e7865b1d722ac475a846508c63ab275cc6190772196c7814e9b80723a6c1dc8eb91d1a292275cce9b07720a2c01c884510f211f479283b90d5e0eec1d7886708c611947794e9b80723ae479289b112da27b432d8eeb10ce2eac35a8d490822320c42586931d353ae601c8e8d1d723b5c7628efb155d3b5e7728e8d1dad3ae601c8f1d0d523d2c75c8ef49e97186476b8ba49e3b18644338ed71e393d2639a8eef93a61e4a764c9d30e613a2e34880e9188d39ae29885e71b0e194c44686e29ba71b7c36e81af03d617946e94e01880a35da6dbc5e718ca06543714039851600e46db8ad5149a2b4c7008e6b1b86293451983df06c21a8c56a83b91eb6193c550867302ae1d742908e8b07d22dbc2028ad110de2a3a745c45708ba21845478d150e8e0f446804e6b8d46370c08f8ad30ce63d3c319863709ba38e45668e638a12196271cc3b91cd21da4733840318593806745828a9baf199c2c5866c9b6f0a2c357886710c611747a486af007218646db89e1143a267452b8e011d920ee450e89e110ce1174231846510c6392c6eb8e6303d6231c4548eef114538066db828b10ea1abc01c8e391c022b2271cca570772307430c8e4b0cb6267450e89e110ce1174231846510c60d843ae8bcf1c763cec44e8ae715be2c9446687af1c7239ac39a4db78d5e218c433845d051636dc7a54ee1839e19da6dbc0390d5e0a2c7708db7051600e43578ee11ec13b261dc886708ba118c2328dd71d9219f436f8e7d1ed707ac7b3c89d11993d86433845d1ec20ee4231846516c6375c6f88ec91ece227446681eb1ed31b8c2c886de9ecf218c2dd8bb303d6231c4548eec9dc3219c22e8c731ec23b827b1c77300963cda770c3b910ce117443183611ec616ec5d9864702420e0c1c28403047621747708ae31eaa2b6a7b1c45d1be20ee460e8b631c96047c79d8b251ec63d7c32c87730bc218bc26e8e369ec70ee460e8b631c96117423283611ec6142431b80d90706100c42e8f551dc22b8a76ac10d1102184442184cd0c8136de1dc8ed516c6392c6f88db69ecb158c3c64f638eba3d8c6fd8ada9ec70ee44378ee1152221742018e689e9f067c06981049b6f218c3f1886708ba118c2328db69baf219c22e846308ca0d842078f531bae)) (q (ReplayFast.packedGroup 6 0x1ae47e58eab0d461b0c3608ac71f3a28644ee89990822320c4258ef10f3e1e6456e8ae51fa21a64661cb2519853c367e98f0d08220d84641865d07d13c367e58eab1d6f28644ee89990da63c34208836107d2216c5d581b91d6d3f4e7e58eab1fa53f563cc88049fa728644ee89990822320c4258ef10f322b947ea8fd315b93f5656386bd1f813f4e22e8a97143227744cc86a31fa21b047e14fd195723b743398ed31e9e080c7d74eab88220d841dc876f1906212c778838110b61e7c1178b6f1ea60d842088f1d10c22e3444b8e55116e19747554fcf99061044425859907723d4c23284631c221af47568f009f9b08746398fcb88222bac4ca8a15077239a47258c8310963f267a98fc78b323bee44f8efa8b13118c2328e4b1e823ab434285889f07181c0708f829f8b320c7788fc38d321a5c7084fc18d121a2c7084fbf8d0a320a7dec36108223ece77183829f4f1e5c3984f5b8662122a7acc2030df938e63038a489c471c2c4214e0585f6112a661cb091e763e5a627c19503dd241e4c78c4e843b08745298907148a2ea622e8b6e920f08744838a56930f249c2f4490785122944438896f13de379a441c4dd01b2189a10ec289120e08747ce8883175108764838d871c460a2423e8987043a330c578421d851231cc10e8e0a971b02c4057880a90b7118c7cb45238f962e3210ecfa7043a0ee43b78fb90d72392c1b08b61006225744c7823b1cd238e41c2840f13063d64070852310c908761dc876f1f4e1a8c35c8f5b07be08747028fb315b2216c55a4fb99d4208ec5064fb38d463d6c6f34fad945e3eae10183d1096d216e73484ed0806399c3cb885a9c0b383c702421d8d720ee41b083df138227f454f8aa31c1e08ec54e838501ce08727d3c6a31e7e3d6e05a80b90dfd3cfe5ae89930f993a960d781ee9d2b068c3814e9389d214ea5aecb5d19e71edc01980350e692fce05a80b90e05261e5758aed1f722a9c1ef8f3f1815241e14489071f3a261c5d4caed1f662a624c3cea51f61241e7118f5b1f7a241c7058af0920f0a24679828907720d845b0876f0d4614c436986b9130e181c421890704763eac38387091d423eb44e3c03f00761912483c3b906c2181c4218e6f0d72241c7498e95043b1ae436086c30772392c1b08b610ede3d6443287e50439241e30380e71822189c263859509e61a7c4838936930f0ee41b083df138e261c5d48ab2940f163c70849878c963e9c37c8987140e17e45b98858938f271c50189830f99271e3258fa717e6261c50389c69f7b2bac7dc8aec9f770a4c1478303067d3ee61dc8997142e28544ca89d906c20f7c35c8f3f158a383c3e68ab715b608ec3b48e690806216c42187970e0e1c2473384ef1f593d6e7118c731eb53ede2f48fb580da24ba7d6c3611bca39bc1c28b239646225a7d5c4ef0f36399a5aecb5d1f4b11144e34ba9975239a27adcaed06c20f7c4318f3f0c821cec4214f3f932e285c303860f156e383c5624e2385123cfc7d2887711073e747d888831f5a388c3b78de51f6a3eac5d58865151228ac3f28a93137a27e41b08b610d460f7c36186b916122a347ad8a8b0c0e39bc4528b25080613a47aa8627152203842914fb588ba28ac4de89f906c22d8435183df0d723d645468a8b1eb719347ad4fad91063e747d68e23952e11747114fad86c237945b08c1d16de1dbc22e89f9137a2a240258ecd1f59220e7ce836115d6276450a8a9508ba10146f2888318313ec66398fb09f6711747d54fb19c7a2a527d2cd8708fa21c45788aed19872aac7cf8cc307723794576876f1f4a2dba7d7c64d0ce21bec2bd85750c053e9651e82030d46267450e89e106c2115c4308f5915760f4432681550df603642eb8fa50705330e1dc876f133a28744f086d319853b365d885b90a7d330e60e804b1bca1b0c3608fad10ca1f9444e8b09119a3b340f785e3198604c27d6c8611c22178c4028fa98b2e38da7cfcc7315d93cfe1448f9f1e7e3a9443b4f9d87720ec454b4ea59f3a3ea45b7421d914e3a9410e4fa988ba2a5c1dc876f1c9611744de89f912f21a8c1b083df0d723d647d48a8c91070fa444183e69f5710146f94fa995163e9e3258f5a9f3b0d843698aeb13b2285454a83b908ba10147ce838307d20f9c5d58865091a06440dc830b1e553e7657583b9152a10147348adb06c20e0c78880d9156e2c063258b009e7f21c45788aed19e73e745b7421d9612238c4608e4b07720d843038e6f114a210c5928cf306c20dfc070828f02c6087479f4f9d9f3a28f41e886510406218422b8e4b0ede0ee44ce8a1d13c21a8c7ac8abb1da61bec56f85d71cd23e964058403065612ca7acc6c106c239bc7a28b2f1eb13e76725876f0772267450e89e106c230743608f3b1e8a38447ce8adf18222aec7d1c64b1da53e7e7cf88669c472a5c2028e229f3f11744318f9f1f431f7454a4f9f90c621c47324f9d84761e6c1c2871f01b637e27cdc5211f331d0441e86409f2f1f944324f959de23e4444b8f938d261e7c4244f918d2a3e3e20a884c9f1b245c44d4f8b997e389c44b4ef188260a2e3d0884a85130a2442281ad14e22994145887910ea1abc7784f8989c222027c3c307061e0a42778c86714ca1abc7784f8585ca212a778c46308ca11f453689f1136a27cc4b8897314ca29047c285311b0e) (q (ReplayFast.packedGroup 6 0x3ab27d6c3e11f570a2410e887317e617fc208884b0f2e1c0c10180551abd39a639e83e10f4f10441b08f108e7b0f84208821d05121e9c39e899f1c3a193455c83b91f55387651d8a351bcb0ee4734499f88220d8436983b71f56192c5e08f1d1bca2b744e88a0d133e2a8a39ec45d0da61cf454b8a8b0c9a192c48d8a2a8e7b104422b86d310e61cf47d68e1d1e0e19343258e4b135a25a44f48a2d1f9e320c4258f531f7b32ac780473d88220d8436983b71f7a2ae450089c51302392c7e78c83109630745a888631e0208bc39e4fbd8da6192c48d8ed9876e307464184111096379450c89dd13321664766ceb11c21246e1db870f08221fe41b08e4b1906212c78e8c1d0b323ef402587731236218c766877306c210441c180d91906212c2cc8f1d1c9618dc76c84dd1c2200fc29e491b8ee6012c7b187a9128e246c48c85ed1a953ef64fe89c11c223aac5e747a787c2104422e821d0ff21e9c7ce89f912f239a4641884b1bca3f223d3c21d051221cc1f0841108ba115c3d38e3b120e38747344e3b87c210441db8e3b1f5739a45594fa5876e3ef23d3c21d051221cc1f084570f4e3eb470e8fbc9e0f3eac51d4e1d875e0ee425b82031475382e7d58a2c9abf21cc5f985ff0eea157c381883b10621cc42e881fb069a0d4c00c825a8f4f0a2410e887317e6047c02a83b707c210441b086d316a23c746f28383045a03643d38633140f0edc55c8a01138a2a744cfcfcf10c6320c7838f631f811e9e3ba87a71abe1cc227ac4dd0c5d0f8622e821d06c20a241f0899f080613d44f08a1d133a2a6457883b907020e0c11780d9140e2aec60280e1147a194410183d11b0e2aac0a586070216315432286c10a323a6a503ce4b0772193451e8c1d140d13d622e8e0b10da100c22e846506c20ee47258e6916c20e041c1822f09ea3d0407380e116e22a444e8898f141a283c51a8b730ca2080c2c285fd15461bfc44b86a31c39383e05880ab0a8227f227ac40307720d841c0822f16c239a4436845d07be2dc45488ab313a2263c5068a0f0c9a383c51a8ac109ea1cf44314f578f8221524cfc45d08ae0d847e289e1143a26745788f570772392c60e8a071576039c1c2822f18223ac44cf4a07933a28744f0864b15561dcc02585210a7e14f45d88a069cff1ec457244f58d722b021f0c45d043a0a241f084f515e2382e54b886d1c1513d622e845706c20f7c1dc84f50806301473f8a1f153228f4439805984060f4425d82f308a6069c38181550bfe016273fc3610772100c6028e6908ba2dc44368bf3152228d473f82031dc717f43814e7f96e600bc018896b19d7080c1e8815496e31f0461844f58772117422b836109ea39a46028f5710da2dc4483ca911f5628d227ac3b9081e1034771890709ea2b7a4cfce111e76165470f862689eb115c22e8f5701ce0d841c2822f153221cc50f899f09ea33ac43186a30df21bf42ff81d917ba2aaa675c99d143a27841b087e71c223cec70f8ceb1cfd13d643984f50f89241e771890689eb080427a4ee387720d8411d8769070a187c6e2490790da2fcc22e8b71120e2a4272dc6090ccd0f8622e821d07c2266c50d8af117ee2a5a2c5c0d102090f8610e828907c2162c55d886d08ba2a2c4c18a031cb5162e76a83b908ba118c2328457081e10342c5823b06c23b8a2c5c4030b160ee43fc86d31f8a287450f8adf1eae047c02a87a715561dcc0258ecd113a024c46688f103de0cfc099837f1b5d0f8622e821d07c225940548a1d17ee27e21f0c3b908ba087414483e11cd23b5455d8a0313062a2c55987c11f4a21b442f4fcd98d620da7d9c0ff0c653d5e54c8a3d10e63eaa76ac3b91c770d847d94b5f86a620da3d3c5ff16bd1cf630786430c823b542dd8f3a87c30d84201858b07c20ee45b0458b9f8a278227ac4b9104e1c0a1f0c45708ba100c1f0873d09ea162a39ecabb145e2a2c4368faa8b1710342318465081e100c44e88bd1f8a1d7471d873d0a423bb227ac86308ca16ec20783b906c23bb432088b9117a184c30888b11eae221a1f0c86307c2103420784f50c1e190433686670b76162c708473d95be3b4c55544f590c6103420784030772117423184650ff20d8436984f51e76227404988cd11e207bc19f87a71dd20dfc39e4fc590da216239ec75d051a1cf47168faf8c22210a3d3c385025a08bc76a44f590c61fe42d985b70b763d8c3238641021a184427a8abb156a21b46b744f587721b4c7d78ee3045e08ec442887f128a226c48987a709ea166a7d7c69d126221fc1178ee39dc60e1210ec289043a330c5298b6f14a629546e48faf1f8a3f445244fc5936225b44f683610c9619345238a250eda1b041dd8c831de2350c7a24faf8d4611745228a53136225b44f684111f9a0eec51286c10d72292c7d78fc514913ebe1018faf10953f4e3b08a4e9f5f294c3cc8a4f14a23b4c7d74fcd9f9a3f464d8896d13da3f4a7e6c9b112da27b420886d31906212c778879f1ea63aaa7e5c21704813c363ee8b8c9d6f178c2cd4eab9e0a1af47084cc3843a0a247e68fcb1d5626644ee8a191e1a1ae475b83b71476193455c86c30d82320c77886990d2e330a75bceab1d6e28644ee89990d723f441db8a3b0c9a3f4c55c4fd1943227744cc8fd11fa71b047e24fd1943226643698ab90c9a3c1c51d4f0d9e1a) (ReplayFast.packedGroup 6 0x7ec37d50bd879e1ddc80450bb806a00cc3995035806a00bc01987790e6e0abc2b08797206942e60188033216f0f2c1cb50af802a00440098031006642bc855c4030732255420d90aaa16b237413650af806a00cc69c90aea1630c3485850b3843608441c050b18606122a857c0150022004c856c84b215726cc6798992a15316bc2f64fe392e600c40198fe2a14f1b942d885ea9ff313b47fc8c0ea14b14842f55007806a00cc80350a383b23052850c0310066427e21b8398a13b19bc3c8509b92ca257401287450e8616ec5848b2509de3c4c38e82310b32387c31150998d0a213284bc6090d0a189284ac73f0c81424e19c85e71015378e20b8de2a123105c1c0908f85ba122a846c0e1019d422e20183faa11310640f3848ca10f1a3c6035085858e1002841c8d70481420618e878ea0ff106c245507d859a0ffa767c2371d9d37be20c8deea0f71b0428e86409ebb25944ae8025189a1c947ae8720a0f3246c44050779102281a83ac41b180941ce6ef871ca0e31e64428506f976217a2836c913111e013c07384f0a0d71e8c73390698b2a2122833c0bf02c14196210828aa0c713ac2c8853aa047408c4c550618cce115c82fc15707f5240e213888b120541764378b80a0b71a5c4245059914a3c127a0c031005e3d0275dc6b11d75109644589030849415e028812ea0ab14844bf505388620fe2828c031006611041cc504f88560fe2826c3af0549412e18d83589ce7116c7394d4588ca3512824c3bb1809411e3f186c110d541162c785911899410e81f848d208306540c88c46a07f066c0cb8c46a07b1f8c3598862a07708d470f50398d822e7a81bc12f1d4a04ca81ac32b0bae2032819c87110b140c6208884aa05f09cc23983aca05b106c0708382a05708f4814c4170701409e73e886310ce404e4b2895d004a21841888cbf20261b7a812c2c70f1d408e00a801300221a3c810cccf1375406680c8848a03f186c421501d8e2a189a80dc6210709406642187110c45405e1c2871b0c5540562f581e50dc9404e0d88b26a023080c25d5009805e00cc804500f8ed208ec38f500d83aa073c1fe500b83b2052a804c355055d401e3d78734a00b390c469823ea0071c1c384887ea00301dc017803305560abc18b835a9fff0ce41464ffd86723fee3ee88069ff320f43134ff790060a4a7fac15502a207141044ff38f621e327f8c745021e38b27f7c0e91fdb13bc2738b1a9fd7172c33b4fe98f4a10744284fe78f761ee40404fe582020e527f1c40307313f86292852716153f7e223844901013f7621c843b01023f6e2d388549fb305cc33b4fd781ce189a7e8c5ff0abd3f3e26a852e9f7f145c2908fbe9f930bbc1ff4fbf8aba2ab27dec3fb05da10027d6c1c30df5353e1fd83ff063e353a7d5c2570e613e9619c876f10153c7620f81e309253c1e4258849083e10742c88fb69e031c7c76cc83f07013b560e482049d5b095c3dd87b907260e5c0d380809d57282c00c8017135d2c6611a8b189cd3108472ac7a5109538ee3848363108514ce382874d0fba14cc3a04e1d807e38ea299c7dd10c616e4299803f10ca38740df874d0e0a1e645c688051146249c38e85b90b1e1abc2f44e3b964a281a299c7dd0e9a1c143cc88050a661c7270ec30d17712d261eb8bec940f16e44cfc1bf1611246e30885190c891e9e06d836507051cf66d88b488b131de4029855c87c31ca439585a880b30f84208884508ae087414483df0e7a113443980590f4e162448d8a071c39246e20883611e22267a2c4c4110da63794725898d13a228347e78589133e246a3d3c3df108a113443984570f4e3b6451d8a078ca2193410183d11b0e12ec1798453034e052c0858a069c17006400d8042940f2ae43038c9715511e9e208846308ca0d846418f1d0f4e246c73486850ca239544fe8eac92370ee46418f5306c2104478e884b1c961b4c483891b0c9a28044e28a9d1e023f3c655491b920e320c208884b0b320ee47a983611e3a392c36989ad13d228b47558fbc920f19443258a2e8f4f1044425879706c23c7472583b90da6301448d85ff0c961dd44188a01138a1f6c7e7886280b3241c10e828907be0f84422873d089a21cc5f9841108ae1e9c02c8e1c8f4f241c1f087a71c75241e10e828907be0f84422873d089a21cc5f98457120e281c02c8a3a940f241c10e828907be0f84422873d089a21cc22b8e0b140e361c72a8ed51459382e483821d05120f7c1f088450e7a11344398457140e361c7058f069e83080c0aa4f07889a28bc76ac3d1040612ec0aa82f3034e114a705c4111da9281e1ef88451f561132483c3e108220d8478883e1120e281a6afc6bd179d281e7d28ab8920f087414483df07c2211439e844d0da6241c48dc91b1c9626045034907843a0a244398bf3023e0154208821d0512212c3cb8d5e8e7b0f84208821d06c20a2439e89071e22117422b8f0708ba118c23284571cd219447054e6999061a141b084111e3a27a475649078e7a0f84208845d08ae08741448e690f4e241c6f28f06920f2a4443989069cd31cf422e8457043a0a247348f411e0f2a5c4398f069e830f8422e8457043a0a247d68e0b9caa2a244398e0a9cab0ee4208846306c21dcc7258f4119063c741c186850d2e18847078e549f5b0f8422e846308ca3eb47df897913f2))))) (q (q (q (ReplayFast.packedGroup 6 0x250c6378c950f2e042c4c983ac872301e44c7802f006640241aa897f054a14841c84c9593460054008801300f2263c4d58eb10d9a2554018847d014e09e46378c950f021e5c03c898f047614cc4cb87050e9e1d0c14690d90fb60cac86d898a992b004c00880150d9a255403c898f014e2f044d1803108fa25944ae826920261cfc64a8864a027268c4b2895d004a1914323861121952c8e00a8011002601e44c789ab0e9e1b344aa89a30062029c4b2895d004a435c4a1823b18de3c4c3cb859713260eb40858b2321c221544d9901312fe148467784e30c8a1b04865c6c30c2638b2809c79700f2263c4d185330f4a265c8659012a1c3004400a8013134601e44c7803121be26cc29987a5132e21cc809c98b2046310c5d28e7d2025437e6678871130613444c54b2380f2263c11d87050e9e11f400a801300222ee43a1828d1646265c3ed832b12ae344c419898b10de43644d94993802642044c950098ef6402286ec5330045436e2ff8836a103420413b50d980f2263c3b48965004a08ec8358e691a920a3444f88f1067e0c1c1828864a1af01e44c7802f002a004c0088033055640241328bb9004542061929080a18312dc259882b10e9400630790c096471d9c6708535051d20be195883489c71384383872080ef2574012836506c621fa018c015002600444bd89ab09c600c4011900100ee250a1c8c26519c101de03c898f006a00bc00a80130022268c3ee89c30a423e9428b895700eb175c2ad403180ee01d41c886cd089600c2411c32b09150e4641780318026004400a803300620e444aa84e3135601e44c78ccf130600d401789a30c0e1d3c411898b21a62c8c4ab855b0a2e14bc6cd86410b921ae43388932964701e44c78ccf1306029c00a8013002226ac3a784e312f600bc0198b230a4225bc67082650555434e03c898f0bae17fc4bf84ed1c35208e6678983002a004c0088607134600cc018839112aa138c4bd8035005e421c35789b30c82302c28b895710b22174411855a905f138c00a80130022333c4c1807700ea00d401780330d9a268c22a860721a61f6c4ad87b10f1e0fc4163885510da262c35784d10c82302c085851712ae0eb42ad8277105e0aba869c079131e0054009801113561c143a784e3006a00bc3a085170a42255c2ad85ff1886262a865c035005e00542ff855b1062174429750c18d72190a7a0cbb10bd9138e018803309c63d02836c61d1086030410a836a89c7029c3a58079131e333c4c1897b12ba0094860899720da25bc3bd897f09da1c1438e8b4f05ca08d486580e101ce03a486985930b32138c2a0887f21ab223c02650d392ca25740128b25112e224443f804d21a3146c29e50cb92ca257401286270c56210472185991bde225a836c74b00f2263c4b2895d004a08ec5918c6f1e2613bc27390c906ca0d8c43f88851b060e2420b84191135360e03c898f09ce13bc11d896512ba0094073906d1b060b8414950c980f2263c11d896512ba00941c28de301ce360a591c079131e08ec4b2895d004a13b45a7876b1cce20f441f87090e0e16643138def1bc62c8a860c0790ff21dfc3fc801500221d2c667898300f201dc01a802f00661df486090cd02160eac152832b06b6268c05280a10fba1344297811d1016262c2eb86510ab143063fc8079131e01dc01780332156432c1524cd788c22c9a4cdc6b910cd25ae30786a50c85029e00a801300220ebc4d586cd12aa029c1da897a814f00540098011014e26ec4d583af0d9a25541dd896b077225bc03c898f005e00cc3a7870519ae193c4cd897f06aa332e2908ccb0549335e00880150026029c66b89ba933700540098011135601e44c787050e9e00bc019864f12fe1df42908ccb0555029e053899aa0a31a3c62640a7875e00c401990c1014e262c82890c8a19f1abc4d150cd80f2263c1d690cb84ca2ee44d150c9875e004c0088015006600c41c88955077225bc03c898f12ca257401290cb219220fc420836506c60dc41b9874f169a1c84312859909ce1a3c34888851366226c82e879d0045432e22b8ba51345414600a8013002241444aa90c3136610c44bb8361219301e44c790c78e0a43163038842a187100c85e505188060054009801120a226cc85ec68f1099029e30c83af006200540098011006642f44db80a712a60eec7a050bd875e00c401990bca18325ec85ec3b51e830e5c4b940a79e82194405350bb8e161c3444250b98ce242be2e9878ca15b06c40d98866a1570c641ad407980f2266a82ac3d1040612ca69cc467175501e601a80331a7200540098011215a01e44bd80150026004401880332155401e1b2884280f301e44cb9007132533ce2018431199a25da03cc7f90026004400a905512aa11f403c89430eba00d4019873513461e5c3ee8805198633ca82ac031006640d61e4839699e71f74679832f100d33ce4b2895d10ca2ec464ac863037e22b203ccccf0026005400890af136e0f3c85d8779130601e4053c98312fe00c401786570ca6181c2908203192a191203cc0130022005485789b7217a008c3aa83cf006200bc03c896b02a2042c81a860720aa191203cc0150026004485789b7217a008c3aa83cf2172255403c80e7206a25fc30385211816304432286a312b6042c679902f1366425c81189330ce215ec30180a7217f) (ReplayFast.packedGroup 6 0x6840be4e91802201140218e9110e226a477989ae9f1b0bac1654f5d834612e2748c4411d22215a4cfc5b1133d3a464ad87b1004626a43ee89a91eba3a444db4f5d935200444968965135e01140218ef387920eb4753c4571749259600889649d2300444968c9f127a10dc4ad87b70f7e2c4c748886b13361a8c499817307fe1e2433a4e91802210dc022804308ae2e6c0cf83ad07320f2c12e4ddf8d8611844354ccf8d5e1b7259fc41b10a12c6627784e71631268e186907693272d6c4c7c5251317159c269497b8e0a2574196897712f5260e32285b90c850cb65a689cb065925ee7168b09051a0b84592497784d23a743a14973821e190c0d9812c92df190c851812c8d9b09ec14387450e8604cc0978307035e1b324b2c8711bcd009638f8239046200944068287026604bc0ca810d163500964b28195025a04cc0868287110a201c495802492cb01b444d892f110a17a408685af0c89257611c832d84622c6a053c6070c4e08ec03c84e7070a0e2441f8365207e1c7c44282e7113501e611a8363070900ce1e783ac80631bbc2ac402f8d7238f2012c5b30bd100560e5811c8027204437f401180f2263c053803312f6004c0088015006200bc1e5895513560f4c4a98ccf1306039c185874f04f21c144b2895d004a181c5ad862709de13b4273832d046a25bc20c9043184a078c3d38493021e22041828b0892df25944ae8025112e2c9443f8891021a415a196c079131e0c2c5a6838913260e12185c417047a0e2203bc521006b183c3528640805f00540098011128600cc4bd8079131e00d4017830b13160cb430c860700ee254c32a81e91b06255c4b78641167e1b8a4b7c30b219e262a196c011002a004c810430b802a004c008896f1266408403c898f0c1e0054009801112861d4c019897b0e0a029c4b2895d004a01dc4a989a3047608e4118897313562d6c4cb8e9119c21d0c292832d188e425c343868313662c9444b90a1161221fc4bb83110616377c1b483e6865b01e44c7875312ca257401280dd1fc20cb4188829102561242748c079131e08c411c896512ba0094134827f1612228c7f180e51d221a0c59249a380f2263c00a80130022250c78984e709de1d4c382807712a6183c019897b014e25944ae802516b6265c4d1874321923a9c74e8c4716121a1c59249a380f2263c4cb860f002a004c00889430ea61c145ad896512ba0094716810d2002268a4cbc10f132d3a9e06e80e5051e0a340918ea7132f1aec62a407780f2263c00a80130022250c3a9803312f61c1401880a700ed25be03c898f002a004c00889430ea600cc4bd87050062029c667898312de01de1e689ab12aa403c11d8f8d1e262d3c03b496f8c0e01e44c7865b0da60054009801112861d4c019897b0e0a029c4a989ab16b6408c77987430fb63d74087810d219625bc1188b4d051e0a343cb812306560ce47538c47132e1a64869883710da26ca7aec079131e029c019897b002a004c00889430ea626ac369865b12a63bcc86487050e86408c3038b5b18aa409c7ae81e32136432e3f489a2a1930ccc11c828c9ebb01e44c78015002600444a18753006625ec053896512ba0094096813101ca03747538491051a0c441188fe09d4f01e44c7896512ba0094199832d050e3a9c7ae50278d86268a779d0230c0e01e44c78015002600444a187530e0a2d6c019897b014e09a4133896f18aa3bcc0ee81bf02620a042484ef384d2099c4b7860700f2263c3a9896512ba00945848fe111e6037462386271fc604b4277827f03c61a7c7798b4c92df25944ae802512dd408e3038079131e0054009801112861d4c3828b5b12ca2574012864519c2043c08682691c5a2c2427384d311ca404e38e90098b1a159a7f1c079131e181c31384e70ea61c144b2895d004a04bc099810f021a078c716828f052208e4196909a9b071d4c29084ed195d01de2cb84e71b0601dc8644f8d80f2263c11d8c6f1e260e241c282e7132710644c94ddf880a3f8a679c04b21a1325620f8b238d1621324c9c079131e2594012859709ce01dc44b497f8d7e219a019c033134525be08786cd821a3f82019c079131e00540098011006226ac23e83c912aa0f444a983cf128608ec38280a7201e3ac43668f130b2e2594012803312de043c8568cef0c8e3154096852509e2038c7c646cd802a004c00880310792029c1e783d112a611f436086c3006701e44c78015002600444d5870512aa250c807823b0e9e25944ae803312de1b343a1886504d222b2366c7dd0d9925be00a801300220b9c1c480e720411b364b2895d0fd22c2447a8079131e08ec7898597004a37ec3d583918846038c1c44033802a004c00889ab00f2263c3a7894312aa25944ae802500b230747258dfb10c900c603c898f002a004c00880310d9a2554382803308da25dc1b088430c0e4082019c0150022004c03c898f13561d3c3668955134600c4019896f132e21bc43983911366262c81189430d5e39a4835902692df00cc00a8011002601e44c789a3006214cc86689b30216437a019c0150022004c03c898f13561d3c3668955134600c4053802f006625fc4d9899312de0e440118bb90fba0994152832b1bbe201a4c9c079131e08ec637879719e6215a4bfcb23002a00440098079131e26ac3668955134600c429989970722)) (q (ReplayFast.packedGroup 6 0x1e5c42289a70152258c5098235047a1ec44408885142e248c5cf85691d6e0e0c420886312e61f945844eb7926a280c054896301b2038c31b889b0d3a137475b51559436181c05c80b50dfe1a8c5f9864310b2100c42a879722a2454e3828c0ea2a3181c4d380a912c627fc32889eb021a039c6088627071201e42738b19047622040ca889100a204ca64ecc9d10a9447e384823ea13702d405c86fb00e6192c88f909aa29f452c351887113f6288c339815714261edc7aa8403229e1f6c430878f05620fd41f589f6a29f288c04b8099193e27dc1fa914d8fea1e3a795c9a70152122c246904306623caa8a5ccb5144545263b78c52a28f219c51151458a42270a8a1c43718594506164892c980b1d9c5a74bdf877630140738bdea27f0354339513d90de2f4a89dc2e1091544e61e582a4a26f1ec4618513583ba1232899c17b07fd44c645980eaa25f045c0a5512d92c602a444d89a7225a099c4424d538846354c1c4512d934e02a44b1889b112e221445b8363056a088a895c63701a619ca7dacfb50bd544a649485eaa24f100c1c4511d8eae310288dc17b0ced44663518c0a9ea31ae46f64c8986c63d42636c4dd0e5d13d605c80b3223231b427a8c9113fe322450186070c82145c2af8775196b31cc50b4c91934e02e405b80a912c6148460586471f3220f430986110fb61f743f388670e8a285c50981bb0f5e38b46488834991332d43ba8509142e32243ee8f98a23302e405980990e961d6c7e789fe98db1abc50580b50d4602e437d4be18fd21b363a3830d10c913d650786cd14161abc50786cd1416026404a86cf0e9e1c1405a80b3012e44744f5911b09ea18cc06c81011e4e2f840858153075e01e48938c8909ba1c8411d83d313dd2f863a78705017202dc323886319121f6c3ee84dd18da285a27ac70509ea1c8488c822d14161c1405b80b3046a08ec4f791270a4227fc65a877b142e21ec5dc83db17c1449e4d380a912c6190432387451f32184c308830f0fce2e9444291258376229a366c6cd17e5447650780950132282c367911b0c6613d408f874f0e0a269c0548097012a258c04c871d0e421e5c172911d1bda447c50f8c430a6632fc3d18eb1174a1fa40368b25125e2c240dd90ad224733bc890c5eb0dc5447e038807310ba19cc57b84371e9d447638289a70152258c307899b2002328442186410622043c08682151fc1446e04b80950132280c30386411912137422786230cf619c46f6511993e6445e080863298c71c8441f83848d9b1d3c88b8a1f1d62446443b8c6313e627ec38289a7017202d405489630df61a8c433886308ae118422f87db113a228c50988bd0d9a27fc2908cef0e8a3bb47f8810b04ca2de44f746cd817202cc04c86cd1f9f157c7e785608d9b1d3c382870f134e02e405980a912c60264039877b103a27bc1df8eaf223644742ac84dd160e1c8438e85130f4618cc44b80d9020227ac3668f1ca23b14bc26c878ca2371d3c382823104ce1c8467084dd1911445e88c89fb0e0a02e4059886d142e2ee44e185170a4232244ff84dd0abe1c84108911698c744644fd8705017202cc6318a1f10da285c4e185170a4232244ff84dd0abe1c8411a911698c70db44fd80b9016a0254038806f0132211458684550f2e284c37d86a30da2218c43387db18c619bc3c6511990e221cc50f8533142d445e38789a7017202d4054886d0df6285c3bf86a30fba2ee44e1827910d6377c293845f222b024c889c8e104d94446670852113fe2ee43bd8a168fa302dc05a87d0a21f1ee4280878d0ba2136a886c46d2216067c588510b87920e52884c3551065441e2228b12a20b10dc1fc4f77960e3dda881c01f020d44061648792a1f30e5c1c981a721f143fe1c990fd886610d404050fb872e0e4c3988733034e169c87cc2fb010143de16383f9064e1e3a87ac3051f2d43ce424884d0f3e105444b4ff19f32190432387e7107a18443098ff0a1e31c4c3d44e3f8c2a38fa877c6651cb6219c2db81b7017e062c188889d114e2c2446288851bf20584876c36710852c563548ca10c4613bc2768e5b10ce39f436e81b706222c526e6c66d0cca06dc0c78dcca1d7216442a843b175d43a6589844910b1439e31b872d073143962ff864b0df130de3d18c36a1c7104421090e188ce236c44b45db9c4e1b7436f85db03262c9a86fc84d21b71b5c24650d990ca2eac85683071611435e2ff88730e05434e016802b0e4943463898ed89fd73fac339495393d6006400d801712a5433e2f2868d199d43360f386910dbd432e0d38104a1470cdc5934f2989823ca27eec85d0806124a008c0111fb91cf6008873c9fbf00447ef4e0b8022382a291c0110a453f9e0088fe69d5b00447564cf1802233c26f3c0111bcd39b60088e6c9b5300446d44da38022368a6dcc0111b710276008809c9b2700446c94da18022368204dc0110135010e00880429af700446bd409f8022027a022c0110089011e00880468f8b00443e24bd580222f526abc0111aad337e0088cde975f00445d747cd80221f325b9c01116e52fde0088bf6968f00445a3408180220202595c01116552c4e0088b12965b004459650a1908621246a484c50d261a3c697509b8a1e18da83bc6b910c5415e3278104a04f193c0a650238b3e15fa810c2f306b53f8e1e08f2c9de7) (q (ReplayFast.packedGroup 6 0x2ec0845165944645948c4c867230f06ec321518592c602a459289a71c22216c43391838d862c228c0d0651de227cc4fb87d188da1f428bed16b13f6059c8b7865113fe186405c911990e64464694517b944645ac4fd8025143e45ec36086c322fa285c43980b9016e02d4424884d0f2e100c41b9157097145fe22b8864a2fb288c0b3917922d627ec0128a1f134e02dc0548963109221341738403207e225c451885b13ee11b482a517b804a287c5119179134e02a44b1917b142e40e4424884d10c6219c32182e7207e1f940dd8b26a2f7288c8b589fb004a287c43980b7016a21346068866a2f3009450f86971092009450f86970b2e31328b5c025143e059c8b7865113fe181c8bb917122d545de20f91758d3221328b5c607144645ac8ba89a701522e848a888a2a2eb059c8b7865113fe288c50d916b004a287c08f86d30152258c44788c7124e225c0f6841d22e60efc026875b0a42212c29f87a11e8145ce20e884b05c2124a8b8c69709d2188a8b7ca2322db13d450d516b944611848b28866a2d302d4059806f22cf05540a980d1021145963618a22a1470cc485151638f420cdc403515f8e5e1cd41508782a2b3199442485630f2e1e32662ccc5141d455606c814a82cf059c5114c7fa03213ca0b3c16717e6181c4f58025143e18644d380b9016e02d4054896322aa285c37f86a310ce218c3ed8311106e20e43cb874b0cae31fc3bd877513de283c4218ba10e3e3abc637884922ba190c1188fc301260434450515788ae32b28aac167017202d460a8c7282cf286c4f58167078245644fd4ff7a1b2123249fcbe9127e1b120b3c60722ae059a145c41d0515059e4f5915913f6181c511915d22aa186451184f50cae14c44f58607004a287c8ae915910ee27ec7fb81670d2e1a644d380b9016e02a404b809512c6026448a8b25083a212c83c82e10f4a0b942458a0f08be1dd445388350fb6457c3ae89ef1f563c9c8b0c0e70711457e41f8607134e258c3a087430a4a086c27988850182189a8acc025143e059c34b86990c0e27ac30c86d3134e02a44b18873142e288c27a8ba10cae14c43aa91590fca457458488a3164a249c3d0906f10960b7c406515d821e1b0c3215159804a287c36988630d8645648adc7a110960b7c4035159934e02a44b1806d164a24bc584906f21ea202a7fbc6071fee455e5d08a229d6716f47594ff793d6009450f907513e611f4303884302ce1a5c34c80a912c6288c43b8ff7083a2c9487788670d864552877c9a70152117c2308b089fef186427a865718fe009450f89eb02ce1a5c34c8607134e02e405b80a912c6212c83c88350fb621946ef845f114e2c2459287a5141e3eac39789ef09ba1d747be870b0c4e037444241c184a20e620b3d0ef0c0e27ac0128a1f0152258c7fb8a1710e627ec511862501ba0394311884d10922e4c2cb82e711162c944628167038245564d380a91d622c248a8c45f0fd221920e0c10f0d8642b423081c09fef181c4f58025143e02a44b186250c463044426884901ca13742cb89f305ce1e5c3cc806d141e247439a872f045a095c3a589ef14464544290804b0c8a14fc0928ff6a2a31d2c27984c7098232ca877ca2321de21cc50b914f8d7231ca877c6b90c0e453c50789a70152258c877514f804a02d432d80b90132025436886fb0c0e186432b88770eea284c311914b8f5e31b28a0c4dd16f943be312862310c6139c877509b8afa450283cc797004a212c50f4f2b8816212a75bc10707312d4e20e848a95ef16c42de8804804b02d405c8b53143621b48a586a30df6288c50b8097012a01c404c80730d7237b48a78a0f0ec2284c0128a030c9a19cc32586710afa143c84d86370f2e214c3c48f4f15ee44141cf8e77872630961168b4c804b2d4c05a80b9143621b48a586a30df6025404b809914461ae46f6914f141e285c36086c310e227ec36989a70152258c303802510ba1f742018c9f13ee10dc79383b5184a047c3288f2b13fe117c2768e3b1612229c31388bb01c2044c83c4c2596a621c44fd8a1b0132025c04a886d2296288c35c8ded229e009442e80b501721a8c37d8a0f142e1f7464f89f7086e3c9c1da84030c32269c054896313d6195c3d380e717be14c46128388804b2d4c436914b012a025c04c8a230d7237b48a78a0f0e0a00945a98a1b10e227ec05a80b910da452c35186fb142e288c04a809701321ae46f6914f141e1e5c4298e770ca227ac1e085310ec2269c05489630e3a1c7c11683931d6d30966128b18993b4074633402596a6286c436914b142e288c04a809701321ae46f6914f141e1e5c3b08b4d16a6286c43889fb016a02e4436914b0d461bec3698a171446025404b80990d7237b48a78a0f0f2e214c73b865113d60f0429886070ec2269c0548963045a3274313862509de139c38a802513de0f2c75bcf27218a0d9458c8375184b45446124c9d81b2039c64e4e779436454c4ff4c9d873227ca5cfc57d0ce12d4e05c80b517e61bfc351885514362e7c1d78b5313d6194432689ff14061e5c05a80b318aa042c0a580d91ff239da5cfcc9d017202d437f885914461a8c5cf89f3088210dc4fd8e3d13ed2e7e50d8a0f017202d437f8099012a1b4442c84030cb6288c42a87970d462fcc36991551406193432589eb13fe1d9c78087a71ee2) (ReplayFast.packedGroup 6 0x31bc3cb80a9143e10c442e40a99916026404b809509363c9c61d89ef18de08ec78985970e0a1f444f580251416269c05489631a9239a42998e3b1086225c036836510fe24bc26084e30e821f9c6fd85eb03be1ad43714c8b8132025c04a849b1e4e30ec4f78c6f0476286c78985970fa227ac1dd870512ee00940d68841098a0e041c282e701c6036c8964c3b8132025c04a849b1e4e009450589f313f6269c0548963187635146458f39143e3bd466588a29e730f3c05b80b51c06219c43184570fba12ec4378a169c0700943578a0a991700945058c798d662f3a61dc099012e025424d8f27004a282c4f980a912c627dc61d8a1f1a9239a463c808f01222eac73e869321c131e650d8099012e025424d8f27004a282c3e889eb077630ec50f8e691a9209e44f989fb134e02a44b18c8b18f21e8c036889f164a24bc4708c13080643446658b0903be1ad437188670bd63c5c29c85370e421d1411a826c99971fa4432830d2315322e50f89f313f61e6463cc84b0806304a61dc9f313f610c4609c0b7016a0f3c60947d18fa2280c04c8097012a126c7938025141627cc357860718aa2e944318ba1218e06ec188836122f51f4604c8097012a126c7938a1b004a282c38780b7016601c48b6864f13fe1abc3e883af077227bc63c8c3b041e1c241308cca98f3184c6054c3b9436026404b809509363c9c3e883b9075e0094505916d0d5e193c4ff8f71023e27cc4fd89a712c621fc440888f009a3ce463c8a1f174a269c05b80b50152115c79d8c3b096531e604c8097012a126c7938025141602a44b18e691f151f460128a0b0132025c04a849b1e4e45b4357864f13fe3dc46458619023e1f4463c4c8b804a282c35789a70152258c420836506c62e944318ba10c862214188912498f3009450586af0132025c04a849b1e4e27cc4fd870f016e02d47018c8b13de06b411d89f7070211b463c4e038132025c04a8f27134e01c44b1822d04c20e041c2820f032e380a645ca1b016e02cc15782a504ca44423e8c9f307a227ea24dc9f313f6126c50f80251416269c054896319161a4c34a83c90fa227dc7588ba51c2239562098e54a347137438e4c8b93e627ec24d8a1f109a100c1e489f313f602dc05a8c8b096546860be8672991700947538a0a893702d44f989fb088202dc6458a1b13e627ec22091a10f2e2f4c89e849b142e0e4c3b08c24a34327cc4fd919f888221728cec22d0e3d46661e4839aa193007c08250a58d1e21224f9c0251416286c23e918d0fb6284c3ee8a1713e61fa43f389a701521abc27a919921921b8c852811f0cb214c42f589272336228a852c02514161abc50d918d0fce1fa43ee8a1708fa1f6c50989f309ea466486486e3214a466e2308ba4a14b269c05488a717d222ec49790a51dd943263a780251416269c054896303ce07a40f088a7114622ec44b8eed0e7e14844ff877b13de0efc8645199804a282c4d380a91ed207a40f089eb114e22ec776852113fe193c50186071b9d465e17082e7092546562cc85930dc9464e16f833ca3230f341c94ec18d663b028c7c74f143546360128c431415462e3828742a30b100c1168392a1df1e7444b4cb58f62217259cc2af055a089413049f3804a02e405b8839106a1ec443c41678f622152012ca1b02ce280c01289ff0c9613d451140738f2e2ce2012ca23143632d44f98025143e01cc4fb840b02ce280c36980a912c61174877517d832a1232877c4f50c9a123442589eb03c62e4c4cd848b0b320b84782407380e6288a4f9c167140602d405983af07820ed44f589f32137193463b407380e6286a5f9c6a310c501ce5f98025196a11f443b87f9143e01cc0b38a030da6269c0548097012a026427a864d0dd227ac1e0886310ca377c36086b908ae117c87788a31bda23cc4758671166a45f484d884d0b321a6c0338f1d033206548c0cbc9067945f65f986e9166a19c40128a1f10ca115c425909b8806284c84d83f880e7284c8be87db17e6286c51184f50dd2025c04a809920f237b43388b350afa01cc49650798c1e418e35c8c0a80e7148450d875b004a287c65a81670da602a44b1809900e60b245a1878f0afe1e5c83c87af0cb6212420f841d141e418c782517d996a11f45f9802510ed3d16345868916491f6628187d8996b2fcc4fd8873142e288c5b78095012e02645f989fb144632d435c8ded0d861b0450d84f50dd221cc50b876d10c23d144fb86710ce605ec4fb8bf313f6288c4398a17012e02648bd90f5100e1e5c509857d125a0b248a6517b934e02a44564f45804a287c5118a17134e02a404b809500e201bc4b1809907be118c77888a321e63d140cd884b0f2e284c339817d003a45e6165914c996b27ec5f98a2310e632d28b7c01d02f92fce0128a1f017202dc05a86ff0d46288c8b78a1717e627ec43188670fb6115c41b84b922cb1e5c68f4bf3a2de285c0128a1f017202d437f91651446059c501865b17e6192c4ff86a30da602dc054896310c61f6c41b88390f2e1d2c424884b083e107478285910b2a386a8b7c0b9016a1bfc511916b8d4631ca8b2c0b9016a1bfc04a80990da1059e30391651446059c8b78025143e45ac4fd865113fe2e848bc86190152258c8bd869922fa285c1e89181112e22a48c289f70fa2325c08f80b5016601bc08581130296)))) (q (q (ReplayFast.packedGroup 6 0x17f45b9885e9d7317047984115822a026a757c1fb1e4d39b62998a6a9c5b009437782011aae20da705c0cb02c1380e2e780969bc70bdc1fc421f843e0aca324c6c310ce06ec3244dd38d8e3c9a6ddc5210ea22efa6d7c6a50db9367e53e823b1485333e540879914f9331e06a817c998b009400b8e0a99231c146484cc38e0a331a648c7410ea61d345294c6d9a6e2ac43428abe963b182c11a8b1c9633113c3384a23834e115250fc0250032006c00b89b2943715742af85a30a25285e02982ae9427014c1564a0f864a025601280949407106c501405986da0162505c279198500e61b680388fe700940cf80808fe31fc405287f2940f37c46e94a038846438a02cc27900b12576015895c93ff00ac58c49ef807e3f8210ec36d043927ae01e8e2c939715ac88749a7878241d24cfc0ad1ed5258e1d88de2925b1d4c4e548578ba6367a2e1c7731b5d158e3a98eae89eb02c44cf4323807e281a110c3cf205d02e616d8220816f0c746dd40b5844e3e32059c55d0b861582054c0250032005c00d89b6802b035400a409981ea035a04bc0250645025600c8e6c80e32aec2688af4804b0094511406f84b61cd2012c0a9141e32444ff802514361dd43bc8099012e13d2012c8570132025c04a85631e4e00941da8a1a804b286c49680251416215c04c8097012a158c79389a700de287c64880b5016601c48d88a0310820d841b280b7142e284c1c480d901ce27ac05c814b07a627bc12d876f06720a4c14684930916013c85881e112c6223c31188db199e11aa05cc0251416042c2688a22816f009450580b9016e331441a87db1886288a501d1b100de287c0548a0f18da285c6628a030e5d31b604c8097012a158c79389a70702284e3fc806f143e215c201802508fa27ee43d8858934f02a44fd8a0e92c7083c30e8099012e02542b18f2701c2215c0128a0b134e258c0f086d70c823e0c45c85251101280e04c8097012a158c79380a9141e08b439691b493f708b4701485790ae286a441c43110b1215e64889ff0152283c42b89ef0ef2220c496ca03228e284a441c0a9141e32444ff885713de1de44fd80251416220c50f892d142e288c609c7dd1885220e0128a0b0d1e220a4fbc22d09ba1cda441c099012e02542b18f27190627dc62e8c1290af215c441806f143d284e64889ff01522f1c507488390ae27ec441892d817202dc662886f1075220e42b82790ac602a4507809701321fd450991111d91215e04c809704f232444ff80a9141e1dd451184f58fea02a45078c9113fe158c27a8a130a9e444468e45638ac602a45078c9113fe1dd450b8a230fba46322b1ca1b10ae27ec64889ff0152283c0128a2309ea45a428484fd1406158c32a8607125a0f5c12891ba8ac7286c501885713f6009450580b5016613d432a83d701e6158c0a5486981b20e52037c06f0f2e32444ff80a9141e1cbc63685091405215e43480a9141e32444ff85091106287c8a380a9141e32444ff872f0eea215a441c0a9141e32444ff850900de3ae43cb874b0e5d21a623e8025141602e405b8869143e01bc3cb8a2310f2310c3ed87dd106e285a434c0a9141e32444ff88830eea451c42bca1708fa00945058a2310ae1abc3ee843710d227da441ca1b140600945058c9113fe02e405a80b30c0e288c27a86af09a21954320810b079a145c2ad8883029546ee0548a0f0e66220c1cb4c6d8152283c0128a0b00de1a3c3cb8c6d189946e600e825119bd46de47a8b08a36b31241c051b390f6215242bc02510f6215a610c1e1184146c60548a0f1c07451c3984c919446286c0548a0f0eb6380c64851af8d5219fc36e51ad87020e248d5c36501d946a606d8384a34f334c338518f80960ef4149516d93a60fe28b4c0a9141e1cbc8a3ca13222302a450787970f6e4442897c01d020933160548cc4a22301bc50f4ccf89ba18640548a0f004a282c4d3807112c6333c86786af0bce3ca450984f30f6e244c39a911110fe083c12d51118152283c012872f0e6a1de4150865322d101be0128a0b00de42945014f39964a267a2b1c10b09a101be0128a0b012e0254037809922223c9c2b18d0f1bda3ce40828f4f109640c420189f7166a0fec3518457228d3ce601285630152283c731c6371cc618ca2b1cf390ac60f6c8c789fa8ac702a450785631e7245b4125892d01ea02d4059912ea2db158c79c80b7016645b407a892d07a6469613882a4a2db3ce41e9916ca31f026404b809522222c34793517b8a4214ec36a8c0aa2db00945058f390152283c05b80b501660554157864f0e961ddc4ff8a170a42179c617853aa25b0404892c3d9072d44460548a0f1e72095c70ac84b0806277e1e583928ac702a450785031e72009431786370ac6095c08087330ef219622b1c0a9141e140c31b862f004a282c00f8097012a01bc04c81050c9e14b470a85631426277c6f6867f0c1e1a9433250e187aa0e4a79cc9ef1d721d7450d4eb9804a282c0548a0f14461abc6488c4313fe1f742848a171d72284a054c0a914453bd6113825c976b2ed42ac4d3b8c9e18ca645c4ed045a18ac06c839a9877040431b4c2385921e3a4f9c48d09260c1419e48ab915609b23e8cd3b0c45126e20e884a83bf1c24108871e835b308c13640a9a31e026404b809509363c9c0128c3b035a27dc4f789f313f6) (ReplayFast.packedGroup 6 0x4a8435186c70ba64b445ec8bf710ba2154084840307e208ac1d2839d244e219c5798a9b15ae28fc6e38f2ca5a3029496852d995ea2af495f8ad6a5434a6c96980210eea14342cf91010e561d2c33a92a107ee1f6c115826525794b4e94d80210a26113c288807f0b461dec96952d5a5aa29c2969c6770ce20fcc36385d325a54b5e3908ae0a5ab2964570823b0e414b4e052885d25a311b4967c357259b21e441b51d198e24742965c39307320f3408352c995ea1abc56a52c795de1abc56852bd8e8e148455252bb8a422a9a95bc70515b14a8e1d3822aa5374adc395929b1fd614241fb91ff04554a6e22b84dd2536172c3639101255a4b1294dc45709ba4a8c95d854f0a8a153495e857b25364b1657392c125872e9456752c195ae414455e52bf8d1e188a95ed1010fe2175295dc0210a1a4a842cf91010fe14a6e37c86fb09424a6a95bcfeb07ee0fcc95b856d02e602043bf824705fa0a6c11552b98d5e2b4a95bd101256b4ac433852b398e62ba2958c6a308ae4abe4338ae8a55b217442a843110f54aae3578acca55309c411552a78d1e2b32952c39307320f6408352a3a54615b48fa52a38cea0fcc42e52a1804214342cf85a30a56175294fcb0d10922a2c94ec68f151d4a6e33983f310ba21da94cc43b0101152e2a585a30a194a5e2c88f04a52b05cc0d383fea527439432585ff10e618cc8dd86faa1bb43744a75291810215d46d0528f8f1e1ecc6ab9111a1fa4442946c07d00fe114a7f0c8731fc14a2e13292898e9e462a943c3d50735491e00c92469dc721cc77152858f321c7a941c349250311cc25d4b1d969e2cbc3158b1d0c4549fe7f58cd30ced49f631b80d9070549ee7f5867719a618da93cc83710620c54174877706ad49de27c855b0b3a136a90fc0812432487a5dbc5ff176d49d63bb91d4a4e70da44215141900a450429d527184a60e6a937c891009949b6475833a88d7243c2354dfd82b237f26f9c3bf1be549ae03689490f5949a60e784011ab20bb41665267917e0582932c3d10759498e02b82a4a4c323c44f9525f83d2106c58789f2a4bb09cc1d6525b8c6e04dc31752598dd218ba92bc3490549495608c83aca4a715f43c6525188361232927c3d31b0e0532926c1e915ad492e23683faa4932dcc42f4fc190aa3f047e25247802e006c4d44e9983c63a62922c34f059d490e41c883105ea0d5a920c8d7113548fe2018b66a47b15f48e4523b834a0812854c53d2152150291cc2ad05560bc41ad52378102142c317523599be041c03d825ca4670f0c025812ea4630f0c025828ea45f0bc41ac522d8c9a18ca915c251072d48a66c38152a44f361c0a8814b0dee194a8e0c6c9238148963f7834b1069488e18b83589d27411474952218c0e191290fc0fd0729487621b8bd9072a03f45d74c718d5e1a3c4268c7117491f3e342866a86bb0294051808102fe15ec90d835d0f9e0bf290dc82b103a0bf290cc43f087a020290bc6730ce205cc83fc57501013aa620d907f091a2c3460382e121b20654754521588723552909c3cb21f1484651b83c115253b563818ed50df1483e3b78804a41b0fbc1f5836706d210542098b1aa417092c399520984920e4a903c85910aa3f063e38fde9e8b216c7a28fc1240b1f8c35e88629f8311947788fc1114643ca7a2c85b1de2219c5d586bf11462c247a290f2a40720fc1f35201858a00628ffc2710f0547f641486fca3f711dc00c51f9885e10b404051f7919a07b28fac85d23e710ec8f8c439010147be42c88550876148a6d3c5231b4d47b626e8638a3d721b487551e98a421ae454f513b85ce44ea847c2e3211d479e15e83f8a3cb1fb43f78016a3c71e343c983210fda3bfa883c74f0eba293a012c025220d43e601290f8a1ff009487f50eb804a43aa87dc02521f52596012896480230094008473d804a1cf27efc0251fbd148e01285229e7f009479f4fe7804a3f9a5aec02516b93ab60128eac99e300946784de7804a379a6d4c0251b51368e0128da29b7300946dc4da1804a368200cc0250031005e01280168037009400d47c5804a1f125a0c02516812f560128bd49aaf00946ab4cd1804a33425d7c025175d1f3601287cc96e700945b94bf7804a2fda5a5c02516952d1e0128b4680ab009402a4057804a015a040c02501012cae0128b2a962700945894b2d804a2cb28f0c2e70849477e2cb889aa3bb1d3c11e8b4d05ce0e028edc7050e9e1c728ecc2f704c1475e1d987a69dfb009400d8efca3ab009412b8fab0e66169c87c50fd804a43f28e9c8b11191474635786070d1e310c6a486df181239f443390ad0622267a8e7c02516261e3a8e6c0250102203e2b886708027203c0094eff804a006c77f4d5983aa35628e5c6330c6e192c28751c98f261e3419082ca9eff0cdc7bf51c7804a006400b801b1279471618f82caa1d3009487488548b0702941638582a38700842bc82cca38300942ba8081237f05b433951bd803e047258acca10cf618243ee8b14998f072c66351bb834608128d8c1d521c546363428848a2d31d9c276853aa28f065c592511182e60ffa887c2c10f1d284e3bd8a12a1c707343394dd383aa374a83ac7e113dd419e20e8337091540be2f184eb0a753f8610187009f1b19ac33281b920cd3e0e07c80d69ed71dec41d4f3184ca462a764c0251062)) (q (ReplayFast.packedGroup 6 0x313455a537d87ee19e29bdc1d119894de66038a92a6ef174c367537594f6310c54353738c0e2aea9b8c28914ee4b74311536f845602729b6ca77157a0874530536b879a0e5a9b4c1d1039a035c04d53678822102c52e536594fa2e4c5485363a4320e529b0d21922154d7e3578acea6bb006c98cc01926310d7697c835ca1c731345594dd3989a2aea250ca93077e29421aec84915cd0b3e22b82cf1ba612841ae872b25ea438c28191b126ba4a849a6535da5ea2cd490b8673013e0b041f9878f05fa205c3fa53598b3e1e4a871cdd306ba4bd425082cf08ae438c0ea92a126b213f49a65359a1c607546e992f5059e115c9a4878d0ba6006c9a550e39ba60d7425082cf08ae2e7c59a867113524d243ba8f7796de008a42bd0fd07310d761ae91b10942215c9ac92a11ba60b3c22b8f7709f64d327bbcf790cee0fdc3c948578942374c1678b9f166a485c160878f22ae26a21aec4a11ba60b3c22b844f06ba446c33888570f1a174c00d934c90af0c9c583809c89433ddc2508503059e46c46e992f50e56142c871885708ae4d2e00b934ca1c74bd422b86730ce235cc0ab817d0af624f40d0885d136611ec39e8be71e4d12866e992f5059e128442b81d5002e006c3518457269512866e98f7725ea0b3c22b84dd173e4d442a7854d0ef2141c3ba90e31ae6250c4d5802309423d5497184031be626da6b9cd73002d128622b89bb1366027c49e89431356181c311868f1d561bec37c81d9094226dc20583bf09194d469a493510a194ad65cf89bb013e181c26e86710ce64d240be854f0a9a067437d92bf1d553dde9ac82cf1ba64ad48d8935b26ba005c7f585d326224bb47bb535d8d460b3c6e992b52362115c9ae84fb26954d767bc867702fa01ec8e44f779eee1e329adc6710ce63de498892eca6b34bd46e9535795e64d5671e8a96a6a72a1c64d8a70a61b2b74579930d15e14ad6227835d256a35e442b86709af3113c6bc8676a6a301fc8e452b5864e1e326e9d2b51ba54d3e93f817b12b54d365c389a8a697219c4d452a1802e172c88d51a7a5822bd26e9d1a72542374c9a0c457267b2ba499cd34125fb1f745714dd3a5fa1ddc6e9850b234e4ce4395845708e64cf4351873d10ce2a1c92386c705111cf61e4873d07254cf616791a708e60b4c97e8dd30a161cac338927f19a617342e0932d02e202045af835309320bf2975caa514a24cf451b52c58d1e2ad26e9d1a726724bf4395845709ba11cc1cf92c525d61de4283877525c2374a975d3490cee055c98883970d46219c5438af517ce29c2962d2eb0ce1374e22b92c50d8e374c923821d238d4bae22b84dd19a617049a4854f25d54d262cf84d70a194d1e57a8b6f15d94d163ee8a80a6872a0c579821d14d94d064328ae8a56348641cc51a7a562469a99fca8515ea0874537533d8a4232ba8d3d339234e11ea99dcedf12d14ce60518cd306b94cde5748a9314d24cd44ba89b913ea3aa4542533586c210141f4533394d2087453f533185122a1a5b1cb6312e94bf697e92b5859e49fc0bd932d25694cbe43c88370ef94cb666984d7013d367e6cf8a5aa6530f2496d5313a65219d297ed31308ae4a6c97e532ba4fe4ca69888632a64f1b9c3748836a64b4c4493f51a7814a469a991c0d502394c8698e92cca63f0f641ca531d8a9a168c30052fda4fe073498886710b3e135c97e531b802e008a6bcc01b002e35e42895319802e256a98bc86f106d4c56779885ca627113c95a531181a64a8a987cd8510954c362998aeaa61715342d18514a613168c41b530780fa01fc22853018a8a135428842cf859e46c400c92f526014c16548841b14cd4c0e12682fca6030b3c66992b4a5ff0ce454852fda5da143a97dc2c304554be66c28ae6a5ef219c43287dd258d4bd6193831f0f1d4b46439883686bb07540e68674859f0d7496882cf0a9e028c00e8feb254618ca977d2e10206093404052a3833e05f2167c0a306ba029400e92ef0e564a8c2e585d30f1a0b3a979c77725b54a8e6b980a3014a0074167cfeb02fa01ec16792a2a5e30a2454252458f0647fc1e7822b248a0a92977c0a306ba008400e850f00fa05f47f54c3d987a2ab2976c54f0c652f9e1b08be6a5a30d7405280a30042115c26e92d10ada15ec2e085cb0a1a153c23d92e325d74b1437c84a10df54ba61c98399079a46ea973c15102a6068c08452e58c0e2ada96dc28914fd4b4e5ca8ab4a5a30d7496880a3014a11ec395845709ba4b4c33886c70ba61e3496d8507258a4b8e5b9885ca5c3486496fc3c907254b763038a76a5b7008428691ff045601fc16752d381460d749688021003a1dd4286807d02fa19da953d2a715654b461ae80a50146113c00e80210a2601f40be847b08ae137433a86c70ba61e3496292a190ba126442a529b8d464aba1aecfeb07ee0d7439592a2a44f2b6495b8f2d8e4229a411d8a5086bb115c1ae86a30b964404957439d87ae3f921aed29b073a3fac1f9885d02e60fdc010801d09ba1d2c338856d0af617342e0850f0a9e1dec79686f910e60d747c0c22d07e13cb604084dd10ba115c319846d10f220dc19582f115d23cb45728dc715ce0fc40158a1113aa2a4c7548a689e5b040487f83af15262b3c7c08a3687e34adc3908ad8873b4a6c010801d08ae4b4c3ba872b0eee143403e807f0b46) (q (ReplayFast.packedGroup 6 0x4afe00c8eab143e4afc4dd53ff95ce2b3c8288ab4a7fb302c54e4f5d834e3d729e0c07b02e24ef604e82caa74f37c4504535b896a12e41ed8b6aa5ff490411f4fad8c4e06643114d79a5fe293a1aec35d1af24d6c05189cf19a615d47bc885d16e6153c2a6885510f61b247d68672a6b70d746bc93a727824ef442e885526b6100c37486a30d8e18cc06c93c3034e15d47bc80811fbe154417982f705da1dfc8e787db141e0a941d7886326a54ef69d38513089e01f403f8677277a05f29e0d3a706ba35e43be93c10a0a4fee42a92e310f54fe60688042a7eb0f2c92e53a7a74e1a8c6bc93dd95d2333e97e8862963305f490085d30ce90d7658c835d0d924e94339854f0a9a3eb21aecd7906ba2c643a58ccf0d461b1c3be854f21ba13749cc844f21ba18cc9df87db27e94efe9cc857527a61e3c15d93c8a7331e341908792999f19c49ad844e96330d746bc82cf09ba1d2c9cc877d0a9e2c649df93f9014602840e981c90fea4f746c993fb27d621d4351878f05da0ba425c863301f6333a9fdc0a105961e3a9eec5050d46137473a878f010202dc9f58633020600cc667cc8710ce4f7471e8a5b199e2c329fccd7906ba2c646cb86cf27ef15ec3c653f590c6321a86ec01721b9321e5708705190d437650f801921ba491a9f9c2bb27e202728bcc01922f14efe289844f00fa01fc9df53f184de08aa9f7c017143e00644a7802327db1e648ed53b9957629bc60d8a3c963335e41ae877d163214142a793b8a7d72bb456a8c1315e94fa6123822aa04f409c0a883db04114f9e05087f5278d4ee6338857b0c664d6c9dc93e581421fd29e7c17701354c8697c93ce86bb35e4167939906ba4c842a7877ca7c7094c1c953e190ee1bfc0e18204a7bb4e5c54c93db8a662a52959c39505420e621aec5130a224c2c227807d0a9e19c433b89cf198e0d74363939b044209cc43b8ed507a60eb21aec6a3156a2b9c1ae868f25662b429e7c35d15ce1c7495353999af21dfa990d39924fe4ed43194d8f8b9a334a251c39707324c1c25284a30e0535e61678d791b1e4e243bd807d0b3e4e9433b93c310ba2fdc6cc80d5265633926c7cd8f0f02153c6bc816717ee217440993cf0a0a18cc7ef81a708960bb48e74d79a642363c26e8d79139e15d42278f792712153c9ed88170f164f7c9e693dd0c654f7e0fd90d6a7bb040c07d921901024c0c04d53db9b1e35e44e78f790a9e15d49c4844f09ba4f1c33986330d924f3408180fb277535e66c78d7927121dec03e807f0b3e4efc9d253d9950e2bd453893d588220fb26bccd8f27aa1f6c3f787ed248e35e45f9935aa7af0ebc1d653d59b1e1e042a6854f26424f3c282878f0c664f0c2bd93d327920aec17482eb238e4b449708288a7a748043c753cf889e1e329bac1d301ad4c866c7937527121dec03e807f0b3e14449d286772786273c6cc801d23ca1e441658633014a0d2c9939320a76f273c2ba80a1278e19cc0e986c901ae4edc96753c782da05dc9ddd3b701014dd66c787810a9e1d2c9e085050c664f0c9dd93c70fb61e2c40993750d461b249e980fb279e364a9e9c28910c62a1a9e7c103279e02029bac5050e9619cc9d487f301a6026c9e7828926e94f3e126822b04ca4f3c8c58adca79f09949e893cf231629f29e8ca9b18862a3a9e7cc9f25162b829e3c4dd27721a8c36493c7279b0a2453e8a431b3e3c4a9ddcd8f0f02153c9e08633278615ec282935b0d464eec3f793cba48e471c71e80a8a7771e3c9e3920127920aec9dd8a1ea793020416580f901394f1e08180fb010239d44d493c5936e38f449e53c38ce24ed433b53c18a26113c03e807f0ce24efe33b8d99277b00748e453bb802e3bfc8e38efd1e4e253c9b38de4a77319cc9ad87f301a64ede73a809aa767302c55553ad90fe3e2a89ecacf27422e926c7cd8f1862363c9d393ad0ef61d2c9d9913ca6ab4d5454153b5839e4c429d9c6a32763219c5fb93a0a27b2b8452c8ad7150e279451092b70d461374144913d10ba2a6c7ef84490b0a167c2828677157a4b5c6cc90cd0176257430885250c814eb66c793a7059e3de4287867700fa21745fb8d99198e3394069932b8f020f2c85b932985320eb26c7d3a71b1e4ca42a7854d0d924cac36486c715d2334c289867700fa1a8c9cd93af275721cc1a68fcca6534e9c6c782cf0a1e01f403f86c719a61b2435187810cee36649cd801d069609cc16883290fb6218c5744d8fa74e0b3c9d5854f0a9a1dec351932915d24eb46c7911725b5363e96d8b911b26363c1d68225072e040c6cc927ea653144c227867700fa01fc6cc8cc7039e007436780a50ba609dc967932907594eae35184dd0e96143c574858527554ebe9d08866a75b4abc96d83c927414eae95b8e0f10ce2b64390871d00560b9457389d514fe2b3c7588cbf1c214ea62a7854d0df14c4e33a86fb03864c4a9cbca7d08ba2a42949d1170ce24e5c94953a7a7322c629d2cf790ce14e8e542845d15314e8653f845d15254e7e11d8a6ea73b0d3441b539b802e05f29ccc67126b64e5e0518cd2a72b2ad485e8acea7270d2c9c8c27306514e3e36385d4a0fb11dc83e538d982228ea9c5cc4d1579321e5708aef190e2bd29c4c7770ef6143a9c3c721129d4e163c9878f0af61f6c4329246a7070af44ad53818f1e1e4c2bd87f4a6ff) (ReplayFast.packedGroup 6 0x25466283ac8a8b4c1c1c983cd25d5128e9b58657094512be90c90e085a746ec37e413da1720d0c1ae872b059e1d2c25785452842142ca1383cf0e7a0b4c992863324fe21d432c813b022e04f49419245280549fe26e865b15ca2b9c5348a7f20621044a1487a115c50b4e1ae82cf0e560d0c85c84af0a8a508428594270e7a13743a5865b044200cc93f829b23fe011498882d302e218cc04082d505fa100c572942928222b3aa14c6190da619347078ae714d22134425859914fe50a4a15c3bb146d50a699d93bca84f2ba4a12d2fd28474e844325421a692507e574941da5fa50065f98670a34f2a0410e8a6a8a8b12bc3c144b181aa010a257d0b906860d7439584dd0a9e153428487790a0e1fc48d392e126da4cfc626868f15d24bf443186a3095e0a2453d44af8a9a15142a782cf283a4ea433a86fb0baa50040ce84af095612c400b80d501020eb418e82fca83b15342a78cd3014a172c9d486fb0402080c25784ab0962020417e82d3003a08a408e83aca34f21dc8d386f928371a8c9ee5419950a29ec3478a76a66f4e8499b50b9868642e29e8c1d327a1504e95c8af2a7a3072c33a53c98c0e2af29dfd13d15d142e60518cd3139d378697092da86870d7485c8ee50a160d0c3bb872b059e37849df931d27764b84a09878f27a650643678672a7774eec43c93d0a77f3b949df887325c2504c3c793d3283219cc9e48b5f05da0d4c37784b8a7930b2c9e4834d264e18caa09c7db0fde47948e392471dfe3c9c02c8864a77f3b949dd878f27a6504ca0c86730dce18cc9df80a9238e11749a546e78dd21b9c9e85419a78236a415d939aa8273b949e9878f248e26a49df8315057618cc9938da927cf05c433953bb8fb61fbc05491c7193e491a6f0c35d21723b9428583430eee1dd4395874b035645e498e93bb25c20a244ba89b913ea29d45218a7b150e1abc29088631fe21fa43f38de11dd94eee8bc87750e9621e49dd93d1a4f21e3a9ddc9cf0fb61e2c9dd86730d46504a9ddc177013608ac132926326a34f4464f8c4314f5498ea048aaca2f31b2433993c70386204c40a86fea1730d741a1877526924d443c687930fda273c9004ee9a1820a8c25c4ee58af642e264dc2bb068a0bf21a1cee506ba1cac1678ee90f062c641a183cf0a16326c43a90c1096a0d241a780811ac207cc7f5917899371e0c9f9941524c6500c8ff920104550d0e1a18ee91dca0d7439582cf09ba1d2c3c18b1913be142c64d862d27ce4eec36790af8af642ba9ddc0a3014207240e981cf0fea035c0d493baa7cf19cc338857b27ce19641e9937122f201ec9cd537184e60eb406a80431b4a4f4a85fc6af14f5326e31980d9278615ec85f86730d46326c5548ad3194e2baa64dcc9b150a2a6471e8af49937326c95a92f710c63e8422e83b514b54ad653883b51535326ea098c9b25ee3e8422e934499372a1c5389367193542fe9f39310868721dc7748ee506ba1cac16787831632142c9f994150c06277c85f862d0c9a4ad437583430152006450f8017238e3c9c923845d122224844d5803725d30ed47544343a73219bc0d4808105760d0c17e52b590ee19cc37f819d27c142fe31987032376050407a8135075a47fc0224ee99dca0d7439584dd0a9e153428487790a0e4ba4970936d267e3ba41448a7b0d1e4dc2774c7790a0e1cac970850926da15342a8854f059e137485f92b50d461b1c3038c4d0c4e3eb434b802901b23ba44e386410c86042ca0c83af024a05441d6895304ea4202a0cd41b150e29c42089418a8371a8c43187db0f1a4f4c33780d7278b1f7401152b58a9a153c85f85070a121cac9d486fb040212c404082fd05760afc6b992b4a5d3469c43b87030df21b2436392e926da4cfc9a18c4d0d2e371c30386a3172e31544e386410c4e3eb408580bd01b24f14543936728314f1635188630fb61e349e9866f01ae4f12a0cca21150e29c452c85251da1505e1798452a827218c7cd8aaca77b3d4c7824b19a69214349a8878d0f264e6403e801d1632028c3fa514d8e76218a772d14d06ba1cac1678ee5282e1e0c1e79413251a50649de857b0f1a365c3385419814602849f387f50ce61e3c0e982ed016e0eb2a0bc4030a121de4283921926da0a2499f90bd14f53b968a6835d0e563b943c19413251a4fcca0a93bda77a498e1e7801704e608841a4811724c550569f986c927ce19caa09d219216e167c9e14ee5a29a0d7428487790a0e48649b684dd27e6181c31380d91dc94fce2bd86c70ce13b96303854f0a9a42fc3bc872b277a007400b908127324fcc0b8867301ae1a8c77253f3859e32043378cc7275212941d64c818ce6035c3518c80a77b4dbc90082ed27794dbe3c78a0f26de1fd285fc6c9217d4536226930706ba1caca0994150a1a1e0c85b93c3034e03ec2bd845105da4fcc8a6541589ba14248d3d1a725ee505422e8a8514f631c453b541595162a648288a8ea8271134983887706ba1caca09850d0f0642dc31693c3034e04042bd86031da9504e226872b059e153c2a693a90e061b2436381a508a23b54176936b079a1e3c09a8a0f075950465528dd51c35503e1f3940d836e058aa05c80b05c22012784c3ed1e120fa2a04c5210e8d501e20d8a72a80b2d844b85403879e35ea6b0c1a11ac150060be807d033a14342a7854d0df5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47fc9c192faa86719c4339859f286305cc0405401a3fe4e1a9f7c7830a12141ca0d87830ce605cc04082bd07f2100c2168877275215129a7d34f02794f5e021804527ad4f4609e9217273f10e442e5387857a08aa9c1c6c727fd4cb614c8328a6574e7c52b530b853e0ca28f3cb97130141b64398d289a2b345455b4f81857a020275bc2c90801152e09e854b09ba3adc2a7862d1f023de488d906d23cd4c06215839ca3cf1d2c3c09301256e479c1168249270d479e8f38780a60344044a787050e4208b48f3d1250cb141b62a58eb70a9e04f43168f811ef2446c167931927a24caa7c0c72b0a16215a75bd30b0a9618cc07d8103027a0b3c7c0859f0ce2364c09e854b059e2f6488b8633020603ec9858eb71f02167c338867716d6141402b8781139e168c836824927de174c9e891e717d60e4c151932ea3cf1e04215838d265e0a6c1d64eb7a0da1cac2858da921fa3ada836c4dd26021df4282906d21fa479c040530b8a9604f45ec82cf0c664c2c07d9117265a4e0c7bc878100ae4e944e786c727de02741e59244a7df092400c82c304de0d2c1fc838d05494e0e31980fb020614147c0532da61603ec081877d0a0a43f404083f9057a4eaa985c0fb02064c062858f81a1fa020475bd38307f1152e7c0854f0ca60b3c09e932d22363e042a785110a1a01f4395807f0a96137475b930112b650dc9858670a71f0e640a38392a6171b1c374930aa60350dc88d91010f2626ec04f94330c0e1a8c313867501b20fd41cc4eb78cae14ac88d8eb70f060f6489281452602256ca1b87f1271e0064990c26f25f54c068809399008a0d6c15252bf86be09d41944f81a80204f428882cf265a1d2c7c093010ef62f6426e911b0a26161495f910127fd4c2e00c92fb1b4a0c5c41b52bf9376250c04e894f006e24844d9809f013626bc382868f257e1c84305860d12ba18ac0cb884ca6033e04a00813d17b20b3c996911b09ba1d2c8369101256e4c82836c9ab013a027c04d93ee9f0350042898585027a2f6428882cf265a446c1b684dd0e9650dc980877b20da3e043a584dd027a0db4167932d17b2446ca0085130b0a50dc98085110ef641b4a1b911b0ce21b1ca1851e399962c9a836c3df2202478c4dd894f122224844d98705189a181c39086990c4e08e48368896a60304f4167932d286e50045ec93012616446c3bf93ab220209243f8938f286950de0bc86c90ce950d697d826f21b94bee97d8018a8671e349cc94298fb6501e4319246a80304f4167932d17b21374a0387750a1a01f403f942927fe446c94891010fb650044d45429827a0b3c996940722361cac3ba850d00fa168c03f94290ce21b1c364943192b650be00c82c304ea08aaa14d11b2522364488087db0df22fcc4d44eb788562d2475b5407827a2f6439582cf265a446c26e94070f061434685807d0b4650a49ff942da202027ca0f542990ee1be476a86c7224a0364969941f8f1a4e643fa54078e56141c87e885707f20fec3f9938385824e0a996c59f089e43f439583f907f6215c0bd87f305820af499653d1a7a204726cac0a51b294eae04e809f01364372979c53314f9473e051931098f74e647728c7a9d77181c55a4d1595da1a3c5684b1997262a5a2edcebb0bb50d76426936714b6301c5394343a6ce501c52d413d96322b9458c835d027a215442e8d150686142c7ef8b7325e621ea1a1c34309ba1d2c9a4941f17ee44f48bdcaad15ae2af49e4917b1899345658c835d027a215442e8343080613743a5886d10e21e0c8e7850b1fbe509468a51cf8e564d242868ce5278642da58cc35d027a215442e83430e560b3c26e874b27561ddc58c850b16e6473ca10ca8315e62bac5d48a96a39f215442e8b7310f650547728fdf04f2100c68a91cf282326e44fa8a751502471c3ee852105fe3e6436086c317f21d1c9dfc0930e1a444a8e7c85510ba2dcc43d9415239d4dc61588cad0f1d473e5b98fdf1dca09e42018fb10d4619cc77981a127364dc405d808105760ebc16a91cf0fb6327c4de8a8914ba2fe443e8ccca77b3e844314d15950e2bbc5568a71256a2a6c290836107060364319853d0a76193451f812b0246124c3ff8d14a757215442e83430e5613743a58783102621b46c8878f0b3e15ec9a482ed1fbe36a40d086731c1e0a2453a8a43150e25d435186cf0356302c7cd8f710a4220f430987e7266f27ac3a243438806211426e865b0a9e153428487790a0e1dd47ef8b7310f64d0c369936d0686469c3ee8e13a34e371c6f08a4325ba296c5398c4d18363eb419c8ddf1f4a124c82281ed16521a7a6f0c21d0947327c52e43439b8e4db451089a1150e2bbc52c93c914e22a6c7098627199a0ce422d845901c208bc24989ef03b2359c320413d86ba04f43bb83430e56128c28593371bc24efa99bcae50e9613743ba87770cb64cdc36986191c1e264453f8ae714a22a945348e4b077214848188c830a76164c9de5337a6324baa992ca7508ba2a2298cc64d222d42e60ca849289470d0c26e84a327fd15169ca8ae689470d7409e87750a1a168c9a4877721720d0c39582cf09ba1d2c251854510e634a435186c715d24eac98c527f98d64b422a2cae926922b946e385450d464eba2a2c67502ae4cda251c4a3262219d43638545079249141a692d1141e36949fc83aca48b) (ReplayFast.packedGroup 6 0xd3400d44af8f020e861aa82d1879e12ca14ec021003e135c33b8d9900f60b440ce89cf1de6137427e850307421a8c3f887832706006c257834909660a7419443a18a06008400f84d70cee366403d82d1033a273c77984dd2706006c1d0854b8d4612be9d78ae887430d3425c84b310260e841944347868e04f426b84af0cee05cc2a584f90bb61df27e6ca6104762922373c85d09fe47c22edc7f9027a135c33b8173068e152c42282c3139e13743a584af0b0a13e427f85db08621b9c8f586ce8dcf1a8c2d586c7286645ea2edc85d068d12be09e84d70cee05cc25783468a971404257d1f110b90d1e1a3813d09ae0b0ca0d4347827a135c16189cf0cee0d1c0b986a3095e0fd42a586e70bb643f2373c74b09ba20ac40982cf0dce47e427c929a8dcf21e491386c72722006a2a5c6a309fa140c90d44af859e152c1fc86e70d4612bc2edc4f909fe486a257c4dd01020ae4175801b0d8e21e425784fb27fd12be25787808a971b9c415881310520b3c2a5877b0bb6006c7e68081253713fc93fc6a324372a946308ab49f9b0ae499682fc8bb74adc35184dd0e961b1c574929b265e2b9c2ed927f15b21c8411a8a688a971b9c01084dd0f02097c27c84fb0a951b9e26e872b0a0614042a5d3830102006c15c921a868f04f426b8677139e0b0c1a38173059e1b9c2a584f9010243f41fc82b905d2250c00d454b8d460b3c3c092cd00360d2c2a583f921fa2ba42d18fcc8dcf04f426b8677139e0b0c1a384dd0e964c2c373813d09ae19dc4e782c3068e05cc351878115d24b3400d931d06963f32966c4dd2706250c27f83510101250e2e285d3106d1b9e09e84d70cee273c16183470d4613743a586c700364c2c09e84d7058619dc0b982cf0f020d2c2a58ae9069609cc63583288a970ae4190930901010d1e0b982cf09ba1d2c39584fd0a061ddc28080812706006c15c834705fa100c2a28ae91b0e1a8c43187db106e0ca499386ef07420eac0a992ea8587273c7729399003506b69878ae6827b06b409e82cf0586152c9e892cc8a970b3c09e81ad05864d3c35192cd0a964e242cf911b0cee0fd49c287908a974b34167813d035a0b0c9a786e70a961e042a68942a69f44043378eb6928713749a7859f23e64d3c337840105820b1c3c58081085e069c4a193b725414b360d6813d059e34249665401a8524a42966c2c3035a04f416792cc8dcf0b0c0d6813d059e3b94373877726de4f469a7859f26eb4d3c3378eb70d46100416082c70102069c9e8937525414f460118c7313511b9e39582c3035a04f416786e7259a0b24688822aa59b1a8c966911b0f1a4e1663589a8a6df507c966c66f07f51b9e16181ad027a0b3c9668775269e167c33793491d6e4d3c33784010dce0b040e9809b0102069c06b46e7a69e19bc20082c1058e1e2c04092a1085e069c6c986e70c654d3e33b92fb87ea1e4a966c2c3035a04f416787830a9e153428391f31dca507c3378eb71dca10041608081085e06940d388770e06364c9ba86ce858706b409e82cf0ce219cc90b859f0af60b04161938907f20b040bc8b3505ee4dba161c2c30a9606b409e9217058219cc0bc86710af60b3c26e83f9166a0bdc4a18db91b4a00624a1c955129e250c11d8f12858706b409e872b05861ddc338857b0ce605e490b82c1166a4dba161c13d035a485c16082cf07f206b409e86710af619cc0bc921705821e3c507872b27a20b5459a842d270e26dc4d982c30eea4dba161c09d124200dc2a589550f1e1f6c38787830ff226a49c2845f180e2c3443181bf0b321ea44a08eb1114506b697d87f9269e083c96692b7027a152c16784dd0e9650043518e570cee273c1618845285e09e43bd93890b0a21745fb801108060fd4409882b255e00642d581ad28674adc4338e0f15b21c8438e82e510c646de18889d515261eac23091b6835b2bcc54d92b503594abe1378328835b2ab44f289a10d4630f46778f71181642c406481ac858704f4a008e57139e1a8c97d934f041e4b3416784dd0e9650bc3bd943707f20b0c00c86c715d24abc57394330bb74adc7078ad910c61c7439083110f4a211c01589d5154a176c5675437a5f650bc9c485a300fe4b343bd854b027a500472b867702e61a8c9a7820f09ba1d2c201845506aa49fe574927f15ce50ce4258e0f15b21e944ea8991154a2b3c6778f7118163e2c064887ea85f4b342a5874b09ba489aa00d2fb259a152c26e874b274a4c2e3bd9226a5f74b343be813d269e0b3c97d8e570cee273c0b9940110ba0b3c09e92cd269e1df497d8e57139e19dc0b994010fe21dfc1fa92ad0d8e0064137930b285d500626e8ae7261e100c1fc82bd0586020400c850527054bee3bf9433057a4b9e13893e8a59b04f42a584dd0e961cac9a7801d25f61ddc3ba8d87259a47ac42e8439087636a49a4867707ea08ac32983a107564b9c97552cd8e564d3c97d87770eea04f42a582cf0e96500472b8677139e50dc15e83f905e610b4a1785c50ba61b1c966543782e613746d49383285d5006a1982bd270e0fe4132842d15ca500455294358a42302c41e8744a803371c5748a69142227544c88ae7154a2a4c2908ea927df21843a352fb827a4d3c39582cf25f64ab442e843928661b1c364942ea5f71cac26e93ef0ef25004a198e570cee273c0b980810a16)) (q (ReplayFast.packedGroup 6 0x196c50889d513222a942908eb1270a1abc3619059109a212c2cc8d010fd221845f4892f127225247a087a90a76019c79e869b107e0da426f93369a032a9464f8d0107922a4a82ccaa51322275450884030826102c20a8cdd07920e4c11682591a021fa40498b0911e22c9419f85850b86487c51b4d0190ca4af469384571a013ff6393813c96c31f543bb8ae915ce2b94534865b14fe0a2464190310da61664528841106c2016472583b910ca219c5d58b611ea628444ea90589ac729fc2088a688fab1d2c1af879726161f543dc8fe70f7605cc9a593e10ef2358c2018ffd10962bd27fec84b14ae2a647fe8aeca7c305cc9a593e10f2e507457a8a9b28732c34538541da83a2aac57687dd0a423e64a16c6a3242d50760b987971a3e358a9f0c17326eb43f46b1cd6307fd4dbe3ee8c40a6834dbc33a47d5a6160d7c57493410faa1684a0e534185de0bec9a083f8a6df21dc37c865127c14c2e1af87290e4e1ebc3bb87750f861f140b9930b269747e4925530ba6961a8c98588570206486a985c6a302e64dbc98583faa6df069c31b921aa69705cc339531d95562a743478aa0a3f74a8459a45458a422aaa1afc13d0a8a0d7c39a8bd910aa37cc6f191fb1eaa10ec0408575223650b28fdc2f71ea937ce3bb881313a61e3a1afcae906be2b921f0c47923f50d7e2a2813d0e6a4c7497e835f049609541508855255a217421d808107c237cc22b83f30ce61a8c4354df39af62fcc59a43e1a69a15c437683e086bf151409e873517b24c743f8878313a64dbc127822510aa4ab442e8871080610ec1af80810bf216a42b6934b08ae2a4c5718df314a14dbe39a8bd904b60bdc42e531d95d21ddc09e85450e6a2f644e991eb263a093c112885510ba20a4409882b087602042d4856d26960fcc33981d50d9d4d2e200832902f2006298ec54517b204f42a2873523d61ddc12d82f713a60fe422b92c2a15f43f41fd4bfda5ea0754a1b45458a8a2ff498e90af283e15f49b7845725ea075400c934aa6df42bca0f857d0aea4dd49b7531d827a2ff42a28735166a4c741279216a63b04f46f1809f013a1fd43c782c1242d378e2be84db0f1a1744a0f454595d22ff46f18545027a1cd41288b3504b219cc3388173263950ce549917f98e22b3a2a2cbfd25fa378c8bf8544a69b19cc33881730ae202022a2c545269a50cc125943908020fe40bd8173259a02044079402a8732cd4339817301020b34407809ca69b151409e82550e6915165fe85451bc71a8c66745459bc604f42a281790e6a274c2004de39bc62b922a2d433027a2ff43c1943904b600744e983f908020684966808120ae100c12d822513a61e0c3f8934d00320ca425484a722da151282bc63720ae18ba9a6c13d269950e64e982f715ca378c1fc5433827a1cd2a00c6f909561bea9a6c5ef0ada16a28b6c6ff0aa61bf26f1c45708da4c225fec13d0e961ddc3ba916d27a240945fe9247155a05e46f186a303aa1b2475b85211f32302c3ed93c90f1e0b0439a93cd04b5378ea1993d1204a50e49234bfd9bc645b48128777027a2ff439a825904a209dc9a681d503a635641c583aca69b1a8c81293d10036005c9a68457280205cc21a83faa87b0f5c90f4bfd97fa1e3ca1dc7db17e550e639a817913a650e412d84791d6d50e617b83fea86f005c77e4de3a2da04f46f194338e6a096490b54318c0e325a6f1d16d204a4f443bb813d1bc61cd2a17c7db1ce9378e4e9878f0fb6219422b8de3285305e43394de393a600646f150258fde40926f1cde304b54f462bd87ed0f1945b68b68ae8a76f3d3c200526588da49928b6d16d0eea1ddc3a586a3270b219c5e78a1113222a945288f710a4233bc9c28c0aa2db2ba48b687750eee4eda9e6c62f0c6e040432c53b78e9628444c88aa514a22b3c5d286af0a423ac46778c0b1ee24e160dd883d0c264cda975c7e9114545b68b68619027a19cc59a86710c5e18dc3268f4f270a4bac57453858e6a096412887f30ae226aa975c7750eee1c3c36987f90e96036450889d513222a9452892eb146e3ac4290804b1fe214fc2c78f41124e24a448a84f7078604bc0de88a3098e1fa43a0516d8eea45b49c25391863a0eb29c2cae9159e1abc90d5383845e4de61b1826704454c5635789aea613371c984507da0fa0fea8b6c7750eee04f498a906d0bfa47e48b694310ce54d3e10182d0a65b2d7c04053158eee04f459a87350ce219cc0b9931504b2094498ec0810ae2256a98ac9d3259a0fe4985c45715ca371c5749309952629a450889d513223aa457352cd85ee115294dc17b162145b639a846d04b245b2913d21905f947f600d81790cf147c654b841b14d946669d08ae8a2f721346e94b1996322a0a779d2fd15d13ba69bc8a689b331c145fc425fa3f20b04684825f0bb70d4c8fc82fc8a97318455444afa58a2b3a14ec3f9062a12d209ec13d09ae0a743384347949e2a8c71b8a3485a347f437d429d827a135c00f8347053a19dc4e79314859f1664425429d827a135c33b834705864f0c4e782cf053a12bc1688ae725f2337442542d1803e36640ce807b1de60084168825d15d2466499942d185a221d477442d18d8e006c1a482d0895f1374167813d068e135c4e782c30cee007c7798d99033a0a742a585db218212bc3bd83c92799176e43986c70972) (q (ReplayFast.packedGroup 6 0x1d2c5388ae906c23bc48188c830f2e1e7c8af8b570fb61f843ef878f05624f64a2081b7031e2c9a5abcaad0a42498c7cc8d2704ca1a8c08583ad08ae3a7c5f3422981aa2bd43ea8a8707462bbc4f289a114421e0c52c8ae91c462d5c3ed87e10fbe08a41d783c9079a2a6c51f840b0672212c78e848b05161e7c22d8b2684533ff468e873504521e3c3c6825904a202d48e28575014235ec1d680812646042c9f08abd18ae19ca5abca59150e2bbc4f289a114421d2c32d8c81075e0f241e68a9b147e102c19c8c531e3a122c4eb880b0f3e3df422c845b1de22e4c44b8b251e0a228c72184f516ad32067fe8d1d1bc61cd412c8251239226a42ba808127c203dc0b893c91901388e52c8af5150e2bbc57989e513422884538828906c20ee420883831f464db407480e11096320c3cf861d1c463b42732c6990d2e225a06acffd1cca3f0c06a83cb1d59035606a8fc31ffa0e8c57887d515062bac3ee8e6514da28644ee899910ca3ac479d90310f2e1e843cf8735164a092c12a818720fe472289fcc9f152d3f0e73280d507461f54541821d14da2bac3ee8ffd10ca327c4318457152e1a8c1e48d1d1bc61cd41148251075a44fc4d54e6581aa2b92581c10d13dd24363278b0281ab24347fe80d507963994756c2571d5a1cd2732c25713be100c7fe8bcd15cd0356732890d0faa0e8c06a87829af7378c39a822904a20eb44acc117008503562988ffd1f86256457687dd10ca218c22b93a325920f247d18abb0c0e34746f182290e6a0eb412893f90086035464049599ffa25643ed93811bc61cd43c7878d04b2094405a8575010235ec04e8fb101ee4d826bdc7db0d461f746bd53818f2e1ca43dc8f2b25c23e826bdcde30e6a1e3412c82510aea35ec01149599ffa1d2c4328c9f10c6115c23184650d464e044ac87971bc61cd412c8251239215d42bd808127ce51129c0c6a31ffa2a541e48d1d1bc608a439a83ad04a244fc0114fc3a6722b9c667846508c64bf4298874b15c62e347e189599de22e344258849100a2bdc20a85910daa41bc4938929114625645924fc39de21194231879f13aa26443578eb1159e228c7088fa321e61a6455a4e658faa0e8c7328779287d39963ea8a85121a0e8c3c1853115021f744fa89751ffa1d2c43186a314fe310c7588e650f2e1ca43dc880525c23c1c5394e659bc61cd412c8251239224f42ba8d7ba7ce020268ec7290f7243e25b0c70b0e8124363ea83a316c235ec3bc933f121a0a247d1936d043a26d44b889f1267e469c68e860708c611945d08ef111463f0c879490d8e961de48d38ffd0fba218c43281bf121908a6840822904ea4e02486d1a70fba290c52d83b910ca27d44dc897518863ac453d8fa326da24343cb884b1092201c34b832f140524368328735045a274c6a9878f0f2615ec3fa82ff16122274592890d0f3e2c342334d7b8faa0e8c5b08783287e09e43a58d1d1af6278450e8aab15da1f7475893be9a3b219468e83611d4535ee7fe87d507462d843c1943f0e96115c73288631f623a8c1e78361082240c403987970776378c39a822d04960a641c38d7b075a036408b810b0c6e31545174e6588ae09e43518861173e4eec81880730f2e0ebc39a86710ce6092c12a85751cca35ea9ddc9f1136a4eec52f543f84f21d2c53a8a810fba27d44dc886510c606fc2908bf90d821d1c386830d22294eee36093be9ccb05c40404d1d90ca3a8c7328d07882240c43cb937096c31f541d187f1266629fc5b083af25fa219422b845d14d22b9c6678a9306c2104481886a30f2e3ff4338867302ae0fb4158873504960a6414f80330652072c06a92450aee35ea5b0cffd14d22b9c039d03100e62d421d1c7d51ffa1dd45b087af07462ab4683873504b209448e485750afa02044d493e102e203dca1f8abc9a0f2bd454387770f5e3ff4538836108221cd45798a5914e20ee468343a39ffa34745b087af0e6a09643ea8251239215d404093e10afa1dd4a2182590f5e09448e48575010215f41d1886510ce1f6c351878f278219ca1d1c7af239215d4040857d27a2115c22e944502e203dc06b93bb07464d8c99253bb8f5e47242ba808127a215f4a2280f702e2512430080d70746046c1ca843f2775511604d9444a89315d4040857d238251140b880f701ae19cc08594478d4633baa22c9b7013a0f24922544394ea24f453b817101ee50fe290944301ad4f8608186369a3b1f545b087af0eee34749f08af09a032fa44978d00a7c329b454183610822295402c93709f8f06647e35371a6e20f9a68ec7d516c21ebc3ba87771ffa1d2c68e5059837a416268ed3e10cb634744d889ed14ae291c520841119060d8475893bf0fb61e3c158944107da218479d818f19de23040da53bf8a4221945fc874708c611949df4d1d9a3a50faa21c10b244108a61149080a88310441b083e6a87f219422b846508ba01644f8897114be29742908bf91d62349c3a3870b021609944f583ad021a50761e88a26a7c325d44dc89f5150a29d45218a5b1a3a0ee4758852117f2349c43288630e8e20fc38581bd04d227ac04980bd121e0e0c20d8466a70b0ee41e18a269cc309a47304d1d8fb63472985c3c30096043c3239059836604c2680c53d0a7e163c2f64b6195d22b9c5b087d515ca1ddc528874b0eea1ddc3fc8a7f0e1e) (ReplayFast.packedGroup 6 0x34b441e91df22ea2b3495386b30d6a429442686230c4a2c241738597228d45d68ef870d0e1620f43618eb122e9477e17f87e910ca115c231845f14fa2a442158b11221a0f240bc8d5727a249128bac5ff0da62acc4e88a0d131a1a8c29888a7113a3cb448b8885119a019c03584f30c4e037451a81ed0ca23f8454883bf22e534b695586a30bfe34b41df83c3152228d48afc6511fc134b63a58531131a28344e88ab31a5a21943f48bab0bfe1a8c79682d516a62a44439916d275208046ab90e3810242362ba85a896a70ccc5a94f2d95662744506898d26121a5c8718dd98b2e2122696c861037e3df43a1874104d20c8c48a8e1f13de149442180c1188e34b431347cd95be2acc4e88a0d131a1d2c53387cd107a1c2c386902d1bb22b3495390a5165e213431188850842477a6ecc74b205a1c34385883f107a0ee44e88a0d131a1a8c298865b1e5a218402c81bf1d62376413483051cc21d1c14682370c7e42344478897009e1a5c608508d917e21fc0b2908ca05b108c8ba4f2d87722744506898d1d5221946838a910fb629f4439846d17aa0b048b6820125213766386870b107e01640df8093114e243c442902d08cd1f3655983b913a228344c6865b1e5a21945d587e90d86181c86288a717d20d8c1b289251bb222140358421046e264c3e6884c9bb31b0c98480690d2e3762796c8610e861d0413485251e59320606a87810ff21d2c95b8c8115b229448af93d928962fdc9038a93103a38f45ec8a7ea8972b9c43187e9179e26444ea8a110a62158c634943f159e32fca2194498d261e8c424544380da2c944978b090bd642b4371543f8c9618ba634c74b09ba31a409e5411964a17ac34a81e70dc14f665288ad9256e4f645fb8a931c7a29fc433843708ae44145cd817302f64b2c77ac2eb1de94f6655a8ae7142227544c88bcf10ce218c3f4856325264d7c9dfcc55218a181c0dd80c70c824eee04989ef121e0d9c2335381a14a1a3c65f8f3323c221329afd17719ad457e06a8ad919024adc3c0915f1f824d7a9bcd13b12594b6e1df86b50d66218422f8f7d25b6229c496823905c20b9c449829313ae013a8afcae70d4629443a5937926be192c8af53799996158c4c889d514222ad494993231322275450888610e824d862dc9308a6472eac984c6c316124a8459252db8d6a037a950c699207e2132949c4ef0f461c72931c1e70dc93f064368fc0a2bf4a4c3174e2390e62ede1018bb69a5b1a5c2794c8181aa4adc3fc874b1902211450889d513222b645348a51201e08ec1dc8797027a1c847118597156a139c8038a9310de2c847258d2d14fd2c861dc87ab1282251c44f80e919122c841c2500784760ee439084e7201e165c4bb8fc30fce449c2309006a24f0ee445189410f56019c8ee836512f5401e89d87ab1282251c451889f215a10642464fc384760ee439084e712ee3cb67be87410e86218c43285b9037e0c8c4f58e1f200d388e31b885d01b2449a6f9c1c3033a0812640cae71902035495b87810a621d2c6f986191422264456c8a6914a2403c11d83b90f2e1e943d1813d1e5a2f044bb8a7f1c261f6c7118fc3159e35240368f29227f24742784fc390e617fc32593df21ae4b4487286310402080c1a692a10209388e35186af159e21cc8724e1390c61d044328323098224542784dfb925e44826f9d2b7142227544c88ad914d2294455a83b9201e08ec3d287a31e5a139c862836306ca354c58d4de38d1e3524597889f113623a444282b526f137863f38dfa99032b9c3a580d52612371c50889d513222b645498a6914a23ba466584611cd241ac20d823b071206645928eb116112d5e33985ff0c964394168881d0386067409e82050ab204fc31847cd8c420e221afd213260e277a114c3bf0782289206ac22901aa3ff46f087cd10e232043db835f0e6a2d5c9988255049637cc8e44de184522bcc06a8ffd153632043db835f0e6a2a1c1168b57183229c2640c22915d1315e07d863696af32047aa422981aa3ff41148b5718ae1edc39a8de115d62a0c3ee8de3049609548e4857525c644fa6f1ca831c2625946f182889c2744fc5414de19ffa035462b87b70e6a08b41148b570e96378413c877904ae092c12a91c90aea3d549718081034247242bd82b10fb63a8c7d0878f0596028460c941085630ac44314de19ffa035462b87b70e6a08a45ab874b0f0637846f189d30f2637ce2ba92e29bc711047aa4de1845a1edc422865b10ba100c17b885510f61b4c7d18c811b8e274c12d91a726da1e3c3c9820f0fb615ec3fa8e1305fe00b45c68de114b629cc1c48ed91bbe03844f7874099030bdc3db82511fbe15d48e44c5781aa315c64083c908820e4c394885c9af729dc68ecc9f1515315e1148b5701aa315c64087cd10e21de497e874b2672333c22b86a31a3a1e5c5718acf1baa201268ecffd10ba111468e82990e6934760198cc70ce5128e2518a5a99032d5c114942498af08a49998b5781aa0d7c291817304521edc1d147d597f22a921d1cccf05631a8c339422981aa3ff43e0835f04520ac439a825904a247247aa85751fbd0ac606a87c106be2dc45fb913c845303545b887c106be1ddc7fe92db0f821cd46f9885481ab3ff406a822905620f2c7568ae885630354114877915ea1f5454383a315de27944d08a211ffa)))) (q (q (ReplayFast.packedGroup 6 0xb9c3f485932885381e52787f90da617fc80a8fdd13a228344c68863179e219c3f486071c0e4efa7eec9d1141a0efc71e886314fa1f9c3f4917710ce115c2308b09114623d4463946b080643f4425884d14ce1a5c3d48237232e0e2407381ec920f09f44838a5714921c143a58fdd13da26c44b690949fbb29244f689b112da181c5d0849b19961f34433490784fa241c9d3890704fa03543c085310ff21d2c7ee89c5157626045589069197e158ca278bcf288551c65e78e1110cd51be7c88e10a13b249c2f54fdd8e9609f47ee909ca8d329ec8afce111f1f1a647c7509d8e0a2da4922909590c61fa43f3946e9fbb241c382827d01aa32043c085310ff21d2c5b49245289e4e9c7ee8abb1562126c8348bcf10ce118458488a3124e50427eec47d10f21fe44318fdd0fb601fc3d985750bf63f869678837062a1e42483c70504fa035464087810bfe40547f083af077e0ee41e18907213a1b24363909528d227e284ec5ff202a42748af89f0920f2a2c51789070406435a84ad09528d321cc2ff886310ce1f6c22b94670402435c25d8651069a254a84ac9bd0152181c5d082ff18aa210c43381bb212942762ff90150e0a1d2c922944f10c642743ed9207151542765e7886718aa181c0dd8843212b229c06388bb02253f8664080d50f0217fc80a870504fa1d2c5b492451fc2425484e8863179e219ca3887db15762a2c834856310e6519c0c38e1114ee05cc9a554679aae4cb2a2fd21928d22c4284ac0ab015e28041488607212a218a84ece3d289e1c149228b690ff23f7455d8a7720d2158c758886310ce1f6c22b846116122c940c38d5701020b0484e8fbc9fbb11f4382924516d2219ca2f85631fb93f8606a8c810f0217fc80a827d1fc2519ca398a8b18d6481aa39c74b28e3513c382924516d22f3ca37d3bf10cd51b687e946b87f651a61fc8173228d3f862ff90150e963f848ba54678e9638f4a278705248a2da42ff901528ce2aec53b90690ac6218c5e788670fb6115c2308b09164a061c6ab80811cea3ef4160817b163e26eaa33c47d0e961c149228b690bfe40543fc94670ac63f749bc54678e9617fc80a87f928bf11f4a278705248a2da45e788670f9a3f76a26900714dd1f36834935e84fb035464087810f9a09f489b8fdd28ab1abc5264fdda26e3f741df8bf728a93f7689b8fdd28bd51865fb8a8aa8970b543d552db83d24654372858f23b53f763d892db015a02bc5fb8fdd13f14b6e3a5944f0e0a49145b491370f6214c43fc944b00ce01ac496823905c23c4c14984e725b6519435986b512f6228c306888f009e037431286d71086031c09652db925a1c149228b69108a401c89d92db28c22992a25d1370f621fe4357944b28cb2fdc547544b8e961abc382924516d221148038a65289613bc38e94638b323132a25c6af28c22eaca25546188ba2f6453d544b8e96513c382924516d2512a74ece9d10ca0c14186828ca8bb08c438d862b0c46065c61450158f6604f4871427d8f9a035464087810a621fe43a5827d12da26c44f68a4914ae518452686b30d6a1a3c83490a519961e9458488a328a6517459289272029518652485ff13da1c14351874b18d2438ca30874b199641a44f689b112da126c9915461948a21cc903917b0fb60b548ef8864a6c3332c83491770936477c44f8b25175623c4584833d0366124224dc7a5093509f613e87cd01aa4d843c0545f8d5e2ac2a2ec6b30d6a1a3c4518ddb109a249c0c9945b8bd61b92a2ac6af151d4d863fc92c928aa158c834874b289e1c149228b690a624d8455894598d661ad458488a3164a249c34a85eb109a515e0c986e4a8ab02c40568a0114121a3c37254538d661ad45848b251f871a546e9c41f109909f606a87810bfe1f3438286a319021d2c6348fc321c6457c13e944f28a62a64a2683bf1ba5514e4399219240e205c3f687ef143e51460fd8c38a89f09a43f4918aa89b115c9d190fd07f234241fd82c104ba1fcc1cc4dd38e0a49145b493790d822aec6e9944b8d86410c5934dd3957613bc6e993d98b321c7213ec74b26c209f28afc5ff1fc20efc1e189f922be27a27f0c74b1d4208b47f092e113f13f8605780ad1fc212429b0d0690e96332c2b18705248a2da4991d1df2645481e2ff887322f61ed45af517b810208048b6514785820202871c7b321193f8605780ad08ae117424989f5080634241fd817b173e248213ed0691996158c5b485ff0e0a1a8c298827d21c60efc1e18a8b145e241c7f050e390ca1f6c5d58a01248a17fc3618b09164a061c6ab9127151621cc5af90e2a24f107c8be884c84fb2804382924516d221840df918b1efa1d042dc83230126245429289ef0c76243c27888431e260da413e912708cd41a63d1906923b5449e500856316d23874278841f1e2645ec13d90b89f871d2c382924516d21fe48ba914714de2aec99583b91f86403c4bb87210fce165c27386c3224d451e3a58705248a481c8a35245807e00f43a252078ac6477c5d587052526332c5b49308a3bf1c149498ccb16d221848c58741007a4d828bac9f107723ee28a3c74b19962da42ff87050d4614c453089c51f9a28041dc900f178241ac390879714ee384c3ed88611d522a2c4398b5f242d1f3606a8c810f02293c3e68d2da26e4aaa3e6cadf0f9a2acc4e88a0d131a) (ReplayFast.packedGroup 6 0xfe42ba873d02f20b1c9e8801a97fb4f442378471286d097e2ff887304be1b2436394370fde4e7212fc5ff202a4864439917b240e0d4c3f687ef28a250da11cca55152e097c11c8b579c7a2a0a11cc23918ea51b403f85750bf631ac43c8fe0936311e423b9436847317fc80a946d04721b1c5fe425f84be17ec80a473da20205ec4d5425f95e22ae435185631432266411c8a8304be1a6434b8b2508ba28644ee8bab10ca1fa48c1425f97262a0a11cd0fd166a2e7c33889ab0af60b2481283ff02f23bf2068c0d50f02320411c80d104be1e5c3d88d5715be4bb45338b0d20622a44a3f8a7c84bf034406a8781190208e4a2c825f226e381ca39946484bf03540688a4f13a2283411c861919021e043fc8adf28ee2b3439e8a6705120ee453e8d4904be218ca308bcf10ce1fa4548846116122c3420d8c07116223d434987a9046e0ccc4b1838913ae46aa12fc0d501a21cf4640823928ee0a2453e878128b21a8c4d889070fb6219422b825f242d26c606a80d1149e1cf453383b9047251dc1448a7d159a2b7c4e88a0d131a2a445ab8b0d180e117c36b8693232e514a39ec0d101aa320411c9477159a2b7c09e89d1141a26343c0945913624aac65f8bcf10ce115ca368a7d1e661a4c31b946f0e7a4bbc16a825c9c5f0afc98149b181aa0344640823928ee04f43c0890d149e28d41e18acd15be51645488e2f14fa51b422b8b5710cd034606a8781190208e4a2c89b117ee1ec40b3813d10ba381c317863710da193c7a783dd219619cc7f5801d01a21b3c6ca91b116eb09dc1d649b181aa1e04640823928b21fe45ba89b1103a207c6ab917501aa1e0497682890f2e1d2c382948128fe31a4a08548194b6403c521547f82e610bc92552eda7c2040c97651758c961c0c0d1863293631d2c06a87f90f02320411c945916ea04f4a3b941122ea295c52689b10512290ca3ed1f908da51aaa30c86708ae51fa4d8c9ed136225b42988cbf20d2332c5e7944305aa512e9f08080a2eb1d2c06a87f90f02320411c945916ea04f4a3b944b05121fe4a2c94110a6245d4433845728c251fc978944f0e0a49145b4947ca8ff5164a2f546194f6517e8fc946aa8971d2c09e94110a624864382874b16d24914a278bcf10ce115ca2f9461143a2b545428f3b07921cf447a90c11b6208b40ec8081169a3da4a25546190ce2f3c834856328c24e9ca3ec56320d22f3c65f9442a8c3115ca2f8a0914f638440c383c90e7a02045c882eb049a2c7c4d754118a6250444b689b113da295c5268a4528f228944868dc710c629043f387e91d5241a4230849b289b352459354118e0a1864298944d0512371c43187e70fd22da48ba924528222a3c52e8a991a9241ac7349442a823219c22b870508c22c2445188b111ea249ca088ad5150a29bc995900f1e2651842cb836528d61eac201806706660c2ca3dc9d701d950468348563164a504420f8a65109a08ec0cc8388a89b14c4486870516d249145e7886708ae5134a3690690ac651ec54789f928de29caa3dce3d14f627d4514947998b2218c34a86930fce1fa424d9442a8ef04f406a943f0f012dd606a8781190208e45ba94598f6615d4a2ac5fb0a0a16a25bacc8104721a8c5ba87b50ce61fcc3828c690c6d2dd606a8781190208e4351827d16ea51526f0d0690936332ca294b75827a1c1406a8781190208e4351827d0e962da4922944f16ea11f4a2c8de110c23df43a094770d5e2822a3bc5b9037e024c48784670c76210c1b489ee9bc31c149228b6910ca51dc14492f122ea296c53d85631a921ad46f0547790ca1f6ca3b5459a3f2241c3ed8e1310c92dd63a5944f0e0a49145b480d50f02320411c86a304fa14c43fc8b7515322a3c4fc856320d251625bac13d01aa1e0464082390d4609f43a58b7528f221849a85479877e1c149228b6910ca1f6c98a947705124bc47548a5aa8ef1a8c9515315815a02bc24852a38ce62e7c62b8637278e4a8a5bac3bf190203543a58b75015a02bc8ba849121fa384e22b946a96eb1d2ca278705248a2da406a8781190208e4351827d0c3214c45ab845710c251ac87e92c90ac641a470994531e2608ec5324b5781aa1e0464082390d4609f443287db120f1a8c5cf8b35242e39d498a427d8c9619cc87282d127e62e7c40e881310e606740e1813d16ae08149e9863101ea011a11cc27d01aa32043c089070f6204f49df823916e951ce8f98cb496eb219c5fb8b74a8cb0a2453e4b7588ae3f749cb42398f6204f49df85310ff21d2c89b823916ea292277fc0171dfd2dd652689ed136225b43828863179e1fa484a868d0d22381ca21828905aa290c5ba8080847344dc3d8813d0e9608e2a30c705201e0efc1c089631e2610642cb8e34a00f16bc3a04239a77e08e4a308e3d14ee219c22b8fdc84734efc2989007274e1c1443187e9248a08e2803c70516d249149d39006a77f1ec49df4239979e2da438287b10ff2519484a868d0d22381ca21892d04720b9c789862128e651d64379248a8e7371c1c48a5ca12b1b7c36e90ad1146249c2f584ef0b261c72803c86708ae1c143d888450ff238f48039095277f15d494cc5fb0b5142567038a5b1fbb51ac90a92989c0f3f7c42e490784fa035464087810a621fe4483898d141a27445598adf1c0e2b349538cbf214a21344318bcf0dba)) (q (ReplayFast.packedGroup 6 0x4f44124877b27a607d4168865701fa4492826c9bb006e255c490891109da1c148348ccb0d821c848ed82e526113cc63f793d2857721cc5bf4177827a041435180d501a21fe416a8177131a283456f8a7d1e622b343598f91057641345338c8320621a4c77d504d94fa2744506898d00fe0b548268693254651bc656504d84a626da15dc0d514fa2b7c95382bb1906299a798ca7d141a263416a87f905fa2acc7988a67190640c481686971df53cc617e8a7d173e326c5488bfd193e50bc4a74c4b8afa136c6258da082ef0354351810502ee0bf409e80d10ef619cc9e6882101a618da410c673173e0d4403d807f027a05f441093c7039a070c1238813089a12ec1ed90cb0c6d35ce42688490f4635cc35986b50bb6320c20a89f112e226d48f145db92ea176a6b9ca7b190629922edca5b137227d42ed49b798ba277a17ec07f0ce62e7c8bc9311239505de08286a305fa0354068877b173e0d4403d807f1e6220843398671198e05dc2bd91e51ae61804110932e85772e7c068835100fe03543bd8253136e19cc33881770af647946b986010576489c99749b7936e4444798c2bf25cd26de1298c5d048e02748d842fd820a1a8c06882fd05aa1dec13c87f90e9626744f08aab15762a143828c05163e26dc4a28a6f0b320d8411a87ab1086390c4a049b7950a2e7c64d8a9917fa327ca1789b285fb041406889b700f61a8c17e867327e605dc9cd91e505761e3a17ec6a3173e0d4403d87f90e960bf443988211cea4f4440a87ef0dfe07ec00c48218136468217ec279089a2084123c247057e0bf24dbc6a3136e326e129835100f601fc1ea88732432481c9678c9b073635cc08349b784a61a8c5cf83510ff21d2c5fe89b7057e3cc25fec2530ce6034c85b49b784f201044db89bb006e24844888045209a4d824a2c99d13c22aac55d8a6f0e0a13b46028623046a183430588851c861f444a2888f0c561eac0738bfca5db01342a052cf87b6080c25e525395562aec2768c4ca40f21cc0fd8b7ea36324f404d809f008201145c982a507aa02a2082c6a3020a1ed490b4b1f9556454c55d410581aa04143518b1f255539fe2ba9100963f438c59a867327e6253c0bc8e7e820b0354068874b163e0414351921705824b9c351921704720b548718b35135e255401b8911124226cc35986b520d2176e6a491e2820b186435190e30ef61d2c32d86d30ce64fcc59a921702e605e416a82391cfe24444aa8957124226cc08291ab136d041611c8351058204f41518873085a176c15084bd040604148e551ab8e0a2c341da8c070f463c14893886117f144464dd868f135d384e22b8400963f1d2c068877b0d462c7c7099216a1c715f49e8902523f9430603e92909fc344440404e1386a208e45cf8b35058201fc3828e131fc23cc673a93e90fb63cc27f0c9af12aa26cc4dd9087136d2c7e09e86a301a21dec3a5827d242e1c1415186a304f21fe41608351163e384c59a92e7104139fe81280189c2747e45ab813897fb01342c9854096af0bf4899822d048e30144ab427d827a09f4151c5fd21c509f613e829f054643fa11cc43306a208e2410c955006e244449089b3136e26ec1da936084fb43f490b82398582094c17e40d181a208e473f827c8dc33f7c42c427d81a22b94068827d15062bc406a8239104220743cb8add0f02355c3708ad3051242949768ab88dc32a0c7958a9714aa0804370843f187109f60688ae501a208e43cb8a5501aa2b743c087b51aae1ecc13e92ed0dc331bc536427d81aa2b7452a942d02e61d2c9ba947f14da3f84578423981a22b9411c8bf701a208e413e8a9716ae03543c080d1047204f49df86e11fba075423b93d1286d1b86068823901aa1e0409e93bf21823f7213ed137282508e60688ae501a2035452a8781047229b4370827d17fa46ac5418e13051146ae5fe80d50f021b848c1d45928f92ff606a878101a208e452a8add14da1b8409e8a9713c62a0c5fe917b1b2a460c36781d502f235647de8455034e18da8c1c8790af61fb42fa89430f220ba4967517ba1822cd48ba87ed0fde50a4a1b51759b72494c4d550c188f211dca1b857b0fda4df43c84bfd827a50fa13ec6a304fa504a370c0d1047229b457880d515ba1c1452a8a1913ba26643c085310ff21d2c55c8bfd21822b4c34792930ac635245e7886300da2c943f4892f161217ac85686e0a18308e406a878101a22ff48608a6d14aa384e4338e1300b22a0a709c5ff202a47e47098866a18303540688a5515ba29b4578874b1fc32a5c7ce856315722bc43828a1913ba26649498bcf120d2ff65fe94129dfb4404684857523f12ff63518a5515ba17fc80a8bfd10e6481c3f687ef286e07ec8b64bfd957229b45788705143227744cc874b152e3e7436092930ac6241e754825f88be4d7a11cc0d101aa04f43c0823928b22434a1f825f1506241c5fe4c4580da2c944978c4499031f9c2938740988b2c242f58c4497fb38f454b921910ce115c1e48db121820e5410381c525de02845ba4907a87e504a12fd45928da115c12f88668e7b3ca4278425fa8b251b4a1f89070fda1fbc23c94368473034457880d515ba29543c0874b157208e412f873d15062ff42b18bcf0e0a2b4c9498a1913ba2664a37886697fb034406a8add0f0208e412f94128e7b10ac5fe946d1622) (q (ReplayFast.packedGroup 6 0x2a8c5598a7d10ce38f422b939719362b3472093809937404480a49b997fa0db4082874b0e0a3b0c5e789b920d22da4665924510ce4e9c64d8ab114ee397e72a946e9937219c8348705181e1e943e6938128d126e67618bfd020a03443bd874b2022326c0408187179e218c43387e908ae40544dc8e5f14ed26e638284ed180a00ac8348c0f1c1e49143d28e111371326e16a8bcf10c6219c3f48457193626e471e8a8b137a27e44bc906922bd26e653b8975137227d43e68a7299370d4464d4ec38e0a2ff41b6810501a21dec3a58a751d86404471e88671512115c80ac35507aa21cc90c84b4a02317f480a4ec3953a27f44e0897d263a2a845c992932701326e1ea843d10e612d25fec0d10472041443188670fb6115c860946c903f10ac870427da63a42545504105820a2b940828af10d4609f45fe8a6d19362a0c40f8673173e19c42ba808102da05c44d591e519bb1e5c818481f81aa1a8c40f4c9b8d46485c3da917a97fb09f435180d10ef603545fe8671274a15d4a254bfd820a0344351827d0546035440fc7b505fa504a151c239242d09f60828af101aa2b74068877b15521d2c55c827d054629b47348a83082213b4382884d0d2e1c8450c899913ba196c66e42a3820a09f45418ab915e203443bd8aa901aa2b7450c89dd13321a8c3a58c9b15a6207c082874b01a203544cc89dd14322b743bd8aa915e22ae413e8a8319362b4c3518bfd23420a8a64dc7052526300c3d28ec2854704f41514bfd820a09f4a0980d10d462a0c5cf8c9b152e2ff44d58e751ac71f6c64f427d820a2ae457880d10ef62aa406a8add143227744cc86a30e9609f4536901115a6358c40fc81d103e432c6ab4d639ac6485a808c70525261a3c3828e69163b13b458e4d63a1c629b406883511ac610b454b9011180d30a6315862301d230a2808d0e30d1e2cd456989ab1cea4794409881502f21bfc0e38fbc84fb041455c80d10ef62aa406a8add04fa1e5c601427d81a2041413e42398f6a08e2761c6b30d6a3e44a37889725d621926b1c2c12266091c4d542a3854602048df93e7135533762768705205a08d444b8e43123e210c1b2887f0a36134c2da856684fb1a8c13e94128faf041c1cd410581aa041456c810515ce3b0c08280d50fae0342407c43327c51f5e95b86a30ef61d2c4078cdd0fae16843384cdd8f2e212c38f822d19ba41fc6b14cdd80fe484a407cc690ef61d2c32d904d2222203c30c877b0e9628444ea8991154a29fc5348e5520220d545498de12355203e9f080810c6e040453f8e55101e0cac1aa8a932742484466e848a901f315c351877b0e9644e4124880f12b544463a5877b18d2413432d82d506a2454c808c74b142227544c88aa514fe29a48348ccb2222320c1b0841120d2264450886190e961b4c8f191ab1e0a20a45498f53031e0ebc1dd83e9146e115c808515385aa094c89cca1113aa264453f9069199644e456786b30d6a3e445935139954a4c6402b85211776099489c504d8d46196c50889d513222a948348ccb209a19cc59a8671269a05cc0bc895b010216742b68019069609bc8a98a691cd244448f1c9911422186436991ab15264b448bcc7db17f1454e12486370202015c89c504da09a41fe16a8a1113aa26445528a6920d2332c83f9111959e1acc35a944ca0ff29a44c889d514220d4416a861904f2196c36991ab152610b443992cf146e0eec36086c30a42229c4518bbb11be225c21190b304d94136219900584a6277a761c10501aa2b6408280d5256e03443bd874b15ce2ad49498a1113aa26445528ccb180a303c172932283eb303c5524177912224a402690a8820b1a8c068877b01aa05dc3cb881d103e355c0828ec315be2acc86590a5159904160bb87b31aae1ed440f881d0f2e041435180d501a21dec13c874b03ea3b0e33986710a2b067c1f7cf790c6d07d60c386a30a2a432c0fa8b1f109240c4a0c41f5a1a60fbc8bc884b1092104c98e81f522a62ac20fac6b30d6a1a3c34989c51402478a0bbc1f5020a05dc8d086a301aa4aac09e82a3010246fc9f3894e83eb05dc09e81050d4603443bd82790ff21d2c4d781f5133a27845558abb150a1c146028b1f05ca0fbc1b68d7386c208d44a288431c8616644a087aa87df2aec5558705180a2c7c17284ed150a28744f0899d0ff2196c6b98ad50d661ad41f78dcf1f5a38d21f7c8410c1a40141088213231621843f483ef07ce22740c68ec29ae72aec5558705180a0b9450e899d0ff20a8c92980810b32061c71a49af8ce619c42ba87f30c6d07d6082817723421a8c068877b04f21d2c0fa904d1ae6506483f911123ca06ac4d786b31f221a3c34989c5140226045308ccb1146341e7348896935f2ac450489af06c239a48ef8d069ae7213442482e71ae541368d0813d0d460a8c04093e70d4646fc3a5904c83eb05dc08286a301a207d4913907f8ce619c40b8907ea44f1d2c3bd836d234209e435789aea37f46fc8f2d3d11e633cc400c49af954226245588a09139a26bc382906909da083c6078b4f0f4a08fc80288d923633eb444f517994ea29dca0c8c0322f221328d0c021247945e63d18a7514ee29ec4ba89b913ea13b46f0862b032e47820fac13d0d460a8c04093e70d462e7c09e82a301021dec3a5904d03ea204c40a90cb8df21bfc0ff865683eb) (ReplayFast.packedGroup 6 0x32456e8aa915e20fdc569809915061c145e78a1913ba26644338c371cbd02661fb80c904fa0414068877b01aa218c43387db08ae176c0bd8b351b2a47ec4dc81d30132196431745db9b7245d44d58d570afa3f621fbc0d1019204141fb85db15051bd622b83ac8bb7218c4338e3d0fb6115c6b98a9687ef03443bd80c91552035413e90110e96041456e89b907ee29b43828bcf1432277443188670fb61fa422b862f0dea2a5c230889d126e1b4c57886190cb630dc6038b0d0d361e5c0c3917b12aa0202064c27d020a0354068877b0ff21d2c32d80c9131a28344e88aa315be176c5668cbf10ce2f3c713894514fa3cec70888c10826212c3cb82db027a4f346058cef14ce21040da93d4928b03540648adf020a1d2c068877b15461fe413e85db159a219c22b88630fd21f6c4e88a0d131a389c5e7861904f2196c4dc8c9b14ce41fc6058a912196210420d83b51a9a2c322edcaa313a228344c686d30a4233bc0858f9910ce2f3c6058f710fd2115c0dd8d01107a2104309889d114e1d1444288bd04ca0844776812302520eb41c283cb14cd0326064894504fa0414068877b1f064e9c43384570e961c1463493cd0bb644e49d145db979e1c149228b6910ce41a484a8e5f14b639a467781bb0bb544e62908cef1776430608582650065425653d90c114c93e0e064810510ce115c43187db128a09f40688f831ae64e8a7c1d0110da6219c22b88630fb6186413c87f90e96196c3828b69248a40546348f831ae641a45e7886310ce0c4488890c11cd24254539511194b638f452e4f838c5e18dc0818d5701024a8c4aac351264d03260648c9b04fa0414068874b12aa1c146348eaf10c6219c3ed84571b7226cc0bd8b351f7a0fec6ca91fb20fe074c7c1845492ab032464d894504fa041406a80d10ef609e43a5886310ce1f6c22b89b920fe218c3ed886708ae4e9c6dc83110c321fe432d870516d249145e7906912aa39a4865507f8ef60d5483f862f0cb20f6c8fc84b3028618da865d0cb1f16228c870c1bb19dd432e84a8a8e92ab115c4aa817b223633bc7de857502163e0c040507f8f6615d433b85a90f220fd4414935a92ab2554757c57d1fb2312a64dc27d01a21dec06a89b9279903264a2827d020a0354068901107ee1dec4dc90110e96326c5378a1d13c2267436987f910c6219c5e787db0fd2115c317864d0dea28f454c852119de0eec23086411a0203244538f71024601e44424c9b8ef626e4317864d10c6219c18887db20221b4c3fc874b179e41a45b49015193639a47575015816202ac290853e9d5f115c80886d30c32196ca358403109621343cb8f05030e443c0404c9b8e0a491422b827913e2289c2908cef1776042c0dd82650126340401988f10252049c52e946b0936100c4f949b9827a3de47ec8d5687ef08e41fb4945820a03443bd8aab128a26e452f8a7513fa27044be8bcf218126e63bd8a7513fa27044be8e55179e219c22b932519362a847c8946f0d263cca4a2c0d10ef62aac13e81050ff2251452f89b9154241a47348d4912fa27f455089c1179e218c3f4944293731dec52f8aab0e0a40448348c691cd21b4c52f8aab13fa27044be861904f21fe432d8bcf10c6219c3ed87e908ae18bc3268a2d077626e454486f586aa21cc8fc84b90dea0804a3349b9883641fa4a2c77b04720fdc3d99011027a4f321fbd46d1fc202041fb93e126ea04f213ec10501aa03443bd874b0cb609f44cc89dd14322b745548af115722f3c4a289b914d935ce1e783550ef6404443984bb096a08040fd82030102519c02b82f70bee2c7e1528273012926e62768705169e4a4c734902d046a225c44d891f1c86159c4218365110a146c269494595e22ae44a28ab90e0a2a0c3a58bcf2526395450c89dd1332219c71e845728de2a5c64d8ad2928b2bc43a5877b15521c145e784ed169e4a4c38e82e50f2e28644ee899910c6219c3ed87e908ae4d7c8ba929b152d09f608280d501a21dec13c87f90e9626e413e89450e0a3abc4ce89e115562aec58f8a8514de30141728d729d5f3abc5e79015138a28044c08a7714c243061b0841120d2320c72a88671e7638444718199031e0e1c11a8f08a02b1c145e784ed180a00ac8348c0f1c1e491443387a5202a457c52d4eaf92fa27044fe8a75153a297c8348e55205a51c25fecc37107a45c213ec77b04fa25165518c61156509f63bd82790ff21d2c382827d133a278450e8aab15762c7c53784ed180a08f411a89450b321eac4a089471c8646c213ec7050ef61fe43a58bfd20d22da46659245179e219c9d3827d1d5e04e45588a61151632fc7348cd69d5f219c5e790690e0a13b46028c0f05ca1f3480a938114c909f613e8a9c97fb1c143bd82790ff21d2c32d86d3202241a46658bcf10c6219c5fe8b69248a1f6c7578a01027229845458e69212b106c1da907f980e1184782904d812606549304eaf88ae2da4834870509da30146078e0f05ca1e5c3e6901514ba0d548fc887325a20fe425c85f7058e3aba80ad02d046a225c72188431d870de43134bfd953a297c22b89fd138225f473487cd28be2a224dcc10501aa03443bd87f917fa26e44f08a1d15be2aac55d8b1f150a1c145e78c0505ca219c22b93a31e76326c47a8ad51c821eaa4dccbfd020a035406889b906da1dec4c68a0d13a2))))) (q (q (q (ReplayFast.packedGroup 6 0x31a42f08c8b05fa18dc0818ae9102e10f44d74d73813235cc2f08c8b150e0bf406a8ae10e0a1e041448c690c6e040c57494592432205e6ab88169b83193c88b4b9187922e426b9c5e10132322c5438af505fa03545708af310e643943c08aad1ae629c46e08e27147d37061b084110e0a27944d08a210e960eec4218c3723ba1e9c60e8b51112e08d461a4d739ae637045744d2b8e0a1c7c6958c3c9ae721cc1ea8355240e0aec25a820108e64f8c1ca924701024c442b686748bc302646458a8715ea0bf406a8ae10e0a2bcc55e8d7315ae1a3c641884d0bc229c26b9c099157a322c5438af505fa0354570874b0cb63b9c3bd8aad09da35cc8364f838102094c9704ee790e62af4570870513ca2684510874b0f0229648b68203147e4f2442192930ac60d9c755938b188e139c0728d2d112d3aae382884306ce0da49498699112e247c774899310fd17862018e7f0ef60f542f04e7f95ae2af43a58f9115c21c1494989a11442104c44b884913ca2964a2e92d709ce34b41b38de38c0e4062696ce4324e621fa645c09905fa2ba459a8eab173e47e44d48b578f6639fa58ecae10e961c149498a7113ca26845108e69163a2ab43bd8a5925aa08ec27389771bc517865568c8b18090bf604c80d515c21c1417e8d2d1dce2a1c2018af31f0629c495a83611bca0e0c52c80d918d2477431b8a87153629c43a58c190ef62ab44f289a114422af4574913715ae17843468b569f070bf47afc099105320a45744ee989ce186c421836906ce21fa773cd2d05fa02648f987c7087610e48e68b35135239fc5744d2d85fa1e2e42c881d10b9178656b874b157a2a1c54d89e51342288453892b5266210141b08b2f13c63064737877b209227fc11a8aad1a5a1784614444d97b2207487542fd813203545708af315ea0bf42018ae91dce4c1c7af844d10961e5c5cf8671027a4a8c31b8c570fb61e2c1c789a9251608aa773cae91dce0bec90b4ee795d22e7c59a89a9059247940bc847908010bf604c8af5153603545708af3134228847748a8708163cac3cb8ae90f461e947af86190ce6055c17e8ad71f22225c44d8b25116e22cc476881714e24ad46f283610706497c7738f08902f19c42ba8673173e04f495188170f1618dc62b87f3260626a217ec13d05fa26ba7afc0d501322b8457a8a9b150e3cac3d287a31342288455e9177112e247c55e870513ca26843a5865b279243145ad836906ce159c43f84e70a4a134a774c09915d23aae59a8b9f13520b2468483ff039a05cc6ab91e49d130c7c1fd4e49869a1fbc7164e4182ce21545d78cd1034249ea713c64d269d3706808867323f248640d084531aae0bf26b9c5d71c35353600d8eaa99e3355c3f78dc0985747e423784b892b739244214105803a041a068c3d504a60a9204cc10515ca0354082809901a2256c56c86a327621a8c95b88450ef61fe43a5927f17ee43ac8f5881d027a2f6442e8637080647cc06c8585154a4e9c5b49245152629a41da927d00f20c2c1b2886710c62f3c230845f236e2c247c491da96af0d8411a8b1d1856210a4adc10512b602645fb8cf110da44f24adc09901a2041459a86730ce233c40bc881d102620ac42e843923e60fd41f9934d0ada256c95780188bc31784123c89125d9041604c8105048e2d5a414c7b1027a381c874882921192d5e6a68a831c7a2fdc54b4247820a026406880d5048e35345ab8a7c9a9b1ec409e947300fa01fc84688152521091e3d8813d048e217442a86371052204c0d3908d01020bb43c742478ef6389c3a587b1027a44dc6a687b1048e29dc71e94751515091e3d88e0710c61f6c9fb824693730bb442e424790c61fa43ed93a7179e219c382924516d221143fc82470c0206ac58488b111ea35cc4dc932506aa4c5a713c7b1027a219c22b8fdd1a9b15d42d4882910a92d5e71e8b56848f1804433845710c61fa43ed8bcf274e1c149228b69108a1fe46a68e3d1e7622c447a8d731372091c5444d73954229944a284ed1a59353653a91c7181e30141a582e5262e4e9c53d8a7714e639048668cd6820b02640829137257134b6421903b0e41041606a809901a204146964c9b82ae4cd25abcbf71521255620283b50915041635181050f6204f4339867110ba2e7c42a86370aea204c3f993c708724c42082d1370e961dec082494594f60d8453245db8d5e2a82082c1051b32176a082c6a30ce215d42bd86010f62381c3398157173e176c3828105248a2da442287f90fb621842de87e9278e255435a8b5709da30146078e0f05ca22745f48b091c9a22d44a4894496af19cc0ab8a7714c20d8499a8e8910de2a2a4dccb690e0a301460782e51c9a25124aaca7b14ca3aac99a834b262e2a3a4a2c705248a2da42768c05181e188c31587ab0c1a387c03485e1232a08d42a0812b01d5176e3518705020a1ec43fc8a750ce215d47038a5f06c2210c2ed88610c761d022edc3610ce6055c74493351ebd091e5b983cf20b904163d890e3242e10e41a882c1048e2d5c89989ba81330264572874b01aa1fe4068877b020a02645738ad9256e09e45528bcf0a4233bc085803b20d22da413e901519962eec433826508ae06ec1d6803301262c241d783cb152623c45928a691dd2106c1fbc19513e509f63d2871f01930b8c4254099820a0354068877b0e96) (ReplayFast.packedGroup 6 0x2a443ee88630fba2b3456f89d1141a26348b1886508be3e4ca2949af8d26212237ac7cd0e9614cc50a899513b22a5456886f514d60ed46f090691d522f3c24d8d491996335a37ac53313b2265450a87050a621d2c6f0947918d2243451c4323835a026406a930d0efe1bd41918adf159a2a44559908714cd0c8e06a8099261a06b43a580a706461f36576878b8fba4b2443146f58e961bd44c68a0d13a22b6c56f8acd15224a9c3ee884922c62194431879f08be514a37ac74b014e0c8c5768ad50fba2ee413280712592042c43583cb0de90c8e2998a15132a276454a8ad11bc22f3c19141ad813221dc06a877d035a1e2c35185e118e62b6a2f0c7050bc1153632593190c6618bc081854d1da91e2e9d4943e835b026406a930d0e9606b4351878b0e0a029c9228c8106472da4382886310ce3e843ee87e9142a2bb413e87cc835b026406a81ad0e961e2a0d6c1ad013221dc06a930d0efa1d2c053916d03b21c14640924516d2181c42189af15da287454c8a6f0fba270c71d836510ca218c292888108be0c8a4d7c705248a2da42999069199609f450a8a9514d64d7c1da9250840b0ed451341ad813203543a5878b01321c140d6887701aa1df43bf874b079645b42c08205260e17e41c99341045a15d497c871e840b16044d78205010116060d181a50729081603d8253040a43e466f80a30386007c33a94150b0126be328805303fe07e437c80810be6094c1c982f3163d20a65148a2b175228e20d6c09901aa1d2c0d6878b95b62b7c54887dd1566181c5d0916310c6219422f8f2c835b1c1406a874b01321dfc3be878b080643f421a85f9268215d40d6478b966a1e2c97c93390e3e115c11683fb02e64a923c5cb35173e4eac12482c9254a4a541cc42fd84a609249a68b3527550a762fc86f8814f2adc2998aba8133029c5fb8099053a1dec55680a705fa1a8c57988290f16100c720881d027a26bc53892b524fa275e4208c0a935f3d7c053482981320a743bd8aad05fa2af4226c6a318c10a760538bf70132035457982fd014e1e0414e8ad70a6229643518ae10e0a2794510874b15360efc634844d0c3218dc3c5862f01b2100c3278a3f03d23f8c4eb8f690dc604cc09681bb060a0a1c14087210e863ca42d98e2b09e1113606a8099014e0a7422688292661113604c8a9b01aa2bcc053878114b20efc3a58abd15c21c14634884513ca268451087f9089a29c496a823b201e165c2738ae9135e2c8422b9378935f4efc7ee444d889a029a14eca5915c20a745fb8a9a8cdf334442a429d9f8229c443689e321d62a1a053c2fd0d46035404c8ae10e0a2bcc4f289a114421d2c32d8af5014e1dec556829d15ae31a433789af157a2d0c5438cbf279a29c41b08e6910863e2c45f8c3d19de3dc430981b510fe08649ea4b4395c21c1455686a3187a33bc132810b163b0f3c23683ac935f1a3c2768c05109a18ac116840301b20dfc9438a7090430e0c40bc0c301d919be3a5809901aa2b8417e86a3014e1dec556829d15e62b5c57a8705153631a44f289a1144219bc53892b5083639a461e8c0b1ee242cc30993ac8cdf1d2c57086a30ef62ab457a8705186e2a6c9e68ad715ea26845108abd0d1e43342768c0718b23fa444d92d90c5622cc196c60d01d50a7604c80a705fa0a7436386c9248e1dec55685210d46191c0858220853b029c04c82fd0d8e1b24923834b0ef62ab42908af315ea1a8c06a8ae10e0a1d2c54d8f9918d2302c3ed884127920a7453892b5083649f214ed3190c5e015c9938797079634aa053c09915ea0bf406a8ae10e0a2bcc3a5878114b2029c543829d065a0a243378c69172218dc574810328b2355c62592190102364c1a98e2e8cdf2b5c5438abd0d1e39fc426432d95c21c143a586c70d9217fc9238817065a1786634943e865b27944d08a210cb62af49e487051086158c94991db06d23aac273884f082a0cb214ec099014e2a1c57a80d50f0214c452c82fd0d462b843828af3134228843fc874b1536102c6f2884d109629c43d28c69053a2b5c33785e1121a28fa14ed43f150e27944d08a210cb62af49e48eaa814f03543c085310132296457a82fd0d462b843828af3134228843a580a7053a2b5c4108619135e29c411d83b9201e1e8c3d287211e52354c69749af95c21c143a5842b1ab231a462b86cf0b96174c5748eaf168626a2410c3df05fa035404c8ae10e0a2bcc3a58abd0d1e31a4574882114e20ee458e482188563564410817302f6355c62591e513512086215924a853b029c04c80d50f020bf436386c910e617fc923881714b22b8414e8c6f14e1205e1a6879715d21fbc968429d8d8e1b24923846f08560f2414e40a781aa1e04298809914b22bd417e86a315c21c1457989a114421fe43a58a9b077e31a42b180a715ae19bc2f08a3f121a193c538841b04760e2406c86308bc331640f486930d2a1784371466f8d461c144d08a21157a4a4c34790cd0dba178659289290bd616cc80340a795362bd4a1f86c70d92491c57087050e962af45749011014e43f42f040a795c24a4c52c8af3077e27944d08a2114e24b546038621014d178680882c707fe3f84337817319e10bf62f08bf705f9178606a809915c21c1457a8c8b150e17846b98c69102e29c4818879715d226bc8958820902f035404c8ae10e0a)) (q (ReplayFast.packedGroup 6 0x4b946e784d110ba1e5c589871f23b6061c11e89ff164a04445844cf7984a2b441ed805310ba2c4c0fe815502a603fc08584d1156d30961ed805310e2080c3288bc322da1b1c36492831989037e6128ae5013234ac43d8cf708061d2c06a877d05fa309457192fd0062389c3cb82fb19ea112c0408b3d0b4e446c5348b4d20ae00ac11a823d15261d2c1da9289100a00f485880b1138616bc5678ab51bbe037a713c0991a56389a6c9c64f0c5d34ae06a80990efa194467b877f184a2b8c97e805300622a4c5da8c9f0bf247cc53f4cf7813200c44fd8cdf0f2e02646128d9315c5309601880d501321dfc3be8c2515d62a5c67b8d2b10f639dc59688549cef1f746454d2b80a619446958e77162534ae3ee813d046647cc6454cf78132309454b803113f6026457587dd0062337c58987bf191605cc90b86c70d9250dc16383fe99bf21740184c2599be34ac3cb80d501321df43bf874b184a1f74029874b100e2ee41e98cf69a5702646958e2790f621540184de185ee0bcc1524d2b99be378406a80990efa194466f8d2b0efe014c17e8031027a08cc8f98e27089639de0ff81a707a60552720c86717562292713c2f305ee2ee413283d30549337e69582fd0062035404c877d0e9629ac3828c691c4e21ec42a8b13165a069c31b8cde9c4f194470a885316262cb40ff8a810dfa1a8c7d84e15952a08cc8f98cd7150134ae01880991a5627ea66fca9514d6337c2028a809a570bf401880991a5621746f0c7971b27035404c877d0ca21dfc0298d738fba1d2c40285d7176b1d2c38287dd18d22ed2695c8450e962a54535870519e221743cb871f23b608f46958a8108ba10141b08fb107d21a8c74f4d2b83fe061c4ca8a150da6196c0b981a901b203fc55b84ef1686311a678cb1310b9337e50a899513b22a545358ab715021c141da845d06c2256c42182351c3e3fdc4aa4cd788ba10141b093709917327c5414c57845a315a625c44118950bf601882fd0882035404c877f07aa1d2c42e87971ced0bf6018809905fa21ec8748859086e44f217ec03101aa02643bf874b05fa4bf464584372845322e95b8c4a990f08b44ef42fd81aa1d2c04c877f0efa00c417e807d1c0e1e5c6128c578892277a625c85d0f2e30f68ce89de85fb2c4c09e82fd10b9307e32883d901fa07fc6b242fda1d23f7c42982338bf24232068c85d263e03f4589403181aa02643be85310efe1d2c98680d1144226845708aef15ea1c143cc803115ae08cc17e8a71162e08f43c58c8697230b24954478b90960dd4850454d8d1e31f217ecaef15c22bd43cc870507aa4a14116829d9096100c1c9423381a2026457780d515c22bd43cc8a9b2872034404c8aef01aa2b8457a87050efe1d2c942822d0f323852018c6d30132034457780d515c22bd43cc8705134228843a5865b190e2e9c0188a71047a1e2a018c0d115ea0354570809915de2e9c3a58c870da61e6438289e51342288432d836d006211f4425884905c6066c2ca82fd1e0900c60688af501aa2b8404c8aef174e08b43828c690da61e644f289a114424c343be85310efe09e43a58a9b10ee3cac2a68a87157a4f249498b5b006228fc1e09177053a3154320810f021a2e448b1823320e92e4644b8b25114624a43f087d78bd2201214ec6d30a62196c351829d183e07648b6429d912e2c9449d88910d8a014482c403187b21944029829d0d463154320810b0a2e00c40a9429d8ca20f6414e90fe8f17212c424842306ea165480f8f0485fb212c42482e30d321094774889681a3026406a80d105fa1bd656d86318fba4aac43142fd81aa02643a5877d0a624c3406882fd0a661e2a2f0cc3d10d50bf650a899513b22bb456892c70e0a41a465f827d1902332ca21429b86f21c820d6c53315a1034604c80d50bc22b6c3ee88630bc2035404c877f0efa06b456f8adb0fba2744506898d0da614c43a586a301a2299c14d8a3505fa192c3398f4f0c6204f43cb88490dea212a17ed0650d8228344c68ab31e5a40b460890f50d2e202c592892920dd0a6e56f87dd0e96219422b83db0ca2014c101815502a61a8c14d89e301fe02041a784b30ce647e40e593108537299c83286c10d463cb487a86fb0bae202a068c5e101aa02643bf877d035a2b6c3ee80d10536192c4f1943f0c664bbc27d80fb129d0a6e56d8adf0d821a8c14d8a7d10b63bc4796429b87aa10ac88682fd166a1f5a068c3d50e964c64101865100a62acc0aa81530c0e036408586272442137428b88650ab2034422b85f90536486425946f58336201c402886505be43d42c88f388bc306b404c80d50efa1dfc37a8b9115da1f745dc886b187a31542f08aba987b115c8604b91813203543be85e1172109be13792569723026405386f515da1f7450e89e10e0a03543bf827913862ee42dc86070d862c7a5a1c06d164324e434f40d18ca2034258fc86510860c3410d911481a30f54101805302aa156407e85d70bf2202c040832b01a11bd604c80d50efa178437a49e38a0a50fa37ac1ad01321bd423e874b1996219c5e780a70a6627644ca8a150e0a4b9462a8641108606ec06393ba8deb02640538533142a0354986874b20d2332c37a870510ca09f48ef46f58a6627644ca8a150e0a1f9c13e930886470b2411541ad81320354986877d0e9606b419186f515b6) (q (ReplayFast.packedGroup 6 0xb0e10086fe84674d9c42540d58ce64c4431b40998afa0b0a018c0df15d22f4c23e80df04662b5c06a8ae10e0a026457789e513422884018877d0efe09e43a58c2514e2268c3cb8b13030e315c55e8d210e3e08f464e8c690c6e3d3c3398feb0d9e06ac6da8805101a1f7c67d4d2181fe34ea62bc70518ad32763f0918b0606201a4d1cbd3046600c404c813d1346037c6128a71046602645798031157a348451f80e707764ab464e4c4b8f36312c44b4d21984a2f4c06a803101321df43bf8de707b6014c09e92e310ba01f484684ab0aa6459a64ecc4926a5312e03c83851c861c6c3134a07940e3152614c7e10ff6391c5844c2597a6037c06a8ae10e0a00c404c877f0e96312a5e9c0df0466035404c8af3006221ec5748a9b15c21c1457789e5144243a453892b518d221543cb8b1313562c5c8ed8187150e10149a980d90aa218dc55e455181c227fa213c79b185108ce06a80df15c21c1404c8aef15e627944d08a2100621df43bf8233184a21c45e98a3f14e231a4a1f8abd15d21b4c422874b0cb632743cb8b13030e1542119c0df15d2037c06a8ae10e0a026457989e5144200c43be874b04661e5c5898187084e29c4634943f157a315e45583650c1a210a213c03101aa02643be80df15e608cc589879715c21c14577877f18ae2c5a119caef153604f41198e0714e24ad4a1f8abd0da62b844f289a1144221143a5865b084e2a1c1b08405183239bc8ee935301c222ac4ff879b00da24e434f8c4c96d34f0c31b46f5881a0b7466640df81aa02643bf877d0062037c37a8b6915b134762fc855896d32b6c3ee874b16d22a444388c9d0f2e2c4c012880704020cac65e4c9d90e204f4119924896d32b6c3ee8c9f14fa109c3df8bf3242d109e09e823323e9037e21380df15c92c864208dee81bf109c04c8aeb0fba037c58fd2b910c522ae38288aa93572cb442c49a38c6e4ab497189058aea4f0a455cb4d13fe1c72414ca8305fb181c6f440df884e026457587dd05fa29b406f803101aa1df44148b131156192c319943f12ca3d3c07c84fb152e19cc4d586a3193e21ac54184571d6d22ae58981870f2e1b4c51d8a19133221143a5865b157222ac4b28a9691571c1438e84ef0766039c608830b168520a6018842701322bac06a877d027a08cc42e896523e639dc54b45518776039c2a8883d107e32722a8cb170e3a08f458f44278e96035404c877f0efa14c417e80df10521e5c13c842725fa29a457188ab0c3224142a88069146e476c4e183bb03ca038c260813309e2014444ac895123922ae97e8279120a154468e8691156915464d18069169a201c40289c3177208d418185af0bd222ac49344278e96035404c877f0efa14c401882fd10521e5c13c8b13030e154421389058fba268c5b48b4d23b62e344038e83177208d411e8303113e444a213cb21013203543be877f04f200c417e80df10521e5c58981870aa21c143a58a15132a276438f823518d2476c21386371e9e069c96386731fd619dc7948c810d9e1e248068a811bd24bdc3098e9a884f1e5c51c871f047a0eec4ec8995142a2c4c0c38845156e348427789ff07be2cb444f87a710b2241443d847d084d2c8604c80d50efa1dfc13c803105fa20a43cb8b13030e1544298874b0da62c844d1c7dd16d22d348ed8b8d100a270c11e858f13452c863698705108a1d2c32d8a15132a27646348b4d23b650fc11e8ab7163f13bc4ff806d16422cba2a8c7050e9629ac75189f112e21544532871f100e38345dc82dd03be4bfa2a8c97113e214c43a586d3163e2984325943f0aa235ca58fc7050e3e476c4038805138613bc16e89a38b5e3eda414c0df05fa00c406a80990efa1d2c09e8829256e268c5348ae3163e18dc7a7916b0ce52c7e5dc924516d228dc5678ab507762c7c073807925fa2e346399339207a1b5435a830d28163a5a4d1d43f14d221742018ae325fa2da45c6924513862ee451b83bb21661e9c55a8bdf09ce31cc4d193389a3b34745344b1f93862c7c51b4d1d95c6270c51b8ab5163f302431d8c72905304f406a80990efa20a42ba8d2b211920a63a580d501321df43bf827900620bf406f813d25c620a411991b2905346cc382943f248a217420191f3105238543ee8bb9171a128c68e8a7325ba377c6408b1e9a3b0d8468e4e159c2a29aa690ca15132a27645358a3915a22adc54083bb01ce0d84421895b0706182c3068235047a103c44289ff11361a343154d1da0923472446ca5b077628a206fc0df0062223406a80990efe1df46128cfda57233de6398aea99bf074c3674bb59bd22a0a446c0d501321dfc06f83db0efa014c3a58cf7111a1e5c67e488d99be33dc3ee80d501321dfc3be803101be3094446864f1772389c1328acf0d5e1344435810b08ae00ca446c09901aa1dfc3be803101be33dc66f813d184a0f6c029862f156a2ed456785d70d5e22342684cdf99ee035404c877f0efa00c406f83db00a61d2c66f85530a9e2ee41328d210f2e21748468b729a431f746908b4c9c4f310c5584cdf81aa02643be803101be389c67b80d501321dfc3be805319be1e5c6b94cf781aa02643bf877d0062037c17e8ae319ee389e5b980250aea04f42d48d2b8bde507a67bcc2519ee4b1c4314cf7984a2b4453589d9132a2854382874b0fce1fa467b864f156e) (ReplayFast.packedGroup 6 0x2d29ead32f242d2ef65558bbd15bd396612c8e58a7a736ec56653c7986a210a9cfc7bf273d3e564518f94a7831c2c7d753bfa81a0fb29ddd39b0eb61d743d78fab148d3d663268f58a7631d543ad8aa6a75b2a8c3ad8bf8a7531bfc3268df2a74f0d4412982ae98a3175c62853a5954a36ec56c539d849e1cc29cdc74f0eb62a8a9c5c5230102217417b8730a7070ed49ad538186a20abc17c8834a6fb0f648ea5379896e505c25d4e0599ea38129bac01110b14dc656f8a6f201e295a9b3c76d15451d8e3b18adca6c72bb452b8c5315314d86542933515310d162168345096532e60fb8cb8a6bf1d9c3b48a46a6b7106c1c15357a3f20fe29a9c1e914694d3e1b08a7e8f2b3de43ca5235a46a279a9a6c7970e5e4be29a0c84d0f324c12930d2610801335e66b8abca65f0b043da878ea0df41bc5345323857a0ffa98ece7915494c6e5598ae125563b5a98bc50723e54c268fc84b6a60701fc90b52f5862a0fe2979d2d514794bb63ac8c52a5d70b1c5ea52e786ae0ba417983f8a5b30be413052d794fa2a1c540853315094b5651c853314694ae6856848ca3fb47f40bc8b351d6e026a8fec0a1014647f2957caef0f322b82736ca7114de39b453352a381ce0e1a94ec99113aa2844593529b931a27445068b26a52b2e9c570434b86964a3e13982ac9d133a241ff528b907620c418d8356a50f182c315806d123a13ca302c55f0aba168c302528590ba16a48f949ab93562152941c5010e5d49fe23683f8a4f72b8480f8c42a4e715ec33b4b57859249cc94787ed003205e41ff8b5721f949ce3f782c7251d49a63e18d02a23701ec12c8b469353446c4d45263a1fa43fc1ca825901fa020209ec735027a1cc2930cfbd05992d862928b60912b014444a84f2a4bf1a4492ec1e50dbd495e9318b24a4a70cc440351fd8afa47f2867c52509e13dfe303874d0c82149c867886b1bbe228c7bf8896a3f7219c43184570fb636e2777c5510701029e0538abc99ef4f6c5484b3b8ef24752414c84318ba2cea17ecf2b253a212206fc8290d462ae454191fb0d921b1ca1b8af301be3bbc17e870515ba2b9467b925190e60d343d787ef10653bbe4148a830d464d5a66ec3d324b9335e6088a3e92af005c00d801912ad27de2d28604905300c48fd8cd7105227dc5758a830e0a2b7479f8af115ca2ae45798cdd082228644cc836113ba40e49b8884b205a41943cf8e1093ef1c1456e8ae50f5e21cc5418f3f15e210441b08ab906da27dc51d8bb71ddd3aae1a78255142d27de0738c1b13ee0e1a66bc03106da335c414870515ba2b948b18f5519ca3aaa924c65103f21bf266bc82915e22a5c572870515062ae44ee8a191332335c57591770e1a1c2c3828ef12491493e2de85b1101149262028361180e1a5c1d84cd795ba2a0c3d78cd715e535a632885ff1ad10ec644b889b10fe235c0708383070e0ec412051fb95722a0c01888290e0a2b74572912b249221143db91fb0e5e141c971524995a63a34578482990522ae291ec0e90d221892913c0e90c49481e3ce823d169947ee57890e315b944ae8958a828f1700ac3c54e47907a391a879cef121e5409e0299026a3cb1b4c01c4e2d83aa38b23e7c6090f9d3bce3fc8ef2a21b10d4886497b8ea625ea799cdf11e65312e3ce8c4a914b16f44524c459be231126ccc7631b313c1e0588f06a04f193c81350d9815e436267cd0d319f11d963b28c52993b1d3464e50dd80364372716c0a124d11bc63788e2ca3c71d3c6654cf38ebe33ca505c36d141509ae386826a9c931bc472451df8ea6513a8e6c09f2889471e927814ea3871d84942502f8ec640ba6d7c67b1b5d3b264398ec8a37f0ed484451b78c9a3eca8d9c70d270546c60b993c0a3570d849ea51a1879e4a0a644c3b919113cfe4388f3ea33b0f245c1517b814a470a5aec87116b9408e26b9022a2eb2c9444b8b0904d621fa50bc3db142d45b674184f29ce3116c7385167815a02bc24951638f6e1cc28afc6b122a7078436f426b8fc209ac3a151398fc242c43a151338fbe2c22435c45f0fd221aa895ca97222b2bcc889d4131c7943ee3d793d0a1f302fc78450e38f6e1cbc83fd07f0e6101d628b8074a197214c6ae8fdea18316843e950a184ae277a61ac6131869423612890fa9ddf42343d7872f0e624d247775095845a0e6a846c7af0e5e1cc49a48255049647225a2c251168941fe9a4820ba73202d43c941c78352071c1055075907620e43da87f6835b2b5456681ad15ad029e0538ab2820f034c0cf81069677210459d8394a0df039c51b505d956a13445675059896e12f42398358a0af469c577503b95da1f7457a501f95b61f74570501181464f92806c01926353fde2e0859d0c053f8e2768aac9fc315d43384fb79f6e2a1a5e9c01717a53f661168c269f6f4bcc5404f89844a01127afc56d0ce13ce617882f70971154607485509e5b096439a4b9997322172774cacf03d228da773c257216d3abe22390049d573d5433982f71d3f06840404e9b8b2a4f6274bc70514cd39fe0ff86fa9c8f1c2c386888113de3c543204e2787aa3ab262bcfe718ad385620283829ae72cac17684509a57071c0e881529a430f549b14cfb869e12ca634cf270822471a62bd2f50f1e02d439a4bc187722f02612d01513f92f4e00c801b129d268e53a92dd1815)))) (q (q (ReplayFast.packedGroup 6 0x14c1568045088209bc07981431f12409c2c383a8808b04d41ed804501b2346c0ec8ee704de193c32883a50ef600c469a83ab15762b2433d8b76875731b46e186de875313e400d852929210e9602280d9075501161ed8b3b026a014c1ed83a503b2052c079826f0c9e19441d48517008a029c0d686070c4a345434786d715be2bd481d80710bc22ee2022c9f707b60d543bd8a13008a285c0108f8887530e94137864f0ca20f6c5ca826507520d5450943a9814e06b430386250dae3b5a1d2c26f0c9e19441ed83a50a2e0ea4773854306aa284c1328b95972a2ae45788ad30d1e311a5cacb950e9e4c6a2a1c0a7035a181c3128ed70d1e4b221d4c26f074a150c2a385170ca20f6c02980f302860ea457f8cb904920e3c02385290036161c156835510ea11d425b4587852a161a65cc64f0ca20f6c02982ab142e09941aa8af9172b2eec98d43a5874a15763bc937c874b09bc5ca814301e627dc327865107b6014c1d2855d055a285c112838f008a21d461c4b9584de193c3288ee7074a0eaa4fbc13507b603f40fe8d1a8b0f11d465c455d874a0cac1aa8af9014e06b4303862709ba18942ad8d150d1e175c81d880a874b1dec01883a4875304d402983db02960d24813838f142d01161ed8053274e011404043a59a6a4a949388586808b0f6c02983550bf6284c2ad84f9008909be09a83db00a605445e183a51aea036408081d907522e5413789f7006215724fbd0510abb3f3c2ae86050b464e9c040426f826a35d402983db02a203cc5ca81f704de27dc0234b95972a0e946929277069e3d7c0405277826a014c1ed8151006203cc1d282ad142e089402282530a5249dc0404d25875204d46ba81d900a60f6c0a880f3020203645e1905127f24df469253f987b6014c1aa85f5055a285c2af82250a520112828c7790ef634966928d35254a49c4557863f00692e561d4813500a60f6c0a8810101b241446de85cf0b8a1de43bd8b950ab14a9693886df18da2aea828c053026a35d40fb8bc30d9d09be124826f00310ea602983db026a05440798101074a12ac7488d7503ee0ea429489f78442006a1d4c05307b604d40a880f302020e942558e9108822f0c7c184f90aba15643bd85ef13ee21721d2c3db01fa04de0fe8d64826b0e943bd877907b6046408b8dc120a2036407e813507524a949fc8137172b13745ca80a6a7f317cc2fc8cc508e6524a09bc05307b604dc1d281171b82414407e813507521dec3bc810b0ab2145c94743a988824b2c14f83a909654a966e083a500621dec3bc810b254941466e083a500621dec3bc813702160f6c0298d65233a07641018d259a6a34944b58aae9a4b34d4910896b0a2e2b2463690511a4a1b92952c0a71b863152947d221014d49c630392710c4934d65688ad5159a31b463e44ab8492110495243a5823204dc1ed8053074a34d49478cc50a52045c255528f87b6014c94743a5826e0f6c02980f301fa04d4a4a93f9074a15742948cc5251f0d249475495804212aa1d2d3f909f24864040834f0749524e90c8cfb010152462f7855aa7ff2b144b58ad0a52b19ec3528074826f0f6c09b8ee70c9e194408593ff252a0e6c2018441014e06b485e8070a7ff0d543bd8a17252b095c116864f026e1944085949127fe4a52a48c13723394ffe3bd83aaa52b029c0d686070c8601c42689295258d49c6636867b15910e9615683a50965409e05280a106920ab404b84b29a6b0f6c0298d650abe15740fe85a3243249c404044ab8086113e124827105550eae1ed8053072a0e5c690824907560ab41a484a7029604646628117008614a493b43ab87b6014c22783ab0295113e1ed8397052a09241ca843f087a10ac6908b8323aa014c10181f709560eac8138273016e02542f7844f0ab617445958d35035a029c573868f28e1113e26e844f0b4e47249ff51a987760d948d44075989a00d436e84dd00e91c062e385d30e01523e0608197163552363048acaa91743a4574548993fe189aa43ca792062298aa42c86d21c9520e6028aa49fc72af47f18ae0a8b3516455c4d7f8f6a35fc419548184b21cc2686c5f31a19403600d900ca8ff058c7845479a08a2014a31c59728c551de34b8b24a8eb29141e18a2aa8e70cbc4514ce795ee339c402505b8f3e416a783cf07199118063ba86009ddf3bbc31150f382c6084c1f64e659de239948794869879221a2a38d2f9109151be0b183eca8d32a4c1da8a68a8cf0bac166546584ae0f641c9545d8a4e5172a30cb8d172e201c4029045214551763568ed6a81b00fc01d9220a6cf1db43b78a469fa713a45934d899b122baca068ada9b1336247e98a548ec71d8c5758adb0ece2a9a3b1d3670ec62aa2a2ccaa909da2b729b3c76126cd51463a78ad8a89f1d54568544d968e0954040544ba62a428c59284070915511601d8c92a8871a3c3038cbf188e3b5c62a89c70dba1b7c2d7944288a712d425d91f924320bec0d28452a88706bc090899ea85f1d6c550542d954e303c56d4e0590b2381442a5429956231845505423904a0c543c74f3582e23cd2a0ac3d300a60d2a7dcc9f11f7227b2a08c0531f9d50363b48a52a73f02049cf817ca7ef2efc56f520b8ef2482a6bac3db1ae93dd66c98f74a7cf094439a53e595da29ac2088a80a7b716542c786dca7b301542ad40b5862a) (ReplayFast.packedGroup 6 0x390443181bf121609a41828743051a20f4932823712a6226c34b8c089217242c2334e41a48e006400d801701aa26ec7858921006e1f9c3f48861114e06ec62a4c69a86e3c9c81682611dfe0ee400d8019002e248401b893d18d201647918e4110c93896923847d0032006c00b8921006e389400d8019002e115c8e64f0ba48e006c00c8017124200dc712c86510ce2eac3f486c3114d2f4e22b8b8682fb2f3c3f385b90e8d03567a4943704c23bfc3ae924708fa006c00c80171242244401b8cc5012a0354758817d08da49948e689531e4e457467988430e0a2f4c9f1895720f2148402589330a7a00c47124cf3907e0d8c1b2888513d6229c3f4874282fb006c00b80190c32491c49e817d1e4e0d84679417d88fa006c00c8017079247346d8845702fa219c4cd86a30ce624ca679c01b002e006449e943704c23bfc923892112223c9c63483b923ca01647918f0a81ab3d24385800b0036005c00c924704c23bfca1b875d008e2484020803716b614945b086450c9219043ed87dd0fd24d7464986a30d721abc80689331a9a00c49ea8f7701aa255c26e8cf29e93184c30892471fa231cc5e78867201a115ca1b82611dfe4d7441e847d248e006c00c8017124224448e68f270c1e3d2402c893312ae460c49e4fd1a86e098477f875d248e006c00c801712422444361883d1d6218ec99b4f778c963f427a4c75d0a4233bc3a281bb13d535f63db8f4884c30984923482385ea0d6a151c66b0b1a2122130c261015209e400d8019002e24844888037198a02546be8823143e4d74151845708ba118422f893d075a0ebc1e983cb12a63c9c603841b161a3ac43d3859911462c2447588e51ea21fe464793c500ce3dda9e2c9310b32225c34d82e522c1323e30786b91b9a323c3204f518036006400b80230fea31cc3ee82b11ea10a8e00c801b002e21949e2801b0032005c01b8911124250dc13080a91046287c97488670d46500c23d93cb26ba0a8c79354039046287c13080a90036006400b8921122200dc6628095075a0ebc1e58ea91e4d3dde0f189f290470984054801b0032005c41180231eee117449e87f50fba218c35c893326370ac49ae4f778032005c00d8f77104735f46a682610152006c00c801721ba208c3ed931aa1bb117486e48239afa3534a1b826101524d743d88fc11e4e0ed441193cb933637b2411c86d0062217c419840310454c6e054801b0032005c64f90dc9afb098405486af2796310c6be86d30036006400b8921006e331404a886708ae118422f83ad07a61b3c4a98eb10fba07a49ae88a31ed21b8c90a89270bd6485c03b8dec9afb287c6be8861174935f63ed86d30152006c00c801727964c6c79386cf180e1f746be53ab886e4282130c2611a9a491c00d8019002e3a9ca0153a79cfa267c36f50758bfe1dec2af4261a48e006c00c801704c24e9a689c3550ef6344a130d4990032006c00b8095108a525c02093ab06aa21cc2ff877b055a0aa483a83d504c1525e9ae8eb129321de4a1b85310da6006c00c8017124224447d189bb292e0cac1aa834f00461fd43aa87dd20b6202c6ad88070bd202043d08929030e2c92a4cc957293241e46f654998036006400b8041012a00c4a4c900d06aa5252a4cc7dd10ca115ca0154978036006400b8041012a52561e782aca92703fc0ff814ca92317e46c653f98bfe15629f1c09f013602749f180230fba026c04f809d18863e8c6a653e38a121dd475a935c8717006c00b80191bda331404a899b10c6115c3ed83ad221e1f7480687af0f1a408c2bf8eb50e6a01f43bb817f04b60e2c1fd41899bda183c92386a90da60f7c00b80190036248401b8ca1031219f45d0899b200200d418881bb161223943828525108615940638dcc8313491c6a68ded19422e1418886a9002e006400d8921006e39f436f81b116122304800860f0312199a6b7c86f1add443e3dd910ea74f26cc9c7c96526b943768f5893c8563115c5ea82c105624a4404085750f1a3f9c3de90dc8563491c0b982b0a6371b4c662801b0032025400b92cb174a115c22e83ad127a0f344a986cf0d5e310c3ee8c590fb635f6806935d27aa35f2965c01b0032005c75391cc937f1934763495f937e257c15252a5957a1a3c57a52778f5e2b0a877c84107760e0a828c10321cd3f6606c81010c4a2af263fc3d5101d26a604c89a8874b182484c88490c460b9c0cb8597112e222c03688b5123a25247ec8c7f01d60ddc1d2884298ff002c0608c7e9fb31824311859709da1ea23e7c00b017e1f3c72d85b58b6a1592774cee9152536b66d68af49f13181c5584d35955613b456f4d178c0e345a692ca990d0a2a2a511cfbd14460fea65cc1a5038608225cad1f307f52e269f1808096ef1e6c87749f784b202022f0c51b0a3e2c2a2c3c68124b9153e5a6880703be0b7413d92fe89572b6c50a89d9158a2c5456843ab98da2b2456a867b15750e9680187a88693141431c426f9fb2189a0a1cabd2792189a09ac0810a46340a022c9f704de193c09a804508820d242a7854702864014040414387b62e0c11080f309563a440a1844107b64b2c14f84b308ea2e2400d4349808a11044fb826f0c9e04d41ed8053074a0d3c1a48081075603cc2558e9107524e3c14a854388ea0eb21d5c3db17050e96022919d13ee285c129808107b6)) (q (ReplayFast.packedGroup 6 0x125666d885f092a250aa35c78d14a1300610184751802287a940c34d250150de10186510e05505e386884304361d12a03c44110e2217aa01c57d01352d160108b44a7c70d5c41a53cb81fa0f341ca539f81ee026a9c7c10707294d764fb8392a4ab0f4c92a533791464c9e47589f2a047408c2e6878e81df04c409980bd01dd02d641888330bee408c05a8790902b2054409870303921be298dc7ed0fde005a8e0d1c1139d4c0e185838500f20e241b284191fd9312e07383bb0f3a4c0c3138bdf1082312a981c0e7077601e438d91a90712066c7f650078e9a1f7c803880489cb22042728b24a5971e3c2e68792a2c3106c8b0508588ee4212849d09315354a4605180a508f5008e19c877119921e5c011454f8e9a481c3ce854ea48f2a9c55585331545490e3d88ac2a46b318452f51cd81f2026a7cac6b51f292cd65cf8b35013546c66918a22840f1604103518385920ffa86ec7e908c62192161c873058538c63858e30a0eb14249054b1996322bc2831c1c50df54036398872f04b23f8628580809fbb040c3194fd185f2097204ec09d15813dde4248af49ea32a843548aac9e932b8456686a915813c8e869898c863f471418f8f0b88e2005a77fc0fd23393a565799001158d3a4614f84bc813b1d84562409b8136027204fc3d51b6248645c4409d813e027400b4e418b4e18da712cfe3258137de2ce878c9bdb05b433b4d758d0a2af26b0d1f908e212e26a6c2031a99312e0cd8c4a9a9b19446ba4c69957a1a145654b9d95721a145634b038dfe1bf42ff8656943f21c45b984b693772c248348b2493671644664495790c62bca4a9c4b709763584a0b494f95661d8455b493d85d20d62499c02100fe169c8e4492182060202488c75d1489242e328805320e9240e74a8ed487bb08d400480790702065c6fb438b9102387c260862684c3218c188886683130f6c5ce414d8ef22f1a054c60920c5011e3fe84928083169c31740378c5e18cc2d387f28047463c7278e3680371aa471e4019870a0e040cb82e71205005e00d8019002e491c01180a9008e117449e804120ee24cc0a686af1a9a00dc4d990dd0fea4c6a01bd35d286e006c00b8019008e115c01180a9248e117449e8911006e098477f875d00823df45b0845f08c224840a686c11612220430988f50d4641dc4998f51242e4c0c3fc82d528da3c9c6038b0d19e616646e287a8829b501c020c01b002e006402380230152491c22e893d08be1184a1b8921006e1f9c3ee886116124d7480688e5008237b41c590010c1e253c38281891086353406390dd191e41a450f4041812a006c00b8019008e115c66280230152491c22e893d26ba1f6c3ee900d265e2f5413092e7075a0104948807d236251b47ee946b144619cc33b83dd034a1b3c3c49327029903569ed8622808f006c00b8019248e011c0208b6f10ca2e948068d4d01aa266c499803112161cec29090c512ae3ddc4dd490b802e006400d924716de219c4328bab174a03544cd893300621fa449080370d862c246a6900d008e0104488890b12ae17fc7bb8fcf13761944862922112a61c34385810d1101242e923943704c23bfc01180a9077e1d7443287e91756006c00c8017006e24844338b6f174a1b0c44e88cd26ba266c49988a31a9a1a8c0208911198a0ac44a9890b137619cc98c864d0ce23c9ca4985751d524e7c4d9490b877e410c74981ed112e0ccc24840d58032006c00b890b137650dc1308eff00461d74923886501aa1cfc420883f174a35343f487db16de40345d58867008e24840208911006e266c361922112662c2444e80c70062239445e89eb02260ac44ab85ff0ab6490c26e886d189a134c50f86970acd242ea1b82611dfe1d74923886501aa1cfc420801b002e00645d28d4d0fd2219c5b7900d1756011c4908041006e266c3618645126622740638031117a044c7bb89570563012c68040d5907e50dc923801b002e00641308eff0eba2e946a68b6f201a011c020874501aa26ec4cd85211266255c0188f7681ab50dc41f82611dfe1d7401180a9077e491c3a2801b002e00645d28d4d10ca1fa45b7900d1756219c02389210082244401b90431336148429286c31266255c6798b09006217fc793855b1f82137450f8c4d16a651da011d35d0032006c00b80d51366242c49e8431248e008c5b78d6f2019008e9ae80190036005c06a89b3121624f4218924712ca35346b780230fea1f741588ca11bd9242e13080170036006406a89b31d223c9c92391e5271e353206ac47d248e098400d8019002e03544dd890b18d2473496583c908ae353443288670fb61f74351935d13364034499887300623f846bf943d059648d43d7878e9217491c48588650fb61f749ae900d10ce1a8c99792172795242e00c801b002e03544dd943704c23bfc923847d12422444662809508ae242c43187e9239a49947938953270a039c6448c550c0e25cc5818ed69217491c430890b037e0f7c23e801b0032005c490803708ce243c3608092921750dc1308eff0eba491c7be84571216245c00c801b002e03544dd847d122200dc662809523be09a43a1883d0e16473493288851e4e254c9c280e1165e39843138697009613ca485c0190036005c06a89bb286e098477f875d248e11f44908911198a02547128f27077240b463483df1e16) (q (ReplayFast.packedGroup 6 0x9d404d817101f219cc31986a30dd63cd4201884b18e62bd213acfe70f764fcc3eb91c1002e3bfc13a47d78f1237b490042c58f2e2bb45409031109629ac201905081ef40c453540df8f6e1ebc3698dd70cb63f9c0c3879701ee00f457d82c50f2e1ebc3db8fe7030e375c07b803d15f600c4369865b0f721f5c5798a8301be1f745368c9f152e486443186a3173e0f2480547d78c0e2e5c70e8a8715ea288482d8ef11cca1d54592893b12523b3457b86c5037a1914a1887d69d9b3b5c63085270faf1cfc3eb4e1d8c0e2e845cb803d0eaa1f745b78c73171a51e44028807037e0c3445188a7124e225c46f85e9066a1484a0b826c95f7265457d40f78f6e1ebc6eb8fe7030e1e5c07b899513b22bee50a8aed15de2adc540884b1092104c34b889721ba36bc7088ced114527860b8809a81ef1edc3d786d31bae196c7f381870f2e03dc162cab914ee2aec55e898114022bec3ee880510923bc494b40f78f6e375c7f381870f2e03dc4ba89f515062a1454387550fba218c425905b100e1d1c43282df21ea387207bc7970f5e1edc7f38dd700621b4c16289e110963cac8188403153603dc53849e18fba278443240f7879242341ca80f728064f0a4f0c7970f5e1edc36982c51fce061c4f08ecca01742347dfd39f07293b3650c899913ba061c82d8ef11d99278623187dd0eaa218c40280b120b63bc43a38b971c390b1657a89e1143a2bc481d8755100a218c57b874710ca216c23288a3208a14844c34275858a007401887b70f5e375c7f3879704ea08ac3968251267e4d0c80587db0f0a0c9c18d86710cee415c35181a1033a453425c90550eaa31cc37480551f7e3e62805d00b236e4db482b914d08e60f4419483ad0656042c3aa92210a4220344038c550bae1f7435185551559402e050811d201611cc8a6c3431095402e19483ad06560ebc42593e50eaa201c3ee8a8700e629c277fc24b27e12da62be850316d13bf684280169baf3f9c0b9927302e6421400b847908021e246f64daf8c0e2e82691c6970836241c4519197118e4f140f64b838ca2526c56845558406194437d43a38746259457143a39a4629ac5778441072608b45c180d9107e2b442aa8ab7198219ec562885d0f2e36bc38f8adb1eaa148c0cf83a29b5f2be45758257293d15566918a6b08822e0c08185549a470d84540888315de21c4568896702ae11b4829843106ca0d8c42089d9132a217457187bd162651f468482c702d605bc562809b002e1aa425f85ab110a248c649c66d1bae159230dc83d1092186c38e4bd18da64b1a2aaccf115c512ae7b4912080eb52343278ab717a2042ca4d92e50da60f4403a804514d62bbc9638ed715c612ac540843112ce348c68d81fd19e112ae8a68de880eb0f44a46864f156e2f44085949b00ea15542554bd189a22bba255c4ab15de3a9c57183ad16264202255cab70da62bbc2558ae316263a9c1d68efd044a2f4482b455580ea0f44a4d948d25c6193c55b86d30062155456293ff0d4a19ec0858c470dbe0364805407587a2526ca46864f156e1b4c0fe8eff294201d456293ff0aaa19ec0859155188d01d60c394a314a6526ca46864f156e2bac369811f142a27644ca8a6b29420ee456293ff0d4a19ec6d78075006a313459786df208a01242d78f291d9e06bc149828f0606324aa51ca530eba2baaa50d05702e6259a971c523026a01fc971549f8eba294aa4ecf5515c5526e369948d0c9e2bb455b847d15de4b1ca215499863248baa21c2612885525e0c9819b0dbd523655392bb0da6047c50a89d915de4b1c3698c0b0c8e184c5e792f704c206ec649547782024daaa35c00f227d4f5e21f84b2a5eb391455b52f383ce1b8a70cca9b15ae296470c8aaca4d301f467a8e06a453069c17b838f08953f4e1978fd31c6d412e67b8a989c734bcc51f4dc98f423fea09dc13b0759336e3078aca9803302c523466f90b219bc3194bd7814602843fb4a25951a117453c40d781ae026a4e7c6a9159d046e543836114e1010e08d8042892b523455e4317864a0c5c419431d840621cc25e42f38eea49a208bc2f3022e0a245214117822e292c1798a4d1b8e11b4352860f063a414c52b867f109a199c201815707f90c7624a831d0592294218ecdc708da045c1d7831c892b0b1c528431d949609dc1d6810b2002296208bc2f314820eec5128dc7075e0a24521846d092a007408b8bd7075a0c7413b449585e6371c1448a4308da12544e7924b02e6336c6008a5099b7355c52849cf85e6371c1448a43080647e42188a571096273c2ba8a50939f1e5c3388677139e1b3c2e983f50f222942600cd0901324f5a24ac2f3149a29643578dc885e729041dd8a251b8e0ebc10182f310e221cc52b8a531802296410e8a4305d210bc8fc8495229e292a24aca5914a614cc5278a510aea3f9c63d42e98966125417483f8892b4bd41ac42f3944a080c5208495180212ec25b82f306b2412c52c8c01043a290c9758a50980311b452c821d1485125651282032502290424a8c01002e11d408c84b7075a336c328864d1b0e052c084c1a70212007413b4cdb8406435c9144c0194ae080c4b689ed0bee1c0c37f864d0d461b1c71c8a491496296434286670cca2134424899b04c216340db8a02892b080c9408c01002e17dc37f85cb0ba6125450f87c728d5) (ReplayFast.packedGroup 6 0x26446c287970d521ad456194af00621a540f28f91109a1b940cb85d71b1a1f6c41a835514a220a45e44d8da48a22b4432483ba56e2d9457445b7a8a216da377c0f502a116de95b924515b20c5c5678ae918f214c44c894bd1b0a1fe43d28a110b6e42b45938695032621322dbd1e318f216dc35a8b2711461a54493945a8b6f32fc7da86e2899f1a9433f884d05ce183c32194970dbe3d0c4218667035e031c44b83e324cd0c5e3cb8d8510e61bbc2ff8f6b0b6e015418b86a315d2218c3ed92d110622d7c1a680311586133c55a864b0e064f7c10080170102173c6c646ef9b0a2a9441d8355062e1a8c5528ae910ce115c43187db10763614439879725a21bbca064f6b90e60d547b543179b0a0c5c41d8aa50bfe441c95b8ae9190216dc51b88730f2e439455a905f292652cc43184cf292952ce3cb81bf0d7e2194a4acac30fb600c44185493a56e49144c894b2a0bf36148728ab50c0e4fc241dd107108a20a495b8ae9190229442db8a371b0a21cca5e87970a62012c3c0883b06560d4c1a685c3052209a482f91791061417e17285d70bfa17dc71b8081002e1c6c0c381ab253520ee2db8a37256e2ba46408d8510e652f43cb883b106652dc2fe87db05fe0c9c4318865037e52b4a608a690792495a7b5c5ff1ed50c5e82f81fb1b0a16dc43994930bfe17dc5528057002e361418b803129722b0a18bc3550f2e0c5ca4a54b9a0f22ba26a3c68b1a8d524e6c2835515d221cc3cb92d110761f6c01890771585417e6c2835510e6417ca06c3cf0975417e22b8d8506aa2ba43cb88650fb64b442fb94aa8b6f361443985b7156a3d643cb8d8510e6080c35185b7156a1934574905f10c61f6c381864d10e617f42ff85f70f02361c4198353069a020400b81d32925417e3cb8d8510e6080c1aa8189128652aa2dbd05f0d4650345618ae9099f182434294bd10c6219c1308e5b0cca06dc2db84cf295950363518d8510e61e5c01886c90d8e2ba400b834d18d620ca82fc2031b0a21cc3cb8bb720be00c4a068353296e20cc1939422a81b2ba44c88d850dfe17f4040940d15b2061c3038daf231252ba82fcaa529722b0a742c33d09212756201905e903707ec439881b0bfa3582267c05b0d1621340c686690cce133c2db856513aa3a12a60c42301c621340ca8bdca97f065409954bd8f462b62a5dc5cf0b9219c2a5cc6850c12188c2768ad8a96f20cc6b587f6a95b2b643d2929c905352a45738ae5295a0ebc8838ae9105251dc1168101256e18dc56c94b589ba1c82414d2b7156a50348f3860710521a646d79189296752bc56c54b18ca2435aa57c7a514222c9a8c4c6c3231152b65288a6907722b92a55c47308ea005aa54ca3714a20f0c572525790e6486425b84b504020d4c04044b18962072c00e44b18962072c0bf4c218dba1b7c2c98c2098531f7c3fd925718513d864338261114606dc7b0504da3c64132123c06b0b3216442728e67048d529e2768767107a1c84607823b047a08d4721888f112e16642c9862b0a82039c02654a5a15a07ba5b2c7e716c9528e35f846110cd52863828843174e0dd4425549b840621cc0c4501b8836426238ac71520353fbe6238623165e3fbaa4cc1bb10cd523e0ee84908ee31dc4664547989361abc7c58ced1145171630180a30b8a0b4a4adc23512b638eaa11c20307a212eaa01ce9b1b954ffe2de830711454fce30486670cca1f3c0b0808f0ac94fc634c93eb81ca1892404c80710121db42f453e58d2e37666ec8c4ca09b41345935327832a4c9a593d06923c62c9a9e1c79d082e08f476c8b1699db118467653bb8fca117c432539d83d22eca9a2c6b5215a1b7a1d2c3a5212d4b8e1dc87691cce1c8471a82e721a149c61b280e10709256e41e884112b513966fc871f0e3a08d427252079fce4032900cf2909e545d691b939d01e905a6021816901ad458632686331d8e03d28aad24522e9229673788a48a9f01ac2a742fd908a0bf28a9c61924e1401e3829006a29b00a4a47511d876645823a6c31b2845060e9dd93b081f71d34903409b81f6026a0b7c16f013505a60b4809a82eb05d404d40f181e2026a07ac0f5013503ce079809a82f705ec04d40d381a6026a05dc0bb0135007e00f818282ff007c0bf4185803e061200ec01d02fd047600e811c9fff0ef47ff5051945e28c484c8a3c9f2b19ec8a94f358f6e037c56487af15da453c57a4b0580a62c1277fcacb158a2afc54f87dd22393b36531821d14f138764318fb12689375e0d2819d23052da606c909696970364085815095f72b5454c81e9147926d66058a9e92a705ac75b47598eb233223ebca4d0d52292a25ec4bd293212da06fc0df0f6e1ebc9f580df01ee1edc6eb8fe70f2e212c42484030fae414417ec2fd28311f5e3d78fe701be03dc3cb87b71096100c4248875079205c42c092f708ae12da17ecf2b05fa2a2a162d2a515ad05c606f8ad701ee3f9c3db92a527c2040c3968b4b0c6503e63478c0881ef1edc3d780df1bae3f9c3cb80f910ea03dc162933f15ea31cc9a386a308ae05c49d142c5858a2a1c53d87dd0eaa201443186d510910b168188a7114ca26d44b889f104eb31cc359885b1f2903de57680f7150103e63db8dd70f2e03e20b8c673079e06744a940f994da2bc48188a8281bf037c3db87af1fce375c5b482c50f2e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c779876d15ea30fc1958171027a1e3c772822705d60c7c0408f5d13c219cc3518be503b2347c0d4402395361f440118aad185232c457090930a124f861628f76a1272b8457a8ad71a1e2b2c0188b0d14e2212416293e1240e2ba2658caef0fa2008c6148af515e6330c63e8a9b15ea2b5c1628cb1161e29c2658c6930d2a1a3c26e8761155a28844d0890d147e18dc1e081e901b2126c099889b1126245c02884f119921b547944c2980461f445778af50f322b843d0879f0f2e2ab454d8c29196200c470cc72f09ba4b02658c2c5157a2bd454d8a2113422b2c24a884d0c46102c20f88971136425c45f89171f1a130c2794c2995ea1e6457087a10f3e1e5c5798ad7144226844f28509029a2f1c39a8a590e9600c411683bf06722b2c6d6884d083e0a3461482691f4a177c6da86ab1841008e3e88af515362bcc5778ad729162b8465887970f3e1e8470c8a71004604f46d694dc80472bd43d0879f15ae1db42f38a9b144226844f2825714b2424c0118a3f28720b146145439820218dc70dc4dd1c3538665798ad70a622bd451089a1076a106c70c822d07120e046a98c0701b20d9444d82c50d1e22cc076863326fb047c32c4e1995ea106c09e94d499631f4457a8a9b2872522c5708af315ae1f44577876d0a62386457a8d0f159600c49be948b15c22bcc56b87d115de1db42988e1904ae2bd46878acb006230fc19580571961522e3e88aef15ea14c43878a9b0f32522c7f184dd161a4f34538548b8f32330a7cac6ab1f2941ce38490ec8fa31f4443d948a8fa353645438a9b10f62bcc5778ad714e24ad408d84050fa22af41c18ae901b221647108ce515c218dc9fd84dd20e553766e18c64a0e71e5c66147d1950e2a6c202838301c21f445708e2115d11f4654d8a8715e639bc60c8aef144226844f28761278608d44ff84270d1a225c8019072884f109c3e854d990f65362a6dc84106c63fb431154d993562ba2a6bc88b1136231444284c31f193c6636e85df1e321992a6acdad109a2bd26f6c1a71bda15f406b54d38326065c09954d185ee069c04054cf8496095404089e10ce5533656286a915a1532e3428b92a99317e4a63c5070ac1408e8b187b713a61cbc81187928c6b04047f286350a0a43f2a62c6330c5e03fc58986e6a987232c0f654c183f63582a5ec78f0f2617342bf4da59b4a1fd2a5cc3f908f211dc00b54b3814a028436854af95de310456b54ad821e04345855497922a13ca137c26f0e415256546867f1531524e977809aa91b105494e547989ce1c82990d39f01ad2cde59b8e890ce619dc2e58016966f05e459b52bb814a4c827c2c4211f0a3b625e1cbc31e6f52345684bc3a8f22bbc5538a1513b21b4c326949302162f0c024949510c609844338f3703764aec6805495a7622baaa49ccef154d51e657583d114a6361ca468ad10406193498c815302aa415c535810b01b211b417483b90c86100c4208382a8b752ac00b8cfb04e637829bdcf4f14450b76402880d05ba0c1c44c53378d5e2a6a87cc0ed001243e2993c519098e246c091853ca62b1d5c7cd52b98a422a225abd46d16ae15d43d98677013205ea5cccb9921cf148c081844921cd2e6698a92b917314c5631b92b98a16381a353c5030e691766353867d0bb21b72037c07f0f9601ba933c68b113544ce3f09132a1c30c9c9bd505f8f323caa5ffcbff0c053ed651880e7155d3a1610e8a5c9b0b2b944e3c56715d120be30786bb021e190a1d2c6850749159e18b8a93256e159c3a5803119022b0ca518c952925159e2b38aa51b0a3ed456785ff062e2a4c95b8797108a271c41491071d0a3204a498461215a219424887db105d3a164e39107108a20a42b38aa51b0a3ed456785ff062e2a4c95b8797083e45dc4268ab50d1606543258ac309260cac41a87db10c61d0435185170ce2363c2ab49c79f6a2b3c18b8a931d0a0f044e38a369f6b0c5c5499151297a31e48cd8fc329593a16a288279062e2a4c8a892b7297a36143fc924519023a142308fb5295a28dc033805b083e078c99b4e85862e2a4c8a88991297a36143fc9315224e44ec59294ad11da42b47424fb587a609e47da8a69062e2a4c95b8c8122a2159c55294bd1b0a11843ea94ad1f862b3a826c69510993ed618b8a93256e32049229151132252f46c287f90836301c8b392e908c252b44518067264d271e2b38aa5062e2a4c6c283af076a29a43eac053089e17fc3288d690ac21354079895902a1159e57487d50a622b949cd831715264adc4c894bd0a42271c4218eb1202a505c7a18ad919da325c69f8b09018e2394440856709c2134a7a1c745061e1d0241dc46125711f562988ae527360c5c54992b7132236143fc85210c22184c80a924517f21d14574830f15b22d9467687a528f227ac59388a71a02107c449884d009a0f0482645bd83c606645e445b7879a3f9218bcae51e861f542de883b146e16dc18b8acf154a52f45748ad923c61ad4a5686951a923e444268a6914fe065c9808cbb15691f5695b85b727361f527a1c5b727362a9495b8ae916ca16dc9cd8317159e32fc5748ad9256e49144c894af0b6e2a946c6d0e110cd20ee95b85b727360c5c5678aa5248a264456c883b15d2363465f886721c252ba6c6c5b72736211418b8acf154a2b6457491e31076284495b924508fa) (ReplayFast.packedGroup 6 0x426455b430988220d841f491ab06123be266dc9c7108532c625a928d08a52c2e4ee8999161532763bb910899071ddc1aa8c65879e0aba614c6611c7e084c8d54b51a006210a4ffce690f422b6a4e3c2e524821b62428c08d02c51cf612086d90f3227649e34073943210441b0885101b20e0c1dd89e9076a27e402f805b010a021c02e808300e64a6c1c38235045a0ebc5e089ed0e7a28044d28961206221343cb89c70f321c4c50a884306aa27fc50286611c7e2cce4738f0893ff026401880f504e20a9a4b9c7991019214602f805b010a021c02e808300e64a6c39e8a01144240c4319863709ba25cc5a888510e3228243258e0e92e70eec4f48d3b13fa1d3c80a4073944201cc486ca0910a302b405888018d5e1b8a36ac0d9070e08b409e40738daa40c43cb873d1402281403983bb13d200c432689bf236e45d43194073a0621e5c03946d5a0621cf45008797190619fc50486d5100201ce39e8a0116a201cc11684dd0a121cc43a58e0e9003285405780b1077227b40a689fd0eda28843e8c7dd10151b5636a83b9076a0eec4f689f913d21ddc1aa8873284635aca5546d58e7a280465189fd01562d44039822d09ba142c2818731271227b429086d48e7b320c303836108221a148188797140a210c39e80e1070e08b43898a0d0062394439b473d86c2210c81880850106016c39e88c311ce058c05c91aa8e7b0d8442189a512c242ea36cc7131f951b563b9853c898b131474746b18a2e48822efd31b15d112f66158016892b3af452c431f86ee330216ec1791665076e2c3810d22a904465798aef0ec205c40118ad7162e1c74116811105ba179c2ef8495063e2b5c745836d155a137456b8abd097a196c0348ad7144227946e18f290dbe13c40ed8c9d1c5512f6565862f1eea193c351925d147d125657785e7155a061c03484dd045a26844f286d50d222af431b862f0326193c53890c9225e08d479480bb28d50b760338af315de1d8458b822d08fa28844f2880d100a0c1c16e81950dc6064c538823b067623ac35893fe85bb1d84402880d060e019c58b822d08fa28844d089e50dca1b740f281db15ee28fc0498b0911e20cec807823114e211041eb839b02023f6470f8abc82232bbc5798761162e08b438e802308fa2b5c51089e5022201ac2c285950b1e38349ed86e5101a2bdc0d98307012623c419d900f25c229c2088caf315de1d8438e8b17004611f456b8a211342279424a823b046a08f416e88971136179c2ef889300a212f455e855113fe390c31286d50c86044464e8e86897b179c55689a11442226c48b84dd0c3213c431b80d9097a364c51f44bd877604cc36c8f28892b2bbc5798b17045a05c4011831f94e2064e22092de82e32bbc57a81710f324f84577802302e22bd43cc8af30ec211f456b8a211342064c55685e7063e29c425e87052386403c61b82dc863f2bd457781710f322bcc3b08193063e1c7426e93cc863f1c140b8419395ea2bbc0b88ad700462bcc0c987050a621e6430c876108fa28844d089e523861c7426e890d147e31f442586950d260b8c31b889711360c7c06c8917078608c42788c351e5225cc57b86d511460cbc4064193804605c456b8af515de1e6453884bd0a6218645798761144226840c9823b092a296225ec4230d2a214224ac9a114421d843cc86190a62064c11e827908fa2794382871d092a163c70693db101a1ac49ff830724d9125613c85310c3211f451089a113ca226c16e891709e23ca43588c9d1b690c7e349889b05ba245c36a873c83271c7c392884910961c1c34a8693084234ba0b8caef15c205c40c9831f0f2e2f1c0188dad15962bd456b89a11b86336c65f86670f421e7c267870b0e1a3b2c78c431f83262b8457a817115de1e843cf8af315ae28844d089e5157a0b1418f8755097a00c4565849529aa425c3558623032e226c592891722661f4225ec7971c310c7e56b8aef02e22af4162802315ea064c3d0879f1442268436e86df10021fec0ec831f14e212f451f925f1136245c96087d18a6245b426384c10e8112f6011817115ea064c570879710ea01141eb92c109ba1cbc39a8031097a100ca6a431f95ae2af44d08a210a620c7c816847d140d0c7e0738625205a4a1a175c46f273215d4a2f419395e62b5c5568aef0bce1db4011887502e22bd417584dd0a822b843d0879f0f2e11f451089a1063e211c63286e50d4606cc0c9888b119a07ac025812b14b218ac55e85030a16370ca67813c863f05c457a8ae10f2e535409e831f058a213218fcaf502e22ba456b8aef15e62ab4a6a8ae1004621d41758ffd0bce1db426e85410f421e7c3cb8a211342140c2858c29147e1f4418f889114e235245924c29845a012c52c8fab04aa092c538808107762d444f0934b150d1f460118a3f009a09e418f947d26610c7e1eb9207087e3f92175cae115ea1e843cf879705d60c7c6d642eb95ae2bcc55685e70eda2b8457a847d1442268463286e503b206cc42684030326226c4458917119a07ac3e88abd0eda28844d089e50e5e1cd411682eb14b2012c2e1853f0b723f4a3e8cae1134218646a5872f0e6a012c52c82eb85423a420b8cad715ea05c46878aca82e32b841758171063f00c439742eb81be2ba20b8c87500462bcc5778ad71eee36b416285030a161424556876d295e)) (q (ReplayFast.packedGroup 6 0x30a4933408b816a40c41728411109a1664015807306c20eec8248d4316a23c1444d808b185105763a580b5005601cc208836113ba28ec0188ac702ba29543bb877b15ba2aa411e82351c621c144218c371c7e37f4599415d816a00c4563807308220d8411d83b715ba350c3d3877511f62aa4344884f0b2616340ae851f0d7a1f9c2df415d816a00c41b0841104762b745638073076e1e9c11b802b13ba08bc718888511ce3c240ae88810eea2aa4025874b1e7627ac585944106020a4247dc9dd005638c476746d990e617dc36c86d311f6028c05a802b061201cc2089031109a1e5c2cc82e500622b1c3458ae51df64c6c11d883706aa295247dc5ab016a00ac1848073082240c4426859905ca00c447d861916a226b4518868b1df6226c11d8c2896a302d481882e5082221342cc874b005601cc1b083bb1a863c1479080591c22271c92248fb816a40c41728411109a16640158073108a0d8482883bb2092350c4e28aaf1c223c8236cc5f710e602d411690310f2e35ac41883530fda174c6c282c30db21cdc04085071a511b662fb8873070e35ac39b83530a160b0c040438785861f12092c14b029e19446c340db8406004a061c355295612ec65881fb1ed6005c02b834a802717dc6b588391ada004a05ac36108220e1c014830900e640c442685990332036c3878efb06c210441c3884d033240c466682db1e7a0fb40db80bf016a1a149518163118623ec0618af308ba0492061c36108220e1c426819920620b6c1f680bf1e7a06dc05a868502c62304951868f0c320b5406d86d9199a01cc422836d0772306408b8777018628cc51b9051145643ec92891c1002d030e22b8b5129362a6c4de80c296a31a3c56b89cd01873ac479d40b586c210441c3903105b60fb405f81571e7a06dc22b80db109a06643cb86d901b23334422836d01860ee460c83bb022e03b445788bf02c6196c5b380b5145e2a2ca4d83aa90a321cca1140b58eee0f7c398872f0496140c06b8959008628cc51b8a2b263621cc05a40c386c210441c3903105b60fb405f8f3d109a06646668af31572117406180ed116223e4092c059078d030e36c90310f2e036c65183611e7a2bcc22e8a9708c610441c382db07da02fc0ab81b70186036466683af00e6047c1db805714aa320c3bb824b0e5e0d2c28188430e1a1c2c58580d70b56010c00b40c381b60d842088387109a066481885990f2e0364666830900e61874061812505b63cf41f681b70cc2058c46188bf116624c4076869b023e0eec3698ab9158e00c476e8bc70cb1049638781990b3200a477d40db86c210441c3884d033240c42cc8029199a01cc06d861d0186214407683bb024a27745798add1cd227fc1f48e1116a2196c74a4b5198f23c124ffc88b118a055c3308f0502c62b1c36981ab0ce63fac367485188222134818859900e60d8445788b5117e222c73482db1e7a2b841f684650cc2058a06dc36108220e1c4268199206216640148ccd00e6210c42883bb01b6277456e90031a0d21461b08843206210441c3884d03321664014830900e621444e88ae11df60b6c79e83ed017e1c3438588871112231445a88e919b642640764851882221340cc90310b3200a403983611cd238ec445889f118a22d447490f91e121a1442846d986c210441c38029199a0c240398aeb13b240c442683bb0b32066436c8adb13fe222c44f8897116a23a487c861d01c22d4236cc3090822333457583bb1472306454a8361070e211442683df06da415c06c83af0db2345455b82030c3a2e745c18d64973b10441848d2f20621e5c018872f154e4d246198c0a8db318cc327864d258e2f0a184c07308220d84818884d20ca16645ce86191b261a2c1848ccd070e00a4592888b113e22d447490f90776277457990391e76266a184cd9308221fe4832884d20621664039868b0056227c474830902be198446c888b116a2e7430c879906c20db41ef88430db209e450593430512279424a8ae10ede3b441c184cd098a036487c8b01195e2ab26c9cb9d0c32104442690310b324194039836d1b5a364c0158db504f20ee41448f530da63c126dacdad1b2640c43cc8411109a419470c4dad87be0db43fc90310f2e1e64208884d173a18642cc906500e60d844cc8ac715ba4d0c0a680310e621b541168edd070e0664445889f1e0a22d447486d326fa43e25cec0731b6a26643fc8ab91cca22dc45f902d15e62e74208884d20620d845058dad070e187407088511086336c1f44db5973a1fe4818879920ca10444268d931b6a2af45058e199b5a063c8d583090426420c4734dad805640c43cc8411109a1664832807306c2222c44f89c7118a2364474884304820c240668dac9b6b364c01590310f321044426859920ca01cc1b0902d1cca227c45f88b711b20c244288383077209040048dad8426503a428d02d0822213481883610c3a03844218163036e21426c9c411109a40c42cc906500e60d846668387077600a40cc888b113e226c46288b511d243e430e80e11086214466d89e52175336e2318465017251ba428d44117ce214405c4b9d88221fe442690310b32419403983610cb642643458b9d157a26044e2888b113e226c45a88e9141630a46668387077643e2614c411109a1a2c818859900e60d846148cda9a773be4a204d2f958a) (q (ReplayFast.packedGroup 6 0x470a06fc80719ce51ca066d0a70dbd030e98d92d0816b2a1c0038a70813304bc0d78132812f0bac04b85750af647e416e8016812f44044d4408b81be00c45e3408981121a2c344889e81132134424841f0f46227a039c34f010101665d68080800f0164579800708220d8424a8383016a29647258bc100560c2403990311f8e2132003c05915e60db413c8089000e025c95a8300800f022413c8059016a00ac039841106c22b5c5b39031109a0b942cc888b138e2314421808b000e002410993be812f0c2402c8aef06aa022457980b500e60d844398097077628fca4d94ab08ae036ca208be70062084c16c8acb02be026204bc30900b22bbc57980b5045a10441b08383027a030c57088fb0612016457780c315c21ddc20880b5045a2bcc1b08383027a2ab406c887306aa022413c802b00e6080c1ed949b01b60a9c22b80972882074410982d9029e090432688d9157a4f248b8889e8187016420880b506122bbc1b08383019a02fc4398355011201cc11e82350132030c51f949b01b652aa061c36100e602d402c830915de022411a84110706033405f823d013208b4579813d06aa047c061413d81b20d547b5877b0f2e285c51f80e7157a2c04325813c819b10441b0838301b20224184805915de2bcc05a807307d246ac22b821305b2526c51f87a701ce2af404c80cd1ed62c043258797027b2b848f691da819b115ca4d8355045a030e02b8c64813309e44f2802b0e9600c43bb877b15962b84556887d1c6230dc58d408d8c96435a044c30900b22bbc579841106c20db44268f91031e3d4c56b83e907764ad422b949b147d016602c8279013240b404640598112104402c884d06da371c01c815d0b7d0266044841100b221348188797016a0d841ef8279011a1a540c78f530d160fa48d583bb076a2a341098a2b151626f4547864d018604f49cb408d80b240c4208884d0b3202d4172802b00e60d8444589c7118a210c045846508ba26f41178007001243ca045c411109a02d4a208be70426022a044c059206210444268599016a0b94015830900e60d8454b845d28822f9c109818f113e251c044884301171984003408985ca43c202cc309000a022c05a802b00e61044818884d05ca166404480592882084c7819031082221342cc80b505ca00ac039889b13ba0d844e38c29000e210a02cc0b5005640c4208884d0b320b94039808b000a022444588fd116a047c23e836100b2271c1e383831086187440b408986122bac208884506c20db41ef81870d2a063c7a98ad307d20ebc439820308ae4de2002c08b016a08b4184841106c20db4818884d0f2e0b942cc8099000a1a54345818f1ea605741f491ab075e045c22b821306aa21444e68abf00620abc50b8049154250bc0618acd04821cdc46c84dd123242a2002d031082221342cc80b505ca00ac03983611116227c46288e9031200e413c89c71086001411780070012084c1f383ed08ca058a003c0b520620b94208884d0b3201cc015889f11d2222c46283611e1203340b1808d036e34ea002c0050112001c4e68b6728fd062605a802b20621044426859905ca01cc44588c5112e0264045836106da1b4c439820302ba271c1808843022e062422b944117ce084c06686611e0a058c0448e42813340c4208884d0b32022c05a802b061201cc1b089d9141608bc04c851f0c3240b44e392e51085147e1848ad1158a27648188411109a166405a82e50f2e00ac0398361156e3c14326818f2356084c0618adb027b1b5431940c385ca00ac3898f09108623a43098611111102661848a0b13b208bc8188411109a166405a82e5005601cc1b08d491136225c46b8099046a1cf204ccac50f2e08b409e8ada81170c24208836101162bac4ec8a39141608bc1dd90490a3d022e208808b018600e413c80990d7a2d9c4e6822e8d7b1044422884d0756186435e8a308133022c0618039082221348188797016a08b432d803101321cdc26e88e70db23b6c47dc0571905026632d80c30822022c4269031016a0264953871b0db2239e3478bdf14651b662088a2f0d7b0eec28fc7a70a3d026630c808b20621e5c208884d1b0a026406180390062196c1aa8599016a0b94015822d00e60d841e782a704e202ec28f89ad146628d46a482350e26226c7d788848a3f40c4208884d0b3202d4172802b061201cc1b083bb1a86222c44f8f051df6231447482351e1235140b140c3811640c4208884d0b3202d41728797005608b403983611b7e2b4c0188e8d1a922ae444f88e9018629544e3835510860f3c15782a700ae09c476d8add15ca08d404c8f09017627fa061c36d04f20a22045c0b5061201cc20883610116147c0618a3b045a08ec56e8f11076e1e9c6a186bd1f4e213c3448ac715ca1ebc09e46bd847608dc4ee86d300563b3c7188f051df6213a061c51f01161b64422836d07be295443983cf0185147e04586d9082221141ef884d02ba147c2dfcf530601147e439836d075e030c08b430186c201cc05a802b082221348188599138e210c172889f11d21b4c1c1861d1e0a08bc33080071e11057605a903105ca1044426859900560c24039830081171b4c05a802b061201cc208815d206221342cc82e501160c065e083b91ea63bea045c08b135a08bc0188a30845f02d481882e5082221342cc802b00e6) (ReplayFast.packedGroup 6 0x39324d4c03b1bf12296002803b1149269601d80051d01267e01d80051e7525ce002803b1c2125860028f04928300ec0028dda927b00ec4cf492180763cca48cc03b000a3c52007c03b001d221e01d8886910300ec44048858076221243fc03b10fd243601d80051611229e01d8005114d228e002803b114523ee01d800517d1227601d80051139024e01d80050125222e002888a913f001444f406d800a01b244dc0051135239e0028b24912f001444b4889800a27aa43ec03b10f921be527853314a5214699b8a8e8e73001401d8eb10d7241dc13094a317d2249476b87050d721a1439c85252526159433248178ebe2fe2400c5d30da10bf617e88488e7b4d7c7198a4e8db319449ec46d59242472a088cae10e0a044235eced714ed1ac61ea8b6c8cc703cc1ca45bf862a24f22c6c03b04c232fc9d344f9800a2e5c27c456787f20c5425944f9a07e478224ac20329610dfe11692de86031db4620418d84ae277c3bb8257087e2d1a01fc7c31ab900f6002867f1a1e2134332866705ce16340c68efa807700ec01f89e5007a27343578646807b277401d803f007a27041809221138900f601e803b007e1d6c3a2883d192d0c064ee803d007e3e8c67089d085bb278406b426785920b040ba816b0ae60202121c0a3297107469a0884882631e6456640db8d2e372a061c005004e37440284005800a2862058c84b181a2192057c5f7002d02b631b850b1fbe0e62055c35507b6284a045c3fb010f05bc04040858d0a3132041cb3d23e5017e326922d01fe48da002c131000a27e405789f10162459c20289f5092a28748f582dc80bb0bbc01b400585ba001405789f1016202ac056805d13d2036c09980d901ce2c04500405d800a022c4f680db00b7080c1e786510ef235340298d651d560464a648081034e409c00b85f31b7a1552002c05d00be020c042808700b64a6c51082431412001405789f108da27d40038a1d10e2115c04589ed079e1d3c5b78a1506aa030c3e38baf16e635c2061c08b13da3dac612400580ba017c0418085010e016c94d808b13da0f3c05789f101862874133800510e62852061cbf706022852002c05d00be020c042808700b64a6c04589ed04ce001450a89f506aa12d425d840323f207ec42585fd0f2e030c2b340af811627b41e581d1015e0b720e8c1d105bb2824121cdf10d5e28820e8c9e9011627b405880ab015a07445068ee701b204ca0e8c9e9011627b41e580b1015602b409980d9072a02c43a7808b13da0f2c20181d1142a090c16e431787962cea058ca2101622432180c7551e190b6612b819284cf1d8416c40db93fa1d6c61240b1875e036c4f483bb078227c44fc80b1048628543aa8b8d1429090e058808b13da090c5108a1d04ce0bae439835510ca115c5f89257096a07ec201931b10960c5c148c7771789099e439808b13da28841218a1d06aa02c4432845724ae12d42fe8403179620da058c08b13da1f6c0588a151a2627f43ad808b13da02c450a87db1a263092121c87306aa110461c8201175e501a06dc0db026328543aa829081b70ebc05789f1076a27e404589ed010e0214041805f00b601741aa887329360c7422b846d2956100c51089f501b60d843bb8031253628143828de907d2198c43340af811627b498c80af048628348ea874b184902be04589ed263204c406c8a010c0e099c31384dd015e1dec50a8291971a02c63ee8a20815f017402f8083010a021c02d808b13da19440298291253602bc05887d50ac228542fc880d05b21e5c7038a1c85231de4a64825724261cda133c08b13da1d2c3ea8755142904c6500808b13da021c042808300be016c02e8ee72536090c098936a848728044fe876709da383a098c253049219440298c1f02a2020408589590bf213e435885588117288405680b101162004504408b9432022c1e189e90eba0efc4fc8c250ca2080c09890d7142904c65108a190eba3c32045c08b13f216fc1758a1d144228643ae9167081627d424a89f1026202b4057849108ae284405582910e7e34fc5ab8a048117090c4f48a190eba3a84116830101b240d45108a190eba02bc055829102621cfc12189e91a7e28141808c25142209e44f88fb901ce022c5004243944228642df875d0486219c35180ad015e12444fc86af04ce2822121c0af015628643ae8a210b7e0bac50e829102621cfc1328ea1045a115c430824313f20f4464283ac826328643ae8a210b7e0bac50e8ea1045a218c3518c43141204c44f4824313f2099e4398bb71849090e8b38495080646444f8413180ba017c50c875d144216fc1758a1d16c2218c05780ab0522099c75087f9134a02b44b08301026202f431f887f0e82234c4a087050f52090c1bf884a8b7f288450c875d1e1a2852175c5bf13e20bac0558a190eba3a8411680ad07260e641e680d9026627a22dfca190eba09e41b68fb90f8216fc43789f91892459a2dfca2104f22dc450491e523de27d228fc0e717b9125620d9166882313ec317434f9e72096a180c0ab015a0f0c09942eb8806110416ed16713f10b6605780b112e508be8b187b70e5e082c2cf8e0683a3100c05780b122ce27e42208973143906264328863037e1b040c48b0920ee28120c4d0771391058e87a833a82bb212c5a6861b082a104c83992fe829f256406b413d8e0a)))) (q (q (ReplayFast.packedGroup 6 0x161c9568cf11eaa1e5c0c38eff1e461afc5538ad1299a2b6c7148bcf23b62d3426e84e1046a08f431b88971136036443f89dd06ca2fc22c3ccf102e62cda252ca6b10ba1e5c6534499812e25945fb86f5093229947518ca114c512665fb8965120a025c37a87d7094a26545538ad1147253345408ac5170a31e41dd85871c520d844b991dd09322b6a252c097094a1c3c79044a592ca379c782809717ee241437a87d708fa31ec44c828900ae1df435f8797094a217244ccca914f51f5e5698aeb19522b1a37ac097120a3c144b28bf708fa1f5c7aa8cf110ba061c3cb86f515a62bac9b78aa88deb226437a8ca714d5226653a8a81113229ea37acf2306c21bd45538ad114722b6c6a28c79077643748ed91dd114613ac44b46f58dea0eec5198a2d11331f7418046f590b6282c79186f51ca62a845668805100e03ec2f188988deb216c6a2903d114623ac7fd86f502c531ee55f8a9f14c629e42f387dd1416218c5b786b50d66118c451940b101623ac0b147d7804a2dcc5fb8c7a8d7f2fdc4b28de7012e3c14653877d120a015c3eb84a50d7e061c6784b39858249fa252c4430952129459c4ca794ca297c75183008d7f196c79192050fba36d463988050d7e3d247a885e3114603ec44b47d78cb631cc7a48c6f0fad025e48280571e1a379c4b28bf700623c0c088879710ba025c22184a9094a2ce499849059e0a25945fb8f371e322b5c5568ca700ee1374565863701fe2c4c04b890527f53c6678c8f2198e625946e192ab00623c0a78cc965228a3c562ed8c729e2306ec4564c7b8aea31ea24ccde717ee1edc7818f550f06111424c84a516e6142c7a6820b04960a642b9863701ea162c1d64f0d92ca2b5c556807715953c165fb874b1e061d8a09bc0ff026d3c0e3db872f1df7142c7434ef99d4641da777c83f06c60d94390800f227d3b6e1dc8eda826f0f6c09b433f867e3b9644f88f09dbb22ec4534edb84760e120e5c1c30396054a768c41b07123b6406c91ed0e413b3e02983d30bde005c1398ebd00b11bbe08c8b048bdf014c1e985ef010202cc27d8ebd04e225643774ebd85560bc415645ef8a0a17bc2b041c99b7a337c36781c902a535961e98d64978333b48bb86071742301c5a88b0d08be2f023eac77b0fa934a654683d7151a080c55792811d7a2a7c2768d170c4e0364092810b0232190c00b86a30bee34a275ec49515193aa64b28ac29d434b442fb85fd2982005a74ac39507263bd41ff8243020e067c00e817f01e53a463f1890c9d1f229c46f826c9d0f2dcc7aa4e819c4e142c04f4e65833252fa33ac6a30cea370a72fc06d1239380e0ea8e029c5738ac2b2447ba02211ea726c249216d391e04d86329c872c6c4864e3f9f662c4a71ac441206538ce3e394549c5723944864e1f82020f6412b83969c3344ec6144dad8a1636b2708c7771c1f0f2c8ea49f793ee4b826fec10d111137e61388de09be317f42d44ded82063cb404049879146261a6f5d2290e69376e8888a709ba3193c31c4dcd9eaa2b0a6e5c5a70e5a4b826dfca63220a29e26dac7dd21ea201a5f7c0a5079e52ac5f7403f84ae0f2c01f90fe9b5b1f0c39b4d998492207a6c9c19b12c135c638f8ad89a77028423c92609a5f36144244d2d82f202847de83fb24c237b422a4d2395e64a245704d0782f20fec7de85751d6e37b40404d018fc2494a679c17b0ced336e17b824d079a198a658c66d0cd22774340889a969309445a44c8f893645dc44b4c659dea1e3a625c885114d0e361c7838d055d311644388c4988321fc44b4c3989da2d3c38e82e5164930d66cc8ac09867228c44b415d8082020206fd1f909690016002815c807700ec00280de8113001404449c7800a271a614c0051df5076e00281da884f001401d8426984b001401d94da984300ec00294d6983f00ec00294a6848f00ec0028246981b001494b43a5807600141d24bf1800a00ec7b04be980760014a564be7807600146104bdf800a00ec7f74bcb807600148994bc1800a00ec69142758076001413a4bb7800a4b8a272c005007613925cec00500764ffa456c03b000a22b2593c00500762c9a2a7c0050a9d0e2e01d838a971b00ec0028c4a96ef00145bb43dd800a0f725c1c00500763b3a2f0c03b000a17825b6c00500764c0a4ddc03b000a26ea5b3c03b000a45325abc005007633ca5a8c00500764ba25a3c0050076323a5a1c03b000a3fb259dc00500765222599c005278900660028018856300ec00282b0964b001497f4b1b8076512a49fc03b000a24fa58ac00500763bba585c03b28c12c260028e6494430014a224a1d807630d21d8c03b000a0ec250cc03b1bd522660028898942b001471a4a13800a49aa508c03b000a3dfa506c03b000a428a504c03b1a592816002803b1cbd1546002803b0aa1280e0028b429157001401d88aa884b0014212478b800a1e2a500c0050076391a483c03b000a241a4ffc03b1889097e01d800504bd27f6002803b28a527e6002803b1a0127d6002803b241927c6002803b1d5127be002803b1e8927b600291e093d700ec8e849e9800a00ec58a49e5807600146e649dd807638fa4ecc00514052746002803b1fe1273601d90d892bb00ec002895c92f7001401d897a89eb00ec27a49c9800a3e2a4e2c00513dd270601d8e1e937b00ec72149ad800a) (ReplayFast.packedGroup 6 0x33bc1308f109f672b1c1dd8a310772292c1da8a8d000e29e4236949b158a1d547d98a9f0a422b2c81c87dd18e621945fc87470d861c341868e8e9f672b1c1da8a8d0772292c1dd8a310312001c53c846d29362b143aa864d00b63c3c5608faf8f320dee38f837b10953e9e2998aca8d9b1f745624189955e3e9c56383b5151a0ee452583bb14623ebc5628985000e4a84832905b06fa29e4473846d0eaa3ecc425879915962b0463987dd0312016c8f486cc9f672b1c3aa8403108e41541958ffb15953ebea4d846d1f57001c53c431d86aa0c727d3caaf108a0eac1bec84d06fa311a7c5d11b25153dfe74d8d929eeb2b1c3aa89850fba212440285911b253d860cb84249e1f1c1459dced3158121f65b0887d0e86084444090b48e332abc07087dd10fa1d0c640871893272894565471984223a3a29ac3df0323064429a471391d60cf20c8cac7076a29e41b08405070611f45658a250d86122c24693350322273405f8f0e8a6b29e471e8aca895b129c256839a899b212c1728985112e247c3038535099a1c64389862710860854060899310fd14d61728c28899b261442582e50e3630a207ccaaf0d3208b407c8fb51462030c31387a7158a137459d85351582212c54f87970eea1cda07cc11f155e1a6434b898510963dd41728627098e0de407088b901f243145c184cd1ec23b5a7bac6990d2e1864310838306c60d9442582e5098e225c45c887f09823ca47b0c645037a044a1bbd02d130a181c62693e5188e226c1bb8843098a3d7638688849ea71d3c5604b3f8d2e31342cb8b3e9e4b3c9430380db130a126c44b8acb277633b46d788a29e4b1a6481f907099cf3acc6734ea58c4e3eb40754e5f97424f946194e5d87b603c40a54d379576301c5454cbb8d463dd46e14a0f8f261e3c80885cd141d074e0e99062996718bc3198505239a0202634d3451cfa22b22c6d3450b1930ee056862d0e6911ae049846a97bb04a44fc4b5f8e0a2eec7a18e8e85471a2415149218c6618bc07f850b2715235e65f86dd10922134490859313d923262858c3a845308a4a3a40018016000472f461d8b2e30a2263c4c70d121a144c088e6898f2614557869711cd0916563802714962abc34c8697130a1e5c42387a10f3209144738ac111ba0dd42638a6304ae1cd426e860d9dce036465d44c78eaa0e0476c8363227209b43a14245955e1a644c286970f42226c46b8799158e009c12289c704820d8c9ad861d10850dd63fe8bcb0363122c0d8849281f32abc34c8697130a210c4e3884a81872b1c55780e70c4e0eec31286990d2e03e44c2906511ce23241ba8c67223a269c41f84df0982131c0619036898f2b1c3b787410fba31a21bacac7155e039c3128699130a1a5c832889b11ae189c1ba800d09ce130426382410ede32cc565437581ce189434c86970776419444d891711ae239c464889706ea0e0c3d3821510fd0dd607383bb0c4a1a6434b80f90c4e106c1ba88430e2a085c30684f2934f0eec0738c6723520e241b1887f0842225a29acaaf01ce2b1c1dd80990c4a189c26f869901f245c44c28b5f0a6a20fc10b89a707061084473889b1192235c306c24117ba3a949194535955e1a6407c8ac707762614421821506ea0d9443f8b33109502664c28aaf158e039c5af8ac107762104305860d1a860e1404c8ac51a6e13a429a8b830eee292a29ac22d09ba49dc39b4099955e039c56383bb10820e1487784211a861834305883d130a1db482d8d3711ce226c44282110e8a1d0c29a8099179534de55780e71977345c3134b5f89da189c65d8699183d26ce6ab931b10622d7c2a380810ade1752187cb530666107422f88990925009e1df8d370ede0ce401389b31ea2397424590670922211c4738c531992232449485b30bd20c3c8568c689cbb0efc19c8f510ede26cc0138d371cba3c947d28c5311ce211c4648493036207b47a9892909ea16c41868e0d0bd13d4e1df83391ea239744318c689ea3107c85c4e5d8ede0efc4d98339004e39742308c6893671e7c4d94027804e00ac1494e5d86221f7c451828b112d0c3e19c876f03da39741878e0c9cbb1fec2d9884b1146107444b4e0d87863972355c203079a10ac23684b710e60ba22f2ce5510c61f9c4b9886686130c244f78a628bb301ac2ec8e0d0f36179433e880d0dba1b9418386ab03d20cec7a4c09311e13d162f79415002d3cf68f98f549e770f242fe85f72956495a79cc355259d20962598825096d3cde3a7913b211e2d32799c1e70dbd3cb61b281609e43528c6af88a29e33138c5ab4923910a248a786c6b90e0a27448ef8c8122ba19942928e2a9b930cdc6e44e13858e384a782c1f90232054a781c6b91742310433388c102c1397e72f84f29dff1aa4433826118f2199c0db88ac9c53055c92549d5909a2754333418b817e062c0b04de781ce0e92654c2e71851240e20a89728347068c10645c59206168c2e24ca782ea0fea63dc4ef0d063132620d4a304c2243244cc89903d92fc65d88904966f23ec49749059146427244cc89d11991f5e2f4879180da24ba37ac22504ed135e26b872e8963068425846bf81c203a462045879d721e42252d1690ff6303a04bc097094a2c4c081919c894b467c04b4499a7a62a8204bc96517ee025c24c84310b0e1f5c5fb89651e0a025c24c8431094a)) (q (ReplayFast.packedGroup 6 0x2b1c3b98005079226141c98bed072e4b842018a7901b21614425884d02661e5c36d86d71c6e2b2c26e886710c63d8c50287351581057608783c902ba0e4c97084030a0a212c3cb8abf07922fb453c8f9125c216144c28acb1b861cd42f28ac082bb057488592190a0a18da0aec10f157e0e3c0ae92ef04a216145608acb15863a9c5658abf130a342453c8f911b8617920aec38f023e043c1e48db1013605744fb825905e60624a55813d245e488c05091bd075906262948ba282bb13ec087811f04ba0bc4561813d0a52346209ec3c9295612cc10381c501421bd41d6410f879236c4525813d1fca442c1c98a3101b208b408792ef13ee026c7e88ac11dea05740978411153d04be563876907920014097415d958e1da41e480050c962a7c097cac3009648c4132812f02160eb4a5585790f25043e1168a310da611f40028ac7130a16140ae864b021e2a7c02585c3025e534c09982df035e07bc44588cc82bb0f246d88b81044e2b0c03f815d26b218ba09ec3c9149604f490c84031462062406c842b14f20a744f18a9e853b161408786d30c3200144c2804b026607647718ac51de221340ca8960821f1b4c30c847d000a192c54f804b026604bc087884d032a1a6c59481ee831328c42c286d30c320f240028ac7130a0e5c11686330c962a7c02585c3109621341708e6512c104f690c82030202193463b86390a0a361a002cac7031204f40028aaf053a292c1e18176853b0624617813d000a2abc3068a8d013e2e3c5c083af04920a725c7cb8f158a062409e8005155e183454686d3075e2b1c4c2864b153e1db404f8585185e212442584031b260b8c1c98257169a2b02617cb8f158a062409e8005155e18345468799185d2e3e0c4813d000a2abc3068a8d075e2b1c4398acb0c3e28c41e18a4b1e760d5404f82eb106e1ecc5614635813e3cec30f88731dc61be40fd8635092e2e04138811d07592e065c78e468c6b027c1aa84b5295601044a1461f8406193477192190739183656383c102ef4c6451840058c320624563861f000a2b040bb83c31496183456184dd1c4d05de51886191a2e18d454f861f027a080c0c4817714f226145658daf2312131c56288731e7626de22686fe8c6b04f430f817714f218644c28d17159636bc8c48495158a131e42d88a31611001630f817714f204f40c48ac7098e0f0c31a8ac51e762b2c3a78a4b06aa04f4439817714f206241b683af130a0bac6898837153e1e5c5fe800485d71f6c175463586da2b1c4c287610f3231f434b8004898f187c0bb8a790c3204f40c48ac7130a28c42638a4b0ed22b2c31a8ac50f32216c584861b1b5e4624451463588fa21cc69444c79462187c23e817714f218640c4836d04f201141e28d17153e23e42768c4d1f5a3954263461f908a05dc53c8619027a06241b683af158e261454683bf0782292c5188d170c3e2b047928ac50faa2a7c2768767189a3eb434b90730e0a30e230fc2571dce0d7c06c81c39ca21cd20bbc619027a06241d781c302ee2b0412b839701b2345c31384dd1d5a2b0a0bbc189027a070c1ef836d075e2b1c4c2817714620f04546842b08da187c56288731701187e382874f25261e6463e8ba710961a64171842482ef047c0c4813d038609e430c86d3075e2b1c4c28d170c3e2a347928ac50faa2a7c2768767189a3eb434b849b11ce05da30fcac7031204f40e18045040610ac54f82bb09da4fb456241c3958e292c1e183bf14621aac546413d83122b1c55f813d14960f0c1df81c307422abc5658dc328850e865608a8d14622afc4c29301073a29e490c85851596370c65f8e551a8a09844a041c3958e04f452583bf151a0f0c5188abf0312070c2019219217a2324557433b94961d7456341c383122b1c09e8a4b078628c455f83af108a0e542db80d922a62aba09ec18903862b0412b813d108a0eac4db41c3958e1d3c09e8845075621243cc87a30f4a2afc09e8aaf158e21141d58189075e2614426840303861c442768acb23c632049a28bf128ae2c9a0e1c6230c56036484a861e827b18d454f818904f22afc563898503862b143b683a114620f0409e8a8d14f2027c7c88ef10b0a227c478833b185f2b0447ece8115850cee2f387991faa30fc183833a874306241d78e1f1fca2b0420187991095070e0c48ac70c6a2a7c7088ac10ece1c140e18a8d078228c4080912d045a30bc39041c3838611f40c48e11158218d454f8ac7157e1d9c1d78705186e09e41b68985023e4c047f283c514f2100c47e8f9110961e9444541c3875e062431a8a9f158e3844560876715963d1453c842b08da0e8458881c3040d18d60c48ac71b8228c41e08a8d062e2b0431a8ac515961d3c7a28a79085611b41fd8fb396d60e827a2cabf158e2614787cf911caa33e66a2878b8e0a32045934635958e06246e08a3107822a3404f8585062e2b0455f85310c3226143fc863514f202743cc8c7d0d2a3bc4425889b0806245c4ef822d19f118d60c483af027a28c43278634827b06241d78ac707822a346858bed158208b409e4189958e298c1da83b90776292c51881891f662afc5468a63158e3ee4298864f026e1bbc7a28ac51d9e1de45608f0f0f32476c8e1823d0f153b3e32781370dde3b3a7a2c64f0ef63d12377c1f70ddd3ee655f8a9f000e2b2c6e18ba518f2) (q (ReplayFast.packedGroup 6 0x1e8436989851462022c20191f9109a026455790491082030a04cc6190a16258439a822d0721022e563810f14c605745628ac30f322b0414e849d0f3e1e844c28a3101162abc7da80c3013240b430590ef00da211c48e84f30c55022e0878d0906760c2428194bd0582022a19dc50b061318dc7a783fa85d71d54563429d958a26141848a78852321c442a82678f2e07bc564826704021792133c79703de2b24438815d158a2b1c03987db0dfe175c4028f3f013907be0ae8ac500e61f6c0878a6308fa1b4c42490651096108c175415d80e6057440881ef05860a720f7c6a3159631ac039415d83de057454f85ff10e650dc5fb8ac91ed6292c0398267011a43940fd880084cf28c40878a631f6a2b1c557810f14c60ee403987db130a345c5b08c4712de1a5c34c810d1706269a0f7c15d153e3dac19d415d82ba2b043828ac70ece45e4039415d82ba2b0a0e2c3550521057643980730fb6043c5318b5d26362b2456581fb10c61a8c0038a7910361bfa039c10f14c605740398ac503de2b2422681c515861ebc0038a791a120fe4133878c892f17fc3ba8830838b2b0c0878a6303de2b240ae8073158a2b042bc800714f21134439849707f2160c16382c10bee17f40e24583906220dc1aa8780892f043c531815d00e62b140f78ac9092e15e454f844d1cd221cc36989850f2e355c4258849040212e41aa8a4b047641ac73c8d928af3125c2268073158a07bc564800502ba043c53186d3130a344c525823b000e29e4561906b1cd215e43cb8f010e3e399c424883f0e2a364a2bccd0907f2492c2aac0870f19125e0398ac5158e1d9c3b48a9f1a26292a226c1ef159201cc562810f14c611342fe91f91f551136201844d0f2e07bc4258ac8889b100c0398ac503de2b240028873021e298c3698985106220dc3a58355094e292c565884d000e29e437f91f910961a8c2c2844d158208ec73490d10712354c390862112c11136433874b130a1dd454f89b519de3dc45e78521107a184c0dd88890e8907be0f78f3f158107be2268073158a21cc0f7444d80e62b144398ac7021e298c201843116e629e42fe87c7106e0d546f28a4a80e72b0c0398965159101ce0878a63130a2b0c565830914f211348328072889b00140c38423109a212c81681990f2e1e645578389158208b439a910f1fc101ce561807302ba043c4c2830914f236e422687970f1a1e3c24b80f9109a100c133c3fb010f0b1c1608267002e15bc8bd808681f326143cf889711b622a44738005021e298c369884712c218642bc82610d46181c06180f914620e04938855506c621fc089891b153d15e623e8d391219125e16382c10356005c2b7917b010e4d2a226c47d0da6212c42487dd05d72b1c4c2886310ca113447382eb1252024487a8808889b1a5c7ba42eb837e225c47388a311da13d4927920f02c501ce087807315922b2c4c2830905d629e219fc5a51bed026604c80c285d72b1c56585d70fba1d54402879715861e343c785c10b3a0b042c191f9038b020400b816b249501ce43885d70ff20574087807315963b342188f3f0af20cfc25c8ac304024854040407382ba0f3c0e2887116e6287c25a820100e507162d2859d0f1a2b0a0aec10f14c6113456481c502ba2b142fb849f1f550576565844d02b907162268acb038a2b140aecac9021e2614184815c838b113456481c5021e4b443cb82ea889b11345658497206517965898ac2892f21c422b8497170e1bfa226c44d295515e62d2885e893f11bc785444d90e217c45b98858838b2b2c0e2844d158a127622b8b6e889b0c640878a630bee20b441380171d9211c47d58ac8867f0cac5638ac5013a1f42175c46d290d071622b81c505771a8c4338aca83df490c42f41c5893a127c37f415d88da29e2087cacb021e2b140e28f3b02ba0d5417592d1067e0aec100829c82bb0714002844d021e2b1479d86d3149604bc0ae8aaf146201542bc8ac11a2e45746d792a110d22a7c3ba81ef0bca189c26e88fd9d6a2b0a2f2c0d90246442c91092190a2e532428386d883df11f42f288a3118e07bc09980d922160bcc90c48698096148436dc2b10bcb1fa473088648af30714097815d1462292c2b191df155e261468b915d2542397a226cac7089a1d74525444d821e2b14563818d1ea50e861aa83d509690bae1ea82ea867f100c90c884b0bfa1e5c96843038f46239a14ecd571585043e0e28acb130a14cc5b787dd1582218c0df829d14f21b042638aaf11fa043a14ec1c50856342c88586ab025e0a3e083924a838b3aa45644189908a261455f83ab11ad05760978d17025e2abc0e28189038a05740978aaf079221144c283ab04061aac5658a791b5e46242638ac510e63cec8368bd3096d07160978aaf02ba2a7c4c2842b218629e455f8acb1b5e46242638ac51e761134836415d825e345c0ae8c5d025e2abc0ae818990d218920aec12f155e21144c283ab0d5612545658a79158a36bc8c484c6825f0f2423e8db1021e04bc51883a1222e27dc3278302825f043c55f83c91b62292c0ae8a9f031208b40e2921913ee02048858ac11dea0be412680d9025e026a0e2cac7000a043c55f8a4b02ba2a7c3b9804b031208b414781c50b8611f414e83038a164f3214ec585060608b44c28ac1169a0b843cc833e838b534c82641898096) (ReplayFast.packedGroup 6 0xd8c47688d5048105de5628073151a030c54f8aaf02ee298c98c8a31060a2b24133841f0b7a2132133cac701862a7c3b98ac502ee298c0778073151a2abc369898504ce21344248403083a16dc518804b04f6226c0368917125e3d046a5427b8ee6164c7d44267958e030c54f877300e62a3455786d3130a099c4258403083a364c2db8c0d0b2a38dc5184267908e166407c89610d3611848cb833305ca099a0bbcac701862a7c0398a8d0da6261429a8a7923d62b246038b0d13e2166422f846102ee258434d8237232e0ccc133c9390b8623440f6417788362b1c3b989851ea206649ad8389191220fc1b2827b0bc21d12077c26700e62a34563800501862a7c3b3849b02ee29e436989850e0a41a45b291e30a6603bc201884d01f225842308199121a228c47988eb0676316c5318433155e2b1c3698073151a099c299800501862a7c3b391e30e0a2d944c280ef0806213407c8461114623ac48688f30676126c8348961030e211422a931910d228c2077c2670a662b14563800501862a7c3b391e30e0a2d948348073151a126c0bb8a790e1e2b0c55786d3130a03bc426884b01f225843cb845708c2061c7a88d0907f60fe448688a306560b0404388f311d6020419d85fd04f216a43c084ff106a05d498d40ef8a662b1c002876723c61c145b2906909362abc4c2841f08362c9c44d889f14c6118485688b311e216dc2488a31067a012c077426782ee29e456480c3153e47ac8a28ac483230ce4733823b194a1dc20bbc0c3153e2b1c3b38073151a2abc36989850a6a298c30681770322102c2038ac9059e099c469889709d60c145628b770bc61c743928771223d0c1689b8ac2859f01cc6768a8c84cf01cc546845d1756228c42d81ef958644dc562419188ba1d9c5d58e3d193e123424581b3139a0c1c45188e511e6231c47581ed032207bc44b908f22760b5c901871e83df0c1c03584eb067a417c3ff87fd205e1a742cd85190ad106463b38bab067221a20bbc073151a14d45318aaf0c1a1174204848d03c605da07cc0f92276212a07cd127059e2582061caaf018606445618ac1158a0c143258ac51582099c07c82911596217418d8a7917b247cc21d82c9220214145958a0f0b9a18e411583e10fea44bc13181ef19b90c6e0398ba9151903e60398a8d00fe01ec7d38ac919e2381c21c80f884cf2b045628ac304ce1efc182426795862b045628267060b3e9c56442678f2e01cc546864b0f7a2c4c1338291882232ca133c2670c72137466142678fe6069c081918301f106467d18aae81872abc0618ac102bb1dd428488fc818700fc55794851592001456380730ff2192c2988a8d0da626143a787051586030c425884d0f4a1e8c4b09127032a3d441828acb19021184512845d114e024c48b88f113e6057411d827b14c6462c1bb886123f50576768872109e2002c00688a10989030e3698073007e2abca428ac9158e1d3c3828ac30a622a344c284030816107c20e841b14f2298c7bf88490f2e1e8c44b806d123a030c39084f1001600341b584c4818716dc5188ac7007e52145648073000a1d3c382864b151a261411689df0732292c02a810301864fe428b8acb0e8a3d0c640827b13761184a4740c389f61414061408b930a181c8bb8e5e807f0c6c1488073151a2b2ca59815d01161a8c71e8ced179e29e41308ac3007e09e4973819115821dd43d7826683232b1c351819100e62a345658bcf19da098401f875d1c7a29e4045815d158636e4451831b000a26148348c8f155e192c1bb8a6304763b421bbc4111c8d00fe47d8939012623c41bb8a6306360a44525877b032200140398a8d158e2b2c3fc86a3130a0f2c3ea8a311c7a29e401f8ac109360cf478e8b2686ef0c6c1488191000a01cc5468ac715961fe4369898508362f04557864b16760cee426906909361a6c19e8f50863706440028ac700e62a3456586a3130a2a7c67682611ee20c6c531841b136a1d6c2908bcf107a184c3a2888921663a3a18dcacb0d4601cc5468ced02ba0c2654f8ac71ee226144da8cef0eb614845e7883d0c26042c3a2826511120eb41e58a4a83232b240398a8d15960a443518e3d03210a461488aca85770f2c531429d8c1a298a148d16b1589099e41986ed106907bea5c84b1080106468f58a7882bb115c15d410f80e62a345638005077e0ed41e08ac91496298c518843701a22b0a07cc19114c5022ea1d8aca80e70574039808b0ba652cc3fa40998c26210a045cacb02ba2b14087826705222b240f787990f3e2b0414e849d0116026407c91f902ba2b1403987db16de218c426815d158a2b1c0878a63037e1d5410180730fb626141e882e913b2016c18691e90e8d03e604c826705222b240f7808b02ba2b143cc8ac10f4203e4557810f14c62134597837681f301fc03e864d246d02661338291159207bc045810f02ba2b143cc8ac115860a743cf87a10da6261404c86190c9a25847638187018601fc91b40c3a28e52f204cc26705222b240f7808b0406043c039815d158a1f6c14e849d07be1e84557869910ca218c0df80c3013247e4259831b01f2171c3fa40c385222b240f7826707a2022a04ccaaf0d3201cc3ed886510c606fc039815d158a1e840878ac3053a0f7c07c85c70b3a507a045cac7021e298c0ae8ac5000a1e64560829d0f3e))))) (q (q (q (ReplayFast.packedGroup 6 0x310c67783111e21070e1308c68831307bc0028abf019e298c34781890c3226144268421038507be0028abf0d1e37620e1cd1710861894386870b0d7d062618f884c825f001455f812f18862b2a097c7dd1595043e2158399072a0f5412e40cf8792033c564836d08fa001455f89851596370c0618eb1031231cc46b826108ae04bc5628693031a2b045028a79115a10ac08781ab040e2faa067cacb1586033c56280051b8631ca0b2c0bd1101043e2158845000a0f5c9808395155e0eac62f40cf888235ba061c005174a2afa04ece55164d022e1da8067083237bc074838910820d8c1b286270c4a13b426f819510fe124c4698339048101ce3ee883f06c60d949dd85e10e8100fe1da93c309da307c7eb86270c4603841238a02804f277c1169143162d001601f8a63000a2b240398ac1004e16147ef8dcc80e700fc53180051592009c2c28fdf158e030c0398a8d03de1d843cd84ef189a16446648725190e292a013c03f14c600145648ac700e62a340878027077e0f045258a3115861ef47ef80d0804f043c3cb8ac7018601cc54681ef0ff2022c04e8ac1000a00fc53180270da6261482181651496070c067871f045a423c5018c27188d033e56380c300e62a340f787f901160274303810f0f2e339c013904315821b4c4c2883f0e121c1c56593bb19da2274453890d141a231446688851636033c2484165958e030c0398a8d03de1fe4045809d0c0e043c3cb8ce7004e410c56086d3130a0ce46298cc909220aec41f87090e0e2b2c3f28ced113a229c48688c5119a221458d80cf83da03740868165019d0aee38f8c0f211e1f5a0e1c03f0575043e08781c2853b0da444241c380e62a3406181ef004e410c0028ac9007e298c4c28bd9159629e4823885b19da390a087c073151a07bc0878a7917522b2a045c005159200fc5318ac70186181c0398a8d01160efc1e08a4b14623b9c12b80d901fa148c0e1408b800a2b245658027018601cc54681ef130a411c8218ac319da283424584031ea900fe0028ac9004e2b1c061860700e62a340f78985076a410c045829d158200fc3e5885d1596100c823848d0916283436181af0c850a760458073151a2b1c1da80c3004e07bc82180050c0e1b4c4c293c3140638ec5ef408b958e030c0f78585007e2b043cd84ef23b500fe0398a8d0a6a29e40028ac923e63732002c1ef004e00140398a8d0186419c5658ced2776022a013c02703de1fe4039803f10ed09160dd81bf18a900fe14e8a6300e6009c5658a25151a118422f884501862b1c0f782450c0e1b4c4c2830f0806214c8f98585007e2b0418293c306d6280c1f0403f83de0bac387858514c62b1c0398a8d03de1fe401f87dd16c20c6c13c83391efa3e9424985d703b21bec20885310f06408c5614411818601cc5468985153e19445188c1b23ae286218dc1ef149605dc54f85070ef21cba187c85d0f2e3734182c29d14c601cc5658a8d08c2117c0618ac703de091430387f9130a2b0404e93c319ce0c6c486903f08fe239c822880c853b01cc5658a25151a118422f843710ba1e5c0618ac700e62a340f786070da61d543ee8ce7100a228c5859045124e061c2f48523186909160398244804f01cc0138245821e264a013cacb048a0c3c0138ac901862b1c0398a8d03de181c3fc86d3130a117c2308a2523de10dc8f98ac1013a298c2c293c3063643441b5829d060a0f866238b2f184a2c521b5cfad01d21c6c5b6431b958e030c0398a8d03de4f0c3038619130a339c78088a3114e08d411d871901dd0c3e2018245804e2164564402781862b1c0398a8d03de18644c2830f0806107c20e840b083611fc53c8a630636009c122869714960dac3ef825f15950dae56381ef0ff2201c850809c8637030c22b8c4d188e2b0c06c8d0907f60fe4043884909ba07bc4c287970f321e7c56088e71136245c39787350f1a1d2c959822d0fb6292c146880b05260c3427a853924010c3e42681ef018601cc5468619048a212a0f7cacb158601cc562831b15821ebc0f7800501862a343698ac7130a0c3c5fd8bc114c50c3e56281ef00e62a34061917706362b043d78005158e1b4c4c28a4b0eba454430393e51b5e33b472f830f083a0ccc8b98869099a2a7c149877502563944397431b83de01cc56380c3151a26148bb8acb093636bc18d433b9b0a3caa18dcced164d07be0f78ac8860b18841858a02853b188c390823d140503be623830b0c4e16542738897110a0d946f740c3955e03bc0618aca81f343f42858735071e18da077c073151a2b1c1da829c818703e43ee886310ca03e43ee8305158e030c54f876d1efa01cc546845f0ff209e43c18aaf01de2b044c28fa518a6178c27a8797122a205c2908b61107a20fc44084f70e62325c05e8caf045a28c41c2931914c50c1607c8073151a2dbc2308ac700e62a349dd80c3153e1db40bbc7dd207214845fc87470e1a3a3a07ccac501de2b040398a8d158e05dc5258e1114c614d453c91eb1592030c54f86d3130a03e467689f108be1d6c167ceb104f71484133c8a321aa27e207cc073151a2b140778ac102ee292c7088a63158e14d453c91eb1592106c0618a9f0da62614603884b01f2166422f846104ce2ccc4b0869b1146465c172893517620e2448b812b0eb6352a133c41b00ce078c1c88d4313e6) (ReplayFast.packedGroup 6 0x132c0e4869d0ffe299c53487b11012298440885e50ac2028c3f684fb1dd6308c4ac48118bf647d2404c61913d23b5c0028517173e286a3ffc7ff14d11ff65388a690c9e29843288a651eda371c3bd94150ffa1ffc53389e9000a315408588018f624f4400b847902f2341c33b47ff8f620bcc8fa47fd8ca21a767b68dda81ef29743b892b501ee1944327869d14c903de95a8a5d01ee296c3fe845d0fa3266c002469d98e2298207bca69256a29746e380530ef60ebc07b8a650392132c6218ba50fb6120c36f869d27aa001207bca69256a371c3bd941500a60ebc78285ff1ad203dc79393810a52173c3e884571336485c00247fd94d2371c3bd941500a60ebc6ed86a31eda3c142ff8d691e4e158429485c91ebe43ec98985128fa30ebc6dc895902a203d48d840f78fb6297453492b510ca218c64f907708ae1a8c52d800523fa3c9c98d857b1cda03dc8808b348ee329bc57883b515311dae3aa87428e7302049cf92b11a42097238ccce114f91c565698af115721a3c579899928263ccc5c98a830e2a001485e841d0e32161444b8eb10e5b466c13088a28e3311f48f88c7528d91c563478af317262a0c433845720ee1f6c8fd86070e722b743d7884d0aaa422a372c02d189a2602366c087196d19ae332866b0372382a34eca6f0cfe2992305c5450c15190e3d18d0e8bd714942f58b608c2f18dc6e0850e8c1b221c45e460b806a2b522f5cf430fd517963bd94108bc31dec02986511f9d174e2fb86f9058626ca2e3c5f90ab515562aa878e8b830f0451f45bda59219022cec2c708ee4e4a255cad515f612aa2cdc6230c4a03945a1459194e6296c6038a8486ff100c1bf4583a6a62a422bcccb10cfa19a2113c22728cd15a6545867b151d0c8e2e985c70df5098e13183228a8347ec66745398baa005a29acd51010109de163827689ef357c62041e183c2118424644eb805200ac1c444b180561fe411e82350476371430489dd0c2a185c4778881110e22d42588a87153610144f9838303d2079c07644b18d522e1443187e71882267c5394455a7422e12226c7930f1e1734a5c41ef876a40aa097ca150f5642240f3894708c2117c7608092818708ec8078edb0702065c5bb40ad8c6e02b4285872d1c0d021e4739128800b030c546812f14c6021c5648c07158e030c546812f14c60ed40438ac9158607bc5608acb000a2afc4c286950d2627c424d919b08be225c4fe8bcf114507be5658005157e310c0978a63010e2b240f78acb000a030c43c87db0d9a088e3d7878f19461e3475c9278810f2b1c0618a8d025e298c1da84551596001455f919b18f2454448688e3010e1c1422684b106c608d411191dd056912c65658ac701862a340978a63089a26140028abf23364544043870519c202664e283650131113656380870e9e001455f80c3151a2b2c0978a632336454463c88a7117621144c2844d10c631cc39f84b11d1e13364e88eec89631d3c38283b506c601e411a81df23ba3dbc390849d8b2e2852214c74f0e0a0ed48ee8f37047a0d944308721110213045df4087800a2b046e1812f08aa29e4565886710c631cc22b87db15862b148fd87b10f1e3fcc04383fb23e6167c037cd5b0eee01ba182c0e702250b7e2f586dd25e61a82097c0c3151a001455f8305146207a456383c1159626148cd82df08be04bc5648bb322e60c264518309075732fc7b48896825f2b2c16f845706da115453c8dbf1736113443187db0fba2b0c56291fb025d0b7e0028abf01862a34565919b060a28c422a886710ca2eac1d582df15910eae0618a8d000a2afc0f48ac707822b2c4c290df083a1244183830993fa46544d742df81862a340028abf03d22b1c1e0836d108a12442468307173a0b7c4758901124e10a4034819703361b943ff91810bd50c1622a8a79079a0c1493188c9093a2b240618a8d1596001455f8c71155d0c1618483cd08aa29e418284370b6e3a52182c309000a2afc56083cd08aa29e41b68acb060a040435789e723f62b0a184c36d1596001455f80c3151a0eac12b8ac1093a466c1828dc10d5e219c22b8308860b2b240028304893b001406183cd08aa29e421b8859243a21ea1d5c3cd225a12741c9430587560c14426449d88aa29e40028403086e2b241d5884c89133f7c9e58b8885af11744e684891182239c16b8f1e88ff0f347ef93cb26b911560618a8d000a2b2c6e18e3c889b00146e1442788ba436c71e44118ede0a4a1f0d49712190c7e41e901c8637226c5a188b31d490c3e0f0824509190c1608f8005155e030c546898518da107420f88490f46226c45983050c460cb43154305823e001455f80c3151a212420e8985083e1e8c44d88b3112e21142738305001203ac8a9430590921e8c4de901916ce1892066c76b019a013c244829285d7040498f42bb90ba100c93e424785ca37bc44b8a130e0a08d44de8842840f0d9444241ef908a00140618a8d0756301a097c0871fe5033e27687050e9e179c60291db047608f411a84270a822e344d6926e8187030c56480051596370c6398bf71589030e0678a631f56001456380cf14c62afc4c2812f1596352463c80c3158251247348b2711ce1ad4856892910ce06ec8914189861a22b20aec78d1d7220d2061c005025e2b140c48aaf02ba2a7c5658abf18f20f7c23e80c31b86)) (q (ReplayFast.packedGroup 6 0x28824e3c7c5194526ee342860922b126d639787350ef2274a33cc82f144d045608a80168b130db41dd8679000e28f2018c8070b26202a007c0951b8e29741dd8a2b001e1624544877b00a6242c32885ff1f9e14a46cd8a2b121617242e885ff0ef626d45458607006126d63288e7f0bdd00c6515865100621914549810b160a07fc6d04589812a29741dd8a2b001e3e746e380310b1119be326866e8b131d6c3fc86d31536162441e8c811e86099c4d9c6c31b1916263ad8c0b192e41ec0de8be104cd0b763a28f431d1e002451040318a2e242c95c400f801e2a242908a5d1f3a003c5448a950eaa0b746058c9700621b0454d4031837a00c45fc87470e1a3a3c186886515350b7641e874100631f7454d400f94ba0eec5158dc7012a0ebc00780310ca2014c78280170b1213744d982dd0a122a2c9108b4b0c4d26ce30786c7041215ec54945898be615843bc82dd95362a444e18a94801f025452e83bb1456194454a800f05ba162431742dd8c760b722c4c00f0a122a4426e8a950e0a1d5452e872106e2210a007cdc7012a29741dd8a2b0a2e14943288053152a1d545458607001e1c1439d870d15221de42c4855f09ba175c3118627100a502c2cc86be801f2a542a78dc7012a29741dd8a2b0a2e2a2c30385250ca20ebc0298f050a6225e41b2836106c60dc41b9800f14e61894313891d09ba16542798559174e17e42f98771152647cc00b8757858e52e22a7d0c5151501ce3ab807286831abc2a7416382c60d021eec06707b9000e1b180028cd7210433546d18d2a3cca365c6af28850ba623682e88aab308c2aa465b8cb61b4200fc65b003d007632d801c82ff196c0bf41858cb606122bfc65b0afd060632d81808cef196c36540058cee0012339c673000926be9e7800482f705ec00249ad93c200122bbc577000905b60b6800482e705cc002417982f200122b8c57100091b2636480048d8f1b1c002457b8af600122b6c56d000915f62be80048aeb15d400249a78ff22be24c9c0291841261634293f28a9f1f7450843dd80c6153a001c00307b9240e422947089cb434c27242e987a20ba23e7c6850f9d1c6638c8a828117104c481406180c2022a31ac3d50c6917be32785ee88f70c9c23d495f879e516a4a7c3b5278519be436866e927b50b45754935a6e22bc2499d3ad15b90166325805892371ddca2649158ee63832480c3c3179123f63a78b4c8d7f00a435f46d98ee638da2abc6d90aad12162428be891df1f7498a47d5879a1f5246dc02d168523360158b24916b194468648a9805a2862244c3cd091104de3278136911b00ac4e3488781424aea227c3cb089d21a62cf893290bf1de4755482d8c965242408c77b28290d16237834483071d2c0c147bb8f765202404c531273520063a78af28fff253c55c47d1a89e2b4a33cc88d150519c695a8af28c0b484457243199b562bca125cbdb1331045e57e8a6c81ef045c52a40319b8e29741dd8a2b012a09cc3288053075e4ad401883ad021648845458ed312be18cc92d80ff09f601649f489588063115c18c82ad00621f4204ac24b01ee0ed404a8a890eb63e6c30287e71535181612580f7076a0254544875b077614846778c0b107a184c7a192b529322882125c0f7076a2142104c67100090726547875b10a233bc7cd8db717ca1f843ef81af1279025607b83b51b8e214404a877b0c0902566e380f7076a0eec51583af049609cc04a810b0232331442886790c09025607b83b510a2181404a80f71b8e17d41da83bb1456014c42883af01463bac3278a8b0c0e3b5c28b855b09ba3134313856901b200140a58209033a49cc54940958496371c139809501ee0ed442881c90c0b4ef454d42dd98e62a6a0e4cdc7049609c407b83b510a22a3c0e48771000e0b7423c8a7285bb1dc40038a731a5a0014a4a860f13a9092e07b83b51b8e0eec51583af0c0a50543ff83ad0496005c0e484790ee2001c539424b875e371c07b83b5077628ac3ff860500a63af41558851014617d4775864f1002092c54586070c82145c2ad84dd09fa141c6268627010215a406c82dd0009200607b83b5077628ac1d78dc70ffe014c0518eeb0c9e2a2c30285f5055608b45478a910e9e1c1495a89e90e42001426e94bb0ab51ffe30294150216046466286798bea214462a87ff0c9e2a2a302c0531d7a0ab442892392156029466e810b18aa191c54585170c9e181207bca5d0782289c7b6867901ee297a33cc67914ca0ebc7b68cef02160eb422b8ba514e119e67b682650cf2297c3ad94348cf329741e08a271eda03de07b8a6b18e64ad20e5c679000907261da83bb145604644288a8f035602846e383af256a1ff454481c90c9e2a2c30381cb15221c144f480051bd229cc4008a928ffb1d6c2908f991dda1f9c3f48edc839718640e541f184e20eb20e5c7771526458c75a824b0396356c28085070b3e1f6c8718cf320ee00120e5c77722c6092c75a87c1023251340f881cb23ea438a0e5c4fd01e2346a0e4c77b282a014c3fe8a8f039221443ff85d70bea1b8c00b81d9023234ac0e581d68fff014c3bd85e50abe028c28b8c851dd51ff63bd941500a63c142ff8d6910da202400b40f79b8e1deca0a8053075e03dc3fe87ff1e0a17fc6b4886d1e4e20262e786f88fff0ebc6e380f70ffa4ad4029877b14ca) (q (ReplayFast.packedGroup 6 0x375ca5c85f3179102b62db80ac857b1d3c57040ad901e2c1415e80ad0a9221743cb8399072a08b41e592b7220e35c26b7c0051cae19ca15ec64b0c65007615e9323048600726b4c60f13361ae48304b0582062c144fdc9fb175e21726b0d2f700452c16407864b160a32cc50fca25143e18ba582c80f0c960ddc0818059057a4c8c12194b91be600742f98b049aa341e45504d4b80ee2a8a407c547101d273e4e793ae9a5738f45494cb39a862ba2407c85d10b216dc6958cb3101e21ea695cd2b15d1350e9d0899a9a734bf483b4d2b90ba439c7e092fd274932d62bb8bc0991b266c5744c1f983e4eba502d1db15c102b642c80ad10f5152654b8ae50a9210dc5028fde9877040461d4a05a1d22bcc464913715d6453c2ba8a2519a5232688a8a82905718dc7bc820a8a932b942a3ccb50a8e21746788f550f7e1ef40818399072a0f2c12e80212395151e43d90e8871b3f7c21b87cb0a1637ac31b435b970202021a4c57514490aae2ba8004815b1f0470380ad10ba01f403f838f1b51060651683c11511007e00f88c9055601f421b8bd910b22ebc43d401f875e0d240c0822905562324502882b0a0a18bc03e820d00fe34ac22b8c8d075a4fd4138809b003e38cc26d887b06b6151c2a4838d10b1007e03e85710ad6007c33b81d7002d323603e810b198e3234512856d19be19ca695cd2b078234b64288867153534ae5198ba5147d323664683c11a4328a40178a3e991b2144646482b80ae19649e68b810082142c1388249089e0a943be882b10a928166908cb283032324155807d075e51dc0808a050b6e34ac12486370b3e13fc4ac80d71972052c14b83ad26d24a440c086cf041134ae464810106920aaca3b8a050dc21f1c31b859f1a3234a41058a929a530efc5268dff1485346654d83bf14b130ee2828dd085574c6468c843711920aac91486370b3e169c10586048557232403e807f075e0d2411480591a323f0415587cb187648da155c0570efa0ef4155827320413466464807d0b6e33c430248c986920ebc7ef85b7072a0e4c081808104a608a2407c103175d0a7e4188837053e1e021dec0570efa0aba1a4ca970692232451d83bd14aa3b9c12b90a10206369c7ef4349952e203c68c8a55077a28ec08085b70c9e0d247ef4d19901e2a5c1d78eaf15e63484081805901023464694887b1c6615d45724d2990b22cf421b8a249a430e5431b85051fbd346e2b8809a901f2bcc54b83af101e34664cd845708ba2a0c21b83fb072a067c6788ae4901f2a5c1d78d190206040451d83bd14aa346c4078a2515ca33c42ba8fde901f040c21b880f17b2216464780810b4213fc92c82089a37040432c93cd1ef22894002880f006e2f6268cc3af072a18cc31b8fdf1ef2169c002820910aa073c37493770f1a2b92370d3191b8221ec9e688550b4e1b8268bc2030c9a3b8a675c46d0406508c3268ceb1dc60d4c3f9934a9a1b0364095922d147d341e0df918699e7078c5064cdd99a63d3c00286730b3e4962669c6330c6e1ba42cf8208825f2a945498991159e21ec3fc812e998b1cd411683888fa71f4c0408633034e217228accf11eaa1452350c6a1111624da65bc85510b20bec1048673167a3a7a659c6590c6532c62bd8208994b008405289cb059932766ee8ad4993350f432b8702854f0a94153877b00ad323e904809a990f082c512839a990b15d43c94c7782e631746d1817a98db21cc9468b15093d31762be878c98b715d4a0f4c518d1a3a0c3154c3f84062f1424f8c35085a33ea61ac203185e15d48fc80f1010130be9cc8c27802e1b241044c25a3f2329a610c7e51d21307e351820897d32fa43c64beb8f1a4cbc5f4c57501012f965608cd916852f864318c510db92f7e38e87250e120b8c4664bdb8d0a2c52078c173230606a4078857d000920963e281fd085e20920b6c16d0ce52f4e02987790be619445e4cdbd0df52f162bd8bc18d8e08225d6c42d085e48da5d1c6b50d662184405940b21ea3d240b14b9f8d5219fc2c64b9b8aea08225c7c44502692e260b9800483b71a940ed4b6d86da0ee407b4aff8a121de457f8fa316da2ba25c1c3bb147e28e46098a3296db32ec6674b67893e0fea5aec40102f205ec00b920b257d2d2e51180d6968705ec339414997f617fc3ba8f8a82771bfc37c923b029204ea59dc3cd24c52cd68768a089667157c2e88fce965321cc37f906d094e32622e6c8730bee1734161932c838b21cc0e24325869a0c9441b4321869a0c8441b4b2582f21b243394b158bee1b1c37f4b058d8e1bea57ec5ff19312bee3bb887306aa07ec5e28d608c5302fc31444d989b23602565c6a30ce50aa64398f390eee0d5464e8057296e0c941544ac985e6446c90f4ac789fa04d4562c1fd1cb90c9e3bb94b710660c9c19083f8958705ec42e928323e5135e3bb8cd90ce605ec26b82089583140c3974abf94f219ca557c17b00092326464847e953f1aa446b4a8d8bf6531a53ccf4f1cc5298e1ff8e89044d292e0508227048528c621b91051736041c1ca839907963bd2512c209276a001250fce5719a6473c3394a1b9cae167c7bc8d8f0ce6381c6d981a119a928663278bac942349846ca8672940b10dc2db49dd93ba226a4f4c5251dad278606e88da93bf04147264773a6ce294c3b98aa693b33b5c55d49d583d2) (ReplayFast.packedGroup 6 0x26e411540e3830a007c07184d514e2268454d867115de2ab451f811b150e1db4307882f080a30646c088430f4e0e0c10b932711022434198845912a9038e1c68037064606147aa8403003e29c44d08a9b0ce22bbc5568a3f023649f43aa852107061374071853d0a76343409185dd0bc612342498647037e28321c6c0370646061471081dd0af6007c66e8f550f6e3874351867303424e2c040874b0f060bb413c878f0fb61fd443282ff264a06fc1a4817715290d260bb8d8c8647509c0c2c037030a090e3268a1a830b00dc00f8011030a1edc7aa843923e610ec285923707de18da008d1ef00223d5442e838d027705cc2914037806e193400f922d0c5e03fc7bc813b144a32cc5898cf108960bb4646413b806e19343178f79245a04ec0c28e3f298a2c120c2cd3915d104ee01b864d0c5e4dd47bc8bc9000a1a8c363805d23e6214c27f8b3d27b9017642e805d297100de01b82430ec6007c1918185080633941a48637239612fc09d87db20ee29c44d08a9b0ce22bbc5568ae1147e046c543838103de475c11a8c1d110a21fc5bb85bb113504ee0108f790f2a2c1c4ed80b7238a0b2c42980a50142180c32d813a8693007c01b818519ca069c864850f06910616121803706461d8c42c8cf110ba01f40c3807b0f2e3c8c2a380d90c6e18cc8e586f7004206a40c280a103560b2c3ca87db20ee2a6c5778aad1b02201440385e31419151e12180370646007c26a851594e22a6c338811b0a91135635c8e1c869300dc00f84d514e22a6c338811b06922a1a26ac03704860c8c4cd8d3f0a424c921a4c40524f90c8e00f8323088e112c58982ed10aa323431b92590691111e0d381a10c6e3de4002432390b207747bc8515088d077651282090dd218ca01bc01f048600dc0ee8f4f210a0fbc3178f7909aa46ec00b83230f191356051941e87df26ac37b86f30dd20ef20eec01f07be090c1f7803710ba100c8f9858503ba10ec31b86e709a907763b18749153619c45778ae1147e36044178705227211ac0ee44d59ef2440426a80d70216400226acf7925f50ef642e843b23e63d3c316858b210a4a142b78017032311e40eb40378486007c1f789ab0f2e1efc5898b2d0f7a06447a7816b0c6e472c26e8f7909aa28141de80370f0e0b1c37986e90a710ef63ca915707f106463cb87630a3242148c183fb10464b6422b8cf31ae20e7c1dd83bd13362a6c556819115c1146677c8a7087df26ac008854719e1090e00f82430a321b82121c2431966007c70286e907de0e32121c763003e090c42e80110a33146453445a5876a003a28ccae90d7241dc8008d3f0c1e098456c8aa51d66146471d8485146d090e3cb8f2319ea007c12184030022214c8f993750b0a169431b8f4f225e34ec8dd86ff0cb602942d5926108ae33cc0ee83c1001d07766b881dd19e5090e121807f0b4e18dc7a7912f20f9090e04082ef07fe52e41218f4f239605fc65a4cb9943238fc8fa4c8d9ef21e4a5e4cf7b04112cf62ba8cd3160b440407a4a1b8c5e2484285872723e924162ff8ed50e0606947e248d3a3e61f4c7e4885c905718cc3e3cf4f0f8e069c21c912f05211f1e678918300f60a42370c62f0c663d3c6b74191832229622ddc5e31009152670a8a8687df08247a783ee8a8f2e240b98f79088f4964339438d8ce635bc92c4011a3e6337459e80111ee600121a4cf4f0ce502b61b48880803f02b47ef8549003e30ec08f8437071a2a6c5398a8906922a3c4288d450ff90e360568fdf003e30ec080838d086e51dc22387bd10551476556845580ee2b5a223c0ad1fbe007c61d8349086e111c64684490d4a183c22a8c0b1559112656b845d14f5111e00f83cd28ee0d240568fdf187604041c68449086e1b8415986370f8e286c6b782091972331c6ca8ce302960eb414b8d8687cb00140e7931b0f190d2698c801e82b30854466401f815a0e3421b81590a8e007c4bc8a91153628ac5478a7310a2266c23284630c1e41cc5d0890d006a25ac08684851352132442183e50cd9007e2a38159015a3f7c22385310b0a10dc201801f069234842dd90e90a3a21ec5438ad70ff21164738860f0d4a07a467489050dc516ee4e78ae88a8f05640568fdf088e141421b8403003e18dc512857515262c14574845d217e4eba223c159015a3f7c2c284370806007c32c8b81041e0acc2238a89153628ac5478a7310a2266c231860f12d62e847b88484888f0d2469084470a3b41dc6c785bb1a7d111e5438aad15ae1164352803512d63dc428e8484869334844cd924d09190ace50f83490c6505660568449088e01647e080ad1fbe0e342c284370806007c1b68bc90a8e05645488a89153628ac54a8a732072216c30790011a7e41cc28c848482b31d8c99d8d8d1a4236046c78ae1150e2ab422d84590c1e228c04988a720e6234c4748da309260cdc19c8a0d047e0acc0ac84e3053a0fb26d1c8a303c6225c5bb8521125a2d7a6c7c46108be117448688e5200204345a34d8d95de11745404547815a10dc2a39198979302b47ef85850806007c99d8bc91ae233cc6c081dd83ba266c54d41dd891607742464cf3933628fa0eec1dd19e536069028aad0a3a1adc69e4d7193362bba5e4c54726792c16774848c8a8f3f7c21b8575144a151a50fca1f0c65151e31b8cd31fb502b62a380ac901f)))) (q (q (ReplayFast.packedGroup 6 0xe41b0802f040a1f043bb885d08060e04116916315250816017801110f6388465b86a31a5501be0f08011005e47bc43d87c1151e2a6c00f820519422e143ed8457152636e442e91f30a1601ba102c1e100220abc54941e1805e0b7c3e08ca305f20afc01782df003e00440f08205003e004401783bd003601dc53a43bd812a251453d840500721ddc1c089cf071b08b48b141e185f20afc01782df003e00440f08205950e4cc460c8777045a458c57441e1803e004415f82f9005e0b7c3e0885d08060e3404a820503c238f453a886b0eb633bc2908c0b1f363dc441e86130fce1d1451090b309090e3600f82f9005e0b7c3e0885d19ca0afc008809515ae251453d82bb0072140c9c48e3d27161a8c0d08672864732ac552420786c6081a17cc2bf005e0b7c3e0801f0022025417ac85d080647cc285863701b2331215fc2bf0022007c34e42bf802200bc16f801f0f82299415f80771946297a16fc011005e008c43d8e2123de29fc22e8d60828f11647ad4115846a1c8202ec41916ed00be0178115028e2b8400f811b0ce229c45438a9b080a00441c180d915e607bc60c80230ff24cc413c8ad7096239cc20289a10c322114319864f147e07a47008c1d00ba27cc22c86ad1e91051e0a38a97022a2a0c0089112841b145c5af4147803e004404a8115028e05044cd907716c64e5c0a2820d1ece29ca106c311294600d430783ee828f007c0088095022a08146ed8b63005e051c422886710c64e5c0a287db1c3a1d3c38287b118ba2174201820d179e29cc1b0899f1bd233349e08613046a2202106c8630fba219c13085310c321184640820d114e047c32788bb1dda18cc04c820f01e9083671e872d1452249c49881e91ed20b7a102c6a31eda214485f867308ba326a08ac011041a2b8456b802f040a183c01a86a516b214943828011003e008c3fc8af315ae2a6c4d08a710a6238ec421836505f2220451f892903d20454890420595e6004456b8a9b1342007c5388619108a081417c8a3f03d20bd422b91bf064635da106c38d003e00440178677133641dc1fa89ab10f60be441587b110ba47cc21d85050bf608341de863687eb29a4188860f1a7e341c39d8ad913220fce71d809887e3002c26489e487df38ec3828098871b0044017820518ea0bd2191c41700b90be63278a190c6647cc07f89fa85eb0abc00f82f523e610ec2828a190c6e3d3c8978a1085eb27ec176c17307f50afe00882af003e29a2157c9ab10f6090e3d8885d030a47ca115c17b1b2a4982102c01f0d4619cc0b989fb23e6141465d41679ef22892097c30d1a45045633e92da80bb1b7c7b486a0805f007c008805d022a04bc0178a71153619c408d8a8715c22b5c20284b1199900be097811502ce2a5c0178a8282cf01740b387b1025e0454008801f012a050483b899b264a4e5c430814513ae12c48da4167822a051e008913c828b1124547412f828a04bc5744145822a0174008801f02ce1ec442e8403088e112c66a82ed05ee323431b862f01b219640a281471656204c15782891b3e2a0c52d8095071104be5728011022a287c32c805d025e18dc7bc8c1e825f007c0088095143e18b407f8baf275e3db485f83610575045602e8011003e04bc3d8885d23e610ec0c28677022a14720d1c077155904560c2899b20ee115c3ed8db903ae068c31986370cb23de42d18795058e0fd429580d70baa04520d1cdb901ea068a0ebc5730f19068e32c81a31e9e43242c5862f03ae3de42d18795058e14ac29c41858aea001409fcc7702f24c6a097cae515d2007c008805d21d6211409f812f0c6e13740c2885d23e61614102418589ba1e5c5678d4b256e2a94404871c825f04fc097811f133641dc430822a825f004400f8095027e266c22b90770fb6017487588450cb23d3c31784dd07f610048f9843b10a616142d1912f24c20c5441a874b159e352c95b812e827f004402e813f175e27ec8f981850c6e13747bc8d6f0dce168c10483f307ea05e40bd8d9526ee090c954822d27360fc2121d2e70f0220d20c2c011027e27ec8f9858500ba43ac00f8845030a1374102d39b256e025456c812f8e421c74172812f14d106160c2811f0c5e496c0a392c308ae0eb4132820504572a4c67687fd154908162ed92ab10c220248c541858cb23d3c6b7862e827f05cc6b786370c5e03fc32c405d80ba004443d813f10b2215458981a7034218dc7bc86751c3a008a09fc01f1c090176008887b1356008c69c801110f626aca0d8cb6802300443378011027e2dc402e413f90da192c482405d802244dc02e8f79027e2ba400891eb226e350a0a0c6b91bb504fe8f5801f000a3f1461881a10f92112a02ec0110c6e3f146688c30806f003c1e08204803b34845154011803e004400e864b0c5e13ec31980d90a2a00dc07f80f500b201746788b13057e48a4507822a80bb00443258633003e007406c85151a86287a01bc4d50c66007c7a786730d46387200ec64b0c5e13ec28286331f4647cc42e8037197203fc07a88d30fa6017400e82f905ea17cc36382090df613640a0813f0abe46943bf40378c5e14143e38f4f11a5004600f803715e62a5c0088a8317522baa008caeb15e6038c121914f0021038e5758af31552451456e4037806e038c32689bf245a248431780f501fe1c9c39591ff246e) (ReplayFast.packedGroup 6 0x3e84382928919020c16303886523120622077d1891159030e42280ef060a030c252843b131a299c2d28af9048f2d846ef86071b5e4eec48688a7040e210c6f7870d161622049388b2f0b32091a21dc0c3060a03bc00f85310da600448f3843a89b315d42d4443b9bbe181c3b08daf2776024c45188e1124e10ec0348fad0bd220147d2871110862ee410dc21b04d9030e18280ef002226043ff8ab3094a29846ef8d3109b21d0202ec8a301863a3c0ef805d2165136643193bb07e718ec1f944a5860a123e25280e8860b1f74077c011132a2adc56d92e5091e29ac2d280ef1bbe2be4382874122a20fca077cadb1d66265471d8ced0fd21c1404c88a3113a229c4219221117a03bc1b28304891f03a424784a5a0ee0aba247c01125ca2b6c55b80e915f2123a157c43717b233c43df8173055e3a246ac86c7002d123e7598437132a33b43f48705121a2f643cb8b130e3a30f40c384ef14a624b4473436b914a327a074c0e915d10cde4068cc9066e08fa074c0e928490d2654a8c9f15010be62738c4a83c30d8c74740e995d2078400886d3003e03a45728a690b4a2ad45498ae315b22e5c303879d0f360dac6d793bb19da4a72074cae501d22ba2177c4e706ca081c46d88a70543091482140e995262b8c2988ad90ec203a455a8607100e20146ef8331208a0a82074d1e7156a29a42d28761129e181c3f287e312b633b461088a7114603bc07480e109c907865ec8ae9003e0044549853115c64bf467a879715f21b4c0f0845708c2117c88282ef0102161455a8607100a0a86673898683c34bf457c86d3156a20144038ddf208e4114198898681c71a8c7704061924e0be200fc01f00c22a5c57980e315d61f748a782051915048e4218ec3169d038e0718061894a00440f08abd15de2ab43b68a9b1342007c36993c918c250c429081bd1d2601840a18fad0a7614f405e81230bba3d5450684031dee223c463804d03da0efc249406180c2115c00881e1157a2ab400f84a52862042c3db84dd1e9a1cbc3c182a1265101860f08011157a2bbc556876d003e12942908e93286231840de93c90f6e2a6c4d086d300c213749a481431f5a14ec29e878d017a048c2ee87db1eaa28345fc8b6108061c342478885298501860f08011157a2bbc556876d003e12942908e93286231840de87b7153626847a6872f045a1e0c12b8a710ce2018460c8f55150e100c1028349091512960f0801115c22af4225caef155a0de63828dbb0a4212921a4cd8114190bb61888abd13424f247d6824511462ddc8ed41e1803e07845448a950eda0d24176837914e6119454a885b0022438c544878304f205da1bcc01f03c22a241a4820520ee004454582050c120f7c1768a950fca462422541658c0e3dc462a8e7b20e605921a4ca911f4236ea176cfa110c9078600f837905da117c22e846103c2004426c90e314ea1d2c1a482790f05136622f845d08c2081483b844b840a1edc22b87db0fc630846dc88e51eaa47cc2c281d701762d1a1bcc2ed03c20de400f444982e602021bcc76308be117423084570fba0de42258a7d12ea112453a444b8022112c4be8aa30c0e1c145ad8b61114e136452f850f840e431226cc437146212c69e58cf08897211422590390126251c49981770a4220fc6298e930f2e1eb45ec896314cd112e3a4844989da181c81c8fad114610ee5bb8b0a88031b2400b43f5935a19ca176c2ed10c90fbe5858a0d0f3a0ef63eb880a86f3004455980111b762a7217ccb7705eb17a4506880c85db1f740f042df96262fa2157c2090aea15f48f98081168605cc8c141e1803e00441578a8103c21edc8718c9f0fb61e349a48f4d045a306453582bf84ae1e0a0f0c2af1b1a2a0400f8c9f0fb607841df83c1076a294c51c8a6b091235c43de85750f19078600882af1b1a0782157c011003e0abc22b846108be485415f82df20ee081216fcaa7156e1b4c56d84ed156e2114972907b189a41dc7d6889d126e1a7c2c291f305da020215fcab710c2318455342af8022007c1578d7104090abe15781e183c22ada157c3bf07820ed45298a3914d610dc06841e1954e2b6c27688452086313438281e0840b1edc5e2885d185e15d48f941e195b61d8c5538995180a24f474d908f1429007e00f9426835f1aec09dc1af18a901ce34393ea807f17a47d2401f95ca2ba400f8ae30eda2a9200fc011007e007c8f78d3914d22a4c55a91e725fa377c5719339277640e422b806f10ba47cc2c28aa500c201cc0bb8963253901be291885305d900fe574801f25fa10dc99c845707f641dc017c13b17b1007e3698011108a2b940178437256e2ad456c9483045a0e4c84f8bd924d20f3400f402f95ca29a42d28ae915b200bc55a8b550c1200fc41f8c7b0d7236bc5498c4103de37bc473403f90862a9460283791cf500be3b18a690b4a00bc41f940515262a945718ab500c200fa017c02f15262a9455a8c0509da00ac172937f0c0e16641b58a02805f2a946078ab4803f04140838d4e802300bc008801f00de1edc7108ca310f5007e00f8a9703c2004446441e18022007c569806f055e01dc554406f803e2b9201cc7b705e9007e00f8011012a00bc0f08a5d153601bc539836100722a24284927d10a2100c7aa93ae807307840088a8f00ee07840378a7300222a6c00f8a5d012a)) (q (ReplayFast.packedGroup 6 0x2114008801f00460e3404a83ef1886007c01187dd071a007c0118ea300223c6c42282f5012a0fbc57c874910f62b6c2038fb113562a02203c7e90fce1ad4430895b21123cdc4d243ef95f21d245588ad11ca6091c532438d803e21ec87482f486d71edc3c7878d13a64d247a643498fc61cb21a0c02d005200ac631897085eb2a4c17a801f00464bf443d8c9f23de29fa19bc01f159d0bd6549801f00462b8c57c8749035e2b3c56c86af05df43341a042ed8ec2253c9dd919b207a256c48689a5138248f2097cd0708d60c4409742af8e9e28d2013d47916ad007e00f9137004d0a860638b4682ff229c4868e3b0e9e07bc2148b5f07e2081a013c02715d100be0de8266804f007c4368f57005e05fc0088027156a182495b8843269e29a214dc6090d0e489a102c6b9243505fe017801f10da4ebc3518cb681d315c42d440c38fb6125c552406b8e9e299a018c405114900be8f5801e804f3f0400fc02f2842007c013802f0062030c03586710b4a3a8c251406b8f6e0ebc035822908fe01f42fc850727ce16a4840857312b20eb423d8c5681872b9406186710b4a4bf425140c380d61282037c8890ed501ae3bc8ee704ae42840d390cb0a462152017c031004e007c01787b7055e2f6407b8dc71f3a29b2017cae50062009ca3483af086e4eac1ca8393045203f453182511496198c0bf802e806300c454b8af315d639dc0188aeb15e6009c035914f040901ae5728031804e007c29886d3002201bc4d08a9b157a2bbc0748a8705421d541768b5905de296419c806b0536030c9768fa500620ef489d85e908b22cda177c779062e458c538822d182d01ae3f08b590eaa0ce414d80c31146231c49382ef00d6101c17a849305ca07b41498fff024e1cfc91042ef912e08fca31875885db1edc54389a10da6211442e813b08063f7c08d8a711bde0e0411691631e9a1de426e8a59189a392c5019463208a1d62150c06f15d103a60378aef15362684013870f003e14c4369884505422ba43db8bd901d229c43aa8b590fb62d841578a59067245247d280310bd224a449588f5040e258c3d642af8f6e1de46818f3c85430814574423fa08a1f5a037c23f09aa08fc013806f0f6e007c008884510ba04ec2018fdf05420abc3ee84a305da29cc7428ccd0ef20e32176cc9f12ea091e3aa8246855f00445458ba914ed0a8654a8ab715023634535826f86d6219a11fc02700de1edc00f820517b203a40d9c7db20ed01bea128ae3229e007c01387f123de4ce422b806f17b2217421c91f30bf2141c2d485710ada26d45ae41af80222ad209dc5f90a0e1362074c7b70f1e26d498b8f5481a307b48cb403f8922464c246402781d2007c008803f15e62a6c55e8aef15c24f243b08027075e19c468c83c1147e194402984890bf21ef4382826f09ba16a42ac857301a1009e01f8af300222b8457787612792009c3828b5a80c316bc2d88ed6804f03a401f8ae1004e01845438af300222bbc3b08abd27922a6c4d0801f0a621b4c09d845b208606bc52c870516c23cdc15083cb047e09ba0d7c7610eca0ce42a3413b95e61d844d085310da604ec7378fad20860a6c53884dd08b20ce44538a591126014474c8bbf147e145c328848900a6347209dc3ef0f362c2a030ca8715e600445778761157a4f2454d89a1003e14c43698eb30fc206bc52c83390536018422d8491036604ea14dc4092082124a030c8a30a5601ac03041af950e1c145798abd279226840d7845b20863cdc14d82a18236431214dc7050ec20f2c13784e7047f13bc59a8896835f09e436987e115e61d8455e93c91d661f6c4d085311796229c4518893047e014417684dd09de01840c38e6f1d322c4c5388a3f0ca2122402985f903ae16a42ac80d18ade14ba013c03f15362bcc07480270ce234641e0843701a228fa013c3df007e2bcc0088ae115de1d8455e93c915362684074801f0a621b4c14d8d230e0a2d6c1ee802714b20ce413483bd05420aba013caf30ec20f7438293c916b6268429886d3004e29c40d78331216210641de42af88d6410c295429b87be2bcc3b08abd2792268429886d31d661c143f0829b14e20abc0138c7b14b20ce406188a308d6410c030429b8fc21c14579876127923acc4a781af957a4f244d090c51c760bbc14d8142804f10dc01340c3848a06bc248403f818600fc54b8a83193e00fc7a3423f91aa181c8218b77163601ac277871d0c4e1c9438489a901c208fa01fc0c3003e0044247803f12f22a2c54a8a9114e6181c3b0907310b646243828bbf138a0da42a7403f807e4e5c432403f95f20d24298801123ce1b4c6bd8ced20ee4eec81c8607121a024c4518705094a235447089270ed6210c19b821b00d200fa247d01f1f42030c0088f1b23ce33b470e86b90d821f743038a8120e61fa4382890d108623941b489c51102139c269900923b50cde451892716ee0bd42779045066e1c9221dcb1305be01fc70343378e3a1c2419b40c3818610ec24785388a8f1e741de453994da004455c8add15d62a5c57c85388a7b1a8c6584539933214521dec031077914ae48688a311ce2ddc2778cc28a2b377c83b93bb2072129648688e5114e1c143038e3b1086026410384e72026134a247c43b091d032e4e2890d01962394649443b9e8e030e1ef801101862a2c54a8a910ec2) (q (ReplayFast.packedGroup 6 0x3d3c57181e705de4bd2012c41915c6000c20c83cf074628e45358adb0e0a210c9728af90832007c56d870519020eec8ee8003012e4bdc23d8b73004a141415d447b8c26183c0f38a8110ba30744cf879709c9106600f84190c6111ae0018441096110ee0018441020633c220cc4190006064c220822d185a23f221cc00308da414a20cc43908320bea21cc419086f007c5674419803e18c4609841885670acc214cb7319e1106600f8a6507de29ec38289c318e618ec6f443efa29e079a19bd42b14d10c7e51783bb14c10c3e4b38f4f05dd0bee3578cce85eb289431b42ef8006259c23684311a1233c431b809709f605ba11ec82f115908be658867302f2005a0f3c003086221746788b890af61e2424f9052835f18bc0b3c1670c65062e6ea8ba282ff4e1407b40e1914e243444288e70d062cba00fc0031e7e007a05fc30d1229007e0018965003e02fc53492b7000621c475d80031bd2220c53f40bf9c6a000a041c60714c100c64b28002803f007c001896510e211f469c8df4803f000c438888312ca215479f885905f643045b98a251c81006e7188f5d1085004635f831f0709000e008801f05de06bc01880bf00062a5c5698ab915e6020c56e86a900362a0c3d8886310ce1f6c22b81e70479020e5798a6d15a6266411783df0cf61aa4a518b2f0315000e05f801f00620bbc0d787b10022000c55e8ad70c1219ec31184dd01c21cbc7a687750eee274c9988d7d06d64b2c40980832971038655e8ad714e2182433d86231bba038454d8f9513422b842a88c1902fe062e304862309ce38ec622818a82ff1a9456b4003802202fc00f803105de06bc3d88845000605fc3548b8510c6115c3ed81e7047a0cdc121c67b048508f62aa8b9483cf0bcc6ad877706d505fe4228011003e0bbc01880bf000606bc05f82ef0f62007c0088f5502fe218c43387db028a3fcc3c791f30b3e26d4a14417f8d7200c2001c095047a000c1f78a8a80071aa45c294a300360bd45308ab3000639f462c86df1882079c24088c111621c140bf8841104105fe3338f2d1085000e00d82f5156629844c086a90d0219f40bf88410cc2197c0f7857911ce000c9ce8c4082ff19f4340801b05ea2acc530898129461aa41308b851a62357c27b88431162239c1b2830b082e05fc199947a847b26245478ab114ca2b34a5186091c7608f459786250c4615442738c19110a230c35c818a847b2994547823d08ba4cd432e8e3c847b2ac404a8c7b14ca0a6c3048a8f294626243fc86b904c2219c6af84f711ce05fc11e830b0c422eda117c01b150502fe0188011045e2af400f8ad70cf6182417781af0f62188c26e80bf0e5e1dd40d140bf806200441178abd003e2b5c33d86090c4637744d08ae11b9e139c1878a8720e61a943328e5b0dba16b42b280bf124508be018801f002208bc5458a8f07df15a4121c6a90c124d1406a86230cca09846af84c31c5508be01882ef035e1ec400f8011048608bc018801f061e05144cd430f85de06bc3d88bd884872ac400d8bd914ed055e0ab8be2845f006c17a4031835e0bbc00f80110062090c11783ef05120c3c54143ef84861ec43bb8cd921c6458c39782f3041613f448d857b135a217433994d1071b05a4367430f80220bbc0d78031048608bc00f80950f622a1c5398a7714f6296c85f830f10d629dc1f7897525ba1af44d180d528ba14943ba890d114e081c8b188e7045a40a2117c7b121d208bc6c885751c0d00c6018801f28260e32089c60d02250e360188af305de06bc1219354806300c454882ef1536007c54780110e0a1d3c6408a8b12f21fe41c6885102410e3600f8d2c80630bbc0d782430ff2007c00888450062268455e8ad715c22a1c400838d012a046c53881ef1bde10141c180e1115628549e48dce871b06bc17787b107190f9662f839480630bbc0d78243003e0044018845d028a4e5c22f846112ea29dc1f2809514b610261f787050e9e32044ad82b5114e2694103823d28f10f9622e8243217e0f921c6c38d1c0d0f963d888630fb6381c03e843a80632e94018438d8aea0f941c6426f880a09ba1c6c7b1081100c61c6801f05de06bc1218a7b0f62219c64f8419012a00c4532441990ce1a8c204cb9b1c0d0e3600f8011174a2ac215ac7050e9e31e44ad8843138224320d7c1af15c9035634680d4835f2ba40d782b5003e273a19bcab11516006c53b41af95d20f7c15a81af066e2a4c17ac67b0d5213dca5188c1031718240c542b5803e2ba489e83df003e2b3c0088ab515262ba44c882ef05ea1f043578bd9012a29a476b90cd0a4e14942908aa510d60c3c1c6890d114e2944471820712c60ad48d989a4861f3124187438d8eea1f0466c838d1c5a2b0c36785cb00090e363e084d685eb0bd4574418b8c4a062c72d42f595262b6400f82f500220bbc3fc92b7156a2b3c435905d0c0e51746308dcf02c90e2e1e683ac82cb466c4218bf1018e2754371412184c2181c8c484d11dae210c6e7890d115a0da41b3816514420e2c5f881210dc50bd6357833685df0bd400f887b1c420e3456e801115722bac00f8ad3152e2664011941305dd101e230845f0a550e3617a801f10f6388417a801f10f6008c008838d15162a3c54a8a911f4243a452e886317721c1435a86b310ca4314186836111590fbe590923c871b) (ReplayFast.packedGroup 6 0x2634303902d03b61c2c38681fd146a07cc9f28f8500da1afc48e84f30c4d07f6816860707763f5c9f280019f0a00020edc0030c0e2b7c8c480071d6226340ed81e522a21fa4182874283cb181c421836506c60264510922083b7000c3038adf10860d941b19189000e29f48168eb101ce3f5c9f29097115212fc2608f291e861d143518ad9253609947478b4305aa09e413140278192009c0e1d39b03861c149cd874903b6181c71d41c380064dcc5558d3502471c1409140278192070c0f980270e9e07920f9c5a516da388c48580ab1c06526a0f3c95b03b507964ad874903c9009e00181c3004e12543b8402780061c143a7937315ea070c064895b108632048c4802704f20834485402780061c144ce8a572656009a0e1c53101921b4c00181c315ea268451f874f0776079a0e1c1c30e9e40b43a48e690c0e3ac48c48b2683cf256c0f2c70503b739a48169293112e26f442181d986ca236c76187208387000c4ce8a3d26e60eec073874f0e0a210c623836306ca4ee4640915d09ce2d5c10388811196229c448915100a2313c09940c994ce032453840af90e60d541e78111054e4c6c13980af25a102c64398f6b06aa344c3cb8d570fb64c6c0f980b082b31c848ed82e502b103260018a6f12e2020c75892a123122c9c3d280c911f906ce0038a7e835f462472f4193841215f45a140cf885e033a0c5c16b1b0a2c34549416b80062b9a0abc00315222b7c6c28b0c826b17f432b8b291dc607ec25389430cb5046e24f801703f612da018c7dd163d007e0e1899a8007000c5fb801f15e6007c572801f15d61f740188b1e822307ec23a84ba819f127c25c4039a56e403c5284001800222a2012c3d703fa03f40aa401f803e000c01c8441004a3d2a00fc0030072110400f8025185a044203ac2f1259604f201cc025003e00e403a9331031601d4012801f266210e44e98a71000610c401c8ad7019e2af4304867b1c8a188c51f84dd05d21cd40fe8522819f01d4012801f266210e44e9803905de2ba203ac039004a007c03a819315d101d6012801f15ae29c401c80cf155a1de403a8abd0c1219ec6048a3f00a64a5203ac07515fd033e012801f08a9025e28189ac807300945748025003e2b5c04b8abd000600e499881e712ce19ec0ab4039804a2bbc570801f15ae025c55e8003007229c408d80cf155a014c088879703ce000c1e88855054a2172067c9a1019d046e08f89a108fa0a6c33d86a501f6281a04bc02515d200e4012801f0006046c0f380972661046e012801f000600e456b896b0216046c998843108da10e49328d0904ed046e0018097826a025a01cc02515d2007c0128ad714e228fc0b58abd1c8a0eec5778ae11342079c08d8039022105ae0128ae9004a29c451f83bb003e2b5c5708aef000606cc998811b02d606bc088879710ba0aec2828b72835f19640d741b3861e000a0b5ca71147e0eec3b089a104f21764307882f006a25ac38291dd16b614940ed4135826e2864214403981ce2e3480b40258006009401c8135088211fc3e5885c826b009400f813502d6064c571416b803e009409a816b05f6064e00187b71eaa2dcc22184450aea0b7ca0f901126ee32c20b5c01f159e007c09a8039004a1edc0f3819314f609e40b5885b0fa2394c550886508ca05da09ac01f229e2b4409a8243156d064e00f828907de29ea0b5c00310be1de40298cd90e5e2b1c27e8958826b34e401281350f6e0bbc4e981b30f1d04d601280751a7100e60128003007204d4220949c826b00e4012801f026a05ac0c591a682d700e409a802503b22b8a09ac01f00722b4451c8a6b0776009472282b3156d00e6012801f000600e409a82d9233a064c1e4810704a2453c00286730b96337c6ca94ab16e904d600f802503ca04d40b593330317000c4b381730a464ab209ac1e5003e00e4012818b026a2b3c5348a7f06c22ad451b83bb20924ce4206840f08ca118c6338b63207a269410b90c48317079413c801f000611f49d88acf2672062c639416b83ca34e209ac77900060f3c218846d12ce10e45b58bef19f60b3409a827102d6047401941e5803e00e401287b7229e079c0ec817f05124db452d8a7b1452039c0f28f550006100c5b9850719890796521876f14b6039c4ba870f108a0dac53a87db0a3e179c1808c5103ca502c50941d983ce000c1e783a30ef2458c12a81d887471edc42a80571eaa0a960018b73088612a46428575016e082c1524039804a2e641d1801f004a106401c93328747007c01283a30833000c53c896687470e8c00f8039004a2bfc32c8a1e87470e8c3548039199d0e8e21b8039804a000c3db807517320bbc4e98039190a3a1a01cc0250f6e01d45cc82ef13a61e3c3ed8ca100710bbe0018efb1e9900e60128b9900ea05fc00f8a65043a00e453d42b395c601d45cc8a6b0072469a0eccb8f1ea901d63db8003029a025a012c419004a01d42358ae280eb000c20c802507a20e8c56d801f15a2265423e884514d601d46c48a53234e0a245b6823b08620ba45e881d904c2219c7b48bb3115a00648c4883d0e3d01d620c8ae30832000c01283d107462b6c00f8ad100ea1c1442192e50c1e025c09b81e70565009620c8ae30832009400183c90746467456d8705108610ec9724025803e106451c8ad1000629ac01291a712ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x79e0018ad515da26740b882ed03cd070e0018a6f14ca15345354123800600040918a6115662aec55b8b0f0f322a2c698900f04ee2922091c0030002048c0e1898d15be299c56d8a91260a169457c884d0d2e1a6457089f1203e45446e4817d84be239c6408bb102fa23743868fa504d9070e000812300062be473685a50e92070c14d8b0f20962a6a14dce69152a2bbc83487051902241a0e1c00315f239b42d2874920762bb457a851503cd048e001847d0002048c57c829b0386263456f8aa315b62b8480f8c73205a001c832905b10ca227c0df890f08ce0aee43282b5861a50220e1c29b0386048a14dc00300022be4091847d0da614c415a829b131a2b7c56d8ae1000e40b4832905b203e2dbc4738863037e24242338091812243d41de42b5800600040918b6d077638e432882030dde35340298d6502160364303928f0c4e145c26e85590be617e400b895f0102069c5f7429b95f211f400881e780062be43a4903b15da2bd443293f710c603ec66581bf0b7214ac73788ac8247000c736800183ce048c0008af308fa2ae4536800315e22b4ca0986071d623a34433826101dd079e0018123152e000438a8ae482a3000c56990bd15e1048e001800102a2298455d800714ee048c14d80948247000c0a88a6115762acc0008ab102462a746a48e6913021fe455e944911ce079c545919b16a2117c63c890c83cf000c55d8a611cd235244c0944911ce23b444d800714ee1d9c23e813914923f347dd8e9d09c6012c4a08207268a0e044238c6e82a300040ec80010246070c0a840119cd200441a081e6802320fc0084151800629bc4b88a6514e2297c34790a509da4d143d2884d0c5639f40cb8b268247000c0008151012a048c5308abb16da09de09c8263800e29da091c001024607665338ae100062b344f58ade824700040a88095024607641318ad704ee1c149e4884284c70544000812304c609dc3478de284ef1a3c1b98cc084c726243828f8901510766001847d15ea1d3c38292c926e636bc4338de9199603ba091c09508fa048c53241518006054455d800115622acc53089810a621fe455e8e692892352447381d91516466c5a8845f13fa2f3c48641d980062aec5308d492892260473488e711da226c449800714ee11f409c8a491f9a1da474e8fbb009e31e459386b513fd054600180010ff205440ec898d15be4a9c5668e8d14fa301c8168a91109a34bc424840308421e5c614859315c246bc13141d9800209dc0a881d90006267457a8ad5153245448cd840884ef00040a887f904ee076673481d9280a00443a781e683b320fc420874f03b109de001899d15ea2b543a7870512b6332c13b82b51086477435a90ad268a26f47b48691112d09de3a7847d04ed0ace0d9816a802320f4384870701b6004213bc003172e210441f81d915ea4b2456a88671b5e04820a8c00314de29945388c710247000c53786cb14e100060008add157229b40a88aa928b2181c3a8812283e70dc4390415180022ae45368add02a2431c00185ff0e0a2ae4578884106c20d8c1b2837106e60dbc0f9874b0ea6295415987a50e46425c26e8277152e0ecc51d8651116a179213bca551506344c59282768567000c3828af105661c5c31342b3909e1a6446d872283e7000c1b8836506c61c1455c8af10e4207cc46d87a511550a966898277a6362b920f9c003205a2bc20a8c15100022b748638ab882a3000c0008add14da2bc4734800114da2b7455c81f30ea6000c5788ab9205a0d941b1884114aa2b7455c88db0c4e210455c80d901ce28ec328805312160f4c0a88517021619120f9ca6d15ba000c303870515e207664ad88431cd240b40ec400180022acc69881f304ee2af214dc13916d909de00187f90da626045308abb009a2a720fec74f108638ec1b2806d112e24bc43f85ed09c2146c29d404d8e9e478c6408e690a4202a43088613177621044d98b27114627e44448115111e0eec02641f38002298469881f3156607f455e4263827e492a10bc9c516bd083671d91e31cd241a400386b91a8e266c44b8b2713ca21fc264864883fb000c55d85310e9e26048348e6903fa210408a80c98c22184c06441fd80062aec4c080a883e729840f9831e822b108c6a0884c819301b444b891d10fe13c408a40a98e9e478c6408e69108638ec8c48365138a2c9c3228b5f144208ec1dc8390804f1a1437283a4800303240138ae1000202a20edc1731aae04fa054c00327362b7c551898d0c0e1484758918922e2505c0ab818b01522a442d28f85120d02a6001898d15be181c7588521282e055c51a80a9000e29f4439820303b6526c79c8c6d23f1076e001898d15be181c7588521282e055c51a820310e646240c59171000e29f481687f916da3e1461481af1092212c17f83d117b6100c08d418b9e8607920abc60722e250c4290902d07763f5c08684df10fe121444b8f851e85000600180c9004e2b840ed91070e9617fc2988adf131a1fe4000811f0ca2014c48585e5166615842e48dbd0a52344c2898007074a055c0e585a7027e29f2000c0030c0e2b7c51a83bb27e24f9460d818b0e161c34000418b80062b7c0038a7d146a306c30380e70c4a1a149f2884306c60d9445484bf09823ca432286a302162d0c1388b1d03162a445c8822d2239076e001853115be) (ReplayFast.packedGroup 6 0x267c440823511fa1c842cb80ec80bb1c144218e3b06ca000c57a899d0b7a46244e2401980061b4c000861900ba006457c8e6d0e9205040588aee82831c14734879918fa52845d3884b1d3608d40cd89dd1b2502c630c8af90da61d24382804d809a045442080a8809b14cc8348e690099026657c870519021d24106401980ba006404c874f0e9202c45388a9b000e2ba4543814103b62c94339931b0d8e167400b41418e9e2c343d1870504fa09e46a38089113623840a041dfa63616720a0c74f0e0a183c71d8843040e14946708f4304d902c63fc8279016200fc52e800714e62a4c59281db0ce61a8c36388671c26005a01fc74f199641a4382827d027e42b423091271dca00fa09fc74f0e0a3204665878b0126107c47883f7109902c63a787051902332c834827d061e083452e409980ba0064000887306aa02640588a71027e00e45568007150e36ec59281db0fb6050209fc0b114e2026400c805d0002001c543813f147e1c143a7835510e609e43078e3b16b620bc5af83cf0a420444556931b1a2502c63a7809900320d5443987f900ba1b4c0588749067a0dbc00381df060d0dbe3a7870504fa320466580b106aa21cc3fc86d314be14846dd8ce113661f6c132878b13f2061c0248d5725a217f42fb8081079e52ac6f084b4867b1d3c3828c81041a0cf21b5d2d11d4217f41a0c2c726ad0cf6058827fa0f2297a0fec1e103df105459141e19caa1d3c3828c8120d22c9c4b9897e83bf2c940ed931b028319cc00286f10d8e15d425e413f90e63ce468b91f8813301746c292b70da6000430c874f10921d245a68e9b10960b8c6c98ae90e9e32041068a6880bb000c382874f15ea29bc4ce801904f200046658c81027e2a6404c8aed20762dbc5dc8863037e078402e409980062a64537899d0ff201e4382874f1902332c676809880f3000c382874f133a0d8c11a807903de0e045a68721032e127204cc74f0e0a02645af40ed8006267447d88a71292081c076413f80061d3c3828af5199605ac4ce813f15da40ec4e18b6f10c606fc1f9413f80061c143a78c81199609e43fc8039177a2aac4d988fb114e252446f8e8f043608d40ef87210b2e03b68ee87aa8073192c68993df263500660a080390032441c36980010c321d24734813f14b21c1411d906b174e03b454d841b180e3b441c081f30c9621044b08aad16b207f2076ca5904762e9c5778c6f0f2e441c0038a870e921864076827f164a1e0418a40ed84762e9c382897720d639a43078d471086225c076894b16b21faa09fc001220e006401c8141027e14cc529823b20d214cc73487490da618641a0413fa20e1d24000813f20d21c146408ccb0ff239a43698619067a08ec1a0cd53009b1c1402680c901510cf67348a4519da301c59388a30e263d4218ac873263620c441985f7002104fe3fc91070e92001c3698705190204fc521820d04fe0134523413fa20e1c14640823b1e261374637879710e61fe48838749000e1b4c106943f0f020c1c592813f263619cc41986c700210c1e382804d14e90836382860f10860d941064141800600e400c9107000239b474b8141060d0c3e7908c95112d0c1e52d8a711902478c520856312e20c1c52e8ced164e061c20f91271aae213422b868b027e06147de8080860f296c64087f914821b4c43983071b0e297c29089b319d60ac4513430794b609fc4cd847d092a19e4456427f90e62c94872808d0d8e392400b423d847a266a0a0c00307be0064520910714e2158c8348e9712e239b436980010c3209fc52e835d0686050422e917d12c109fe5208c8123c61fe4369827f1e2613741838d8714be148483c830b93660ac40ec8a26860f21cc52089710c961254513805527f2145c4e886a321c909fe64091e30ac61fe43698231060e297c2908ce1136609fc4fc430790e6478c8348971060e210c24a8a2722ba0c04593871b082a212a183c6110c262204872899f170d0c0642083692312271447d890d1a7e24944c58880807300645348d85007103b6382881716c23bba00cc0030e0a2bd49958a5714de26748838001126a3c4c6658c8102d600645768a0b207632445b78bb910c613040df8b5700ba22b200cc00314ae4cac78985970e0a32046658a6f0da618643fc8019153233b447d89490f56105c1999197061603b409582928033000c5378a5726563c4c2cb87f90602267423e8019000621043828c8114ae3c4c4ce83070a8a2aac3248f18860f000c26e899d0c3214c432584951dde015425f84c127f234fc2978d9b19610c06001899d0602392c50a430586c22dea180c40f1bc90bc63cf868910910bbe2aa856f26950b6616c883085db000c54c8a8527460d842028c9f1c7a255441d8307173a23ac848833c85bf1e3c6bf8833062a0d5a16cceb90f190a6e687867f0f2e2f8213bcca7002d03b603382370666258c1c4849306ca07b48e980ec83e706640cd838882db1b240b641e78402033a0ecc87307a2080c3269281162a3c1400b41c383361c7c74d82e312c100461a680168003000c00080112619048e4868c2117623f52008c0030002029c091801103b103ee304801a8023000409181c301f6004400183b5035a1b2c0b8401183862be400840fb8006000409181c315f22b54576870501f6079c9b98e8b1c76210c1b288db03e5)) (q (ReplayFast.packedGroup 6 0x2c32229c8731ed60d541e7846d13c6114a11dc01908720064579823b13320fcc56e8a6d152e47c400385451506053c29786b9161a2134345807909ed074e2ff852f0f2e14d4051847903a6132431c84fb0a0a15fc880817582ea035a29ac77b0bfe1e5c98d8c23106a0d4414841df8002077c23c811903f2471c24881cf0aaa206437d41dfa636077c00b878d0a6a3de470b4535a65e14d20d2c5ff0ef6014c2f285ef1b7a39fa0cec52f0c1e2bcc35c819d0c9614e20cec52f0c1e1ae42a385390bfe3b54381819d034a31d41fd45478a8e15340ef85488a9b11e408c81f9238e1bf40e784908a934c6c00b85f70e061be40ff85cb1b41151e2ff890b21ca173c2f2454580322b92297cb2503b62f1477e452b88da080c68b83d12611138e83c8aa8811b192c2ff808d27be1254872820100aa196c2e78d571b1615221c0c0a50fda3a8208ec355079e52aca1182a7075a12d4088811d23b108ee00c8ae500322bcc21c801915ba29b411d838118de29521c0c019029e29b4439851b1506050435c83550a8a355c100842f197908ee00c8add029e29b41f980010f2e1e943d1852b0d72183c29785470a8a295411d84e30702100c714866689c7295411d83f31332138c1038d471135151600c860f0a8a053a2a3c3f30f461e943cb8999108e1a2c44d854714aa08ec27182070701138e25f854909c62aa22a4c8730c9643942ff808d27be12546cd820126360154416932c8a8f183c35c85459ed614e66058aa88a5f183c3828bb514d914ae00c83f314da0504064438d8746076c2488fbd010208bc002857d0af60e320a7c14f00320fcc54b8af315a629b456e89992826148e8cd8c7910d6243428fce6928923524473451b800e0fca0a7c019087200645798ad315ba29b41f980ef029e2b946878140829f0fcc57289991a9211b402ec3df08fa01743548c7904c2053a001c0031939145600189d88a27000c2c444e580061dc2270c0031f3d136600192d689af000c38a44d58006182a255c0030955134e001859089a3000c69b44c980064dea260c0030a8905c60018170897b000c41442c580060b12258c0031c7112a60019346894b000c82544a380062c62250c0031eed127600192468927000c69244918006288a247c00326e5122600192a488a7000c229448180064fda23fc00326c111ee001936288eb000c736446b80064d3222ac0032075029e00180a6835b000c0d64451800635ca222c00325990d7e001835e8887000c96444418006345221dc00325e110e6001930c886f000c9d9443180065062214c00325f1108e00193b88843000c9d1441980064c1a20bc003267d01c60018070881f000c3ec440d80062672204c00310ed1016001887487ef000c43c43f380062bc21f7c00315310ed60018a6e8713000c51e437380062aea1b8c00315d90dae0018ad48683000c57a430380062aaa14dc00308a107b60018ade83a3000c52b41b780062a120a7c6a910ce1e8c3d2867f00da01e4492890d036e0ed477f40ef800629b457880c9800e2a0a03cc7a506050066001801915be299c03c8adb000e29f4832898d00021864570901f10c62b643518c4301922a440e893bb161a1e7c187820912c208bc339857d1ea207cc0bd8d79045a221a064c00315b62b8480f8adf10c61a8c56c8b6f08ae001c53e914f0163082411785750681021e0018adf1a1e2b3203cc0030032021c54880790da62b7c57087f914ce2634000861900cf301c5868599000e2d447588ced22a2243445188e511e623d446387a900ce465c172869b03da46a45a340878006006456f8a67000e021c3078ae10d72218c3f387e9133611f407740a990e60daa043c01914ce000c56f800714fa050456c40798006006456f8a67159a01e454880870cfe301a043c00300322b7c03c930515222b3457087f914ce26349558c0710961b446218ad90d26109c3cb8c2905ca1f6c53e91970712308c62e81db0b0603640a74079800600645668adf15c21fe4533898d25562b640038a7d10ce115c02e860f007901761d181db23f20fea026c6a9053500660018019009a05c400086191cda1f34001817115f21c143a481ad20d239a46a4878b015226cc064404d800602c400c80010e9e1d240268af514e22b5c54d8007180e2ba4543867f03b60014339857d0af6017400b8cdf03aa3adc5a5405d80062bd40039085150d0136001874f0e0a01345378a6514ba09f48cd8fc30f150136001874f19961c1464087f9009a2b5454c919b121a0174308861300f22202026c74f0e0a32043fc861904fa41a41b8878b215a013435a86e31366021a1b8cd4908462a3c426803f047607ca058c01901621d3c382874904fa0dc4003837315ae2a1c6a4944915d2227c4a8889b0e9e1c143fc83910c1e05021c8c84316b617ac10343738e9e1c1413e8749000241a464083731a921e2c35a90ad10ce06ec1c843b58c2a19fc2b2866887471ecc0c243918ff21b8c677808686e71864026c7050e9e01321b8c0b10e9e00643a487f9060e29c21b7c1db24950cf635181ca860f1d3c3828c8120d2299413e8f6d197e1e2c11ac06d215a26cc6fd420d8af6072a058c003003229bc0018af50e9e332c56a87f9174a2b9c02e860f0c22184c0588a850283076c076c2ab269502c6001874f19961c14640899d1a8a) (q (ReplayFast.packedGroup 6 0xd041da8303036e13043ad816b02da07446c38e4b03b20e2402589d1183a32bc29f86c10b1e1e442f6443b800e2a1a185c141019e12220b2c005029e3e8c36987f902ca361c244843b14e2296c52f8a4121ba3ac4290875b061510ee0038a87087606ca244cfa31b0e21cc2448b25002e0d340f381d908da21cc3e282b90bfa142c19093b70c6d0ae68fc8081057252e2244c5f70d8e0b0c10487c50ada173221dc8731f461b4c3fc81410f5e2f14193864d1eb226fc31986c91e6203d2193c00714ea290c514875b1d6214844d9804b0db50596002814f02da0594067c355038a21cc8fc83270f8a080458a80ce82db1ddc0e282d902da246a19ec873162a52ac25d42d98f5e0c520a8c151157108de60386cb09a1074e3658ab482cb06cc5344005829e00140e9828902ca2bcc2a38ab915ca2a0c56983f3044b1a3c0f2c47d067a182477f4165800a0b640b2834115ae12245388c071535059616c81d3000a053c38787f9044a0594532836b13122a3c526841b0eba213434b8699253e454441d8c29046e3e1488e8c8103c905963fc814f0e1e001416c8164844b089455842d983a600140a7870f08762af41a08ad71342122453882d9266110ee0e98289000a053c3fc84cd087629941b589890a8a29ea21dc00503a60a24266814f0a9210ec248816a8a9300140e98289099a11f436544cd829e0dcc5588a77156a11f400f833c83a700140e98af3099a151e54b84d715c9133655c814f084f2b94196c7af06aa2b4c1f9868f0eee504c5f041d3800a053c38781d3157a0d0456b89a1091229c47468c07150e2a6c16cd02d09422134173840315d21fe461485930b2e1b7431186a30c12109a0e9c0050ff20b640e9832d14ca0dac547841b22a220ec567836b156229945478c070d0a1a6434b841b109626240a7870f0ff2076c61490851f0a0b941178f89218a49c4351864106c62712196c7f9029e001416c870f02cb089419680d58ff20fbc8a8807198f2110c24780711dae318443180d50e760592196c14f0e1e1fe434790a517164d144268e7d05ce27ac52e917722a2228c61488af0b2e4654311862b03d20cb2112ca6106e6260454584d1253e352463c841b22a2466c34988a3185222bc8b982e503d246b20e9c1d304f2089413182ed0d1e0d72131c26306e50b66002814f0ff20b6409c8b97099a29941b585458a6a2b3c19ec7af067914d63428c1107490cf6236833c899b001416c813908fa053c24886cb02d5124623687af04860cf613b81db0fb64d2c4318575067909de0ed8eb70f1e1e345f58c5d058e15ec2178276884f076c0e5857b16cd0b6623e800503a608ec16c83fd94c21b2c1da42d986c2001c22183731dae218c39d90c4847729dc36581b683a729941b5800714f503261598a68800b053c0028a6d01920a2454181d307ee2b9456987af1946088c55487ed0fde14844d8803503b63adc1c641d3800a053c53680c905122a0c579941315ca035e3d7886301ae219a064c0c907ee053657287af029a0b62064c0c908a62b92064c0c907e500160a7800503a608ec1a08ad714e22a6c52c841b0eba213434a869315d20d0454d8b0d0f2e26841fb870f0ff2088c6148ca30fb63e145fc8aac8477074c1fb8005051218640a7870f0ff208ec1fe8a6506d626240338a8e87fb0ff4549816b2336294463c91510eba227445e842713222a9429086af0999109e284877514d22df458643fd87ee088c3ed87ef10c61a8c354822e84770ff40a741d3800a053c0e98ad7266208ec57443cf899e343a11dc7af19462ab4115c0770281074e23e80050512053c0ea822b06d6074c0b5422b829e0014144847d03aa08ac11d8aa1159e41e40a0423b829e11f40ea81d314a21d744c88aa50a4226cc35789d10ff9074e0e981408457053c28487751d6a2b3c0a78005051211f40ea877508fa007c1e741d5a17e219c1308bcf14fe1ebc6518a75136622b200fc6a90cfe007a0e9c6a90f5e2e1443180d7a3f6115c3ed932f0aaa096c6d4842f07f500160a781d307ee00145388a6518861f6c1118a68800b074c0a7877704560d0456b8a9b000e301c5868a870cfe1e5c5f28cd9158205ec00285cb0d9e337c0ea849101ad08ae0e983f7029e08ec11582d902d508ae11d81d307ee053c00383fd07ee1ddc16c92c315262b3c22b8c07161a19fc3cb8be519b22b0411542d98eee1ebc75a873105b23364560850b04aa4c6c04091cd02d10ff69a88a7f0fb6088a11dc1d3029e1ddc2848eb502d61ddc2848eb515262c343cb8ca2844b297453283b514b60d0c213835c83a7053c3bb835503a629c45328c430fb629a43d78ca302b9074e1aa814f0eee074c1a0844310c605ac3ed87af1d6a20d465184dd0bae0c0c260875b0a75074e1aa814f0eee074c236845309ee089483a823b15d10f3e5e382f30f8a05cc9a5422589ee114c23683cf06aa1ddc02b8659055a0d2c6418225044e18bc285850323f2246c0b783fc89ef11b41e78777104a3364560895901ea035c397816f0a16246a229c7770f5e3ad466c8ac10a16246c0b7934a84772b3c0268a791421074e1aa8777000e29fc3d78eb519b22b042858bc7123647340b4931b02b9053e0a78001003208ec56e875115521d4c52a8a6d0a362a0c2298ae507e62a5c5368a550c96146c54181a503a6) (ReplayFast.packedGroup 6 0x3e8c369870f0ff2260403341c58eea17fc328826f1216014c1e985d129924e0404081ff17a5062e4bc8535151504262cb841d1851030e05a80ad000a1b4c0a787f910e6030c538860f031606ac57d8a590eba07145568d870a422d6464b810b019228fc2958108838b183c1a085ff0eea3e8c55e8685189a302426e8a3f0aae038c711418b8c1e0d040c58aad0eb62d6464b8c0b02161aec0e28abd0d0a311c66b80d904060c9c16b41c5955a148436987f90566071451f8a5901930ac402582691f0e1d1a061c0b5015a00140a780c9076a41e40618a5e819302d405680050ff203241a181e7046641e44be8535153908ce0a782a915f607ec43987af01ae09fc60a41e7815a032405a800503ce0d0c0a7823304b609da0f3c0ad019202d4002814f038a053c0f382a98d720c8a0f3c7af2636035c0f3878d0d4615bc2e641c590e60714229835523f20aa41008c2b05b10aa60e287c50102095415442d986aa1ddc0e28873002e246c2fb8d6d05850ace439852a84ff17f440d85552695096e98d81e70f5e0bbc3c641e7a63621cc00b849f069a079c3e280a884671fe409c80ef8d0a182431280291bcd03260028873015a053c2ff87751f46032435c816b0f5e3dac24b81d10fb61d747cc85170aae137424a8422819300140a780b5015a030e061800508e2053c57d81fb0eea21cc0649099231a100c3cb84b9092e0d4c5eb8d09194e096c27e873681933e8c4398ab50d721ebc635849681871dd416c8fa30a6221cc55a918d0f2e030c83b40b581de02d413f80c9035602b41598233081a0ed41f7842106c238c460c830508fe43746af821302be312a119c2b304fe02b40a7870f0ff20e1c4b88a5d08ba2e4c89386891c3208ca1c3c007056709fc0568005019e053c7d1838684ff02d40568005056625c41da8a5b04fe2984045c68527ca266c758808b109909fe0a78fa304fd0ace00280ad029e134c00383430a76001c15942d787a20492159c77506e6125415982d7071114ee7d180070685134e3fc81b712ea134c29a8a7689a7053c7d180ce89a30b6457244cd86860d021f0ceb10a4a0f820c5c77505b22ba2064c0ad0192062c25dc27f14e1062e1d3818b068741e4181418b800e033e83c8a74819300140a7870f0ff23e8c064818b14e20ed452d8a5d0686033a0c5c0c9000a053c7d180ad0da60e9c0c584918842266a1d3c43b06810326002814f0eea0b640644387836e29dc34284d2864f21cc0e291f91e71033e22e83b512e229849f2884b224e3862056c005029e02b406782db15c9059628384fd23f24d2c93f81731f0205ea067c0ad02ca00140a780cf157a0d044d08a71064e2a6c20d8b3f180e212c34c8ae90f2e1c3c3fc8bc5185e409461485750afa005c16a913b0d92020422b895316850c9e1318ae8819f02b400280cf0a5e29a2176c26314d1033e0b28005029e033c176816b0da61c3c3fc8ab51526106c5cb902d161a301c8a8883b0b3230a41938daf22e6047c44c4327946e30a4172911c85db00140a782db0159055ea0b815685b71ebc81281f9978a005c364822e8323421400b86c903f204640c842d7a296306a137c5ff0bc1033e0a78005015a098c067816504de05ac13bcd87156a2e5c528875d154a181c29094311b5e505c085810902ae28da084c46d10e6080c1e892652502052c08484b684df02b40a7800504c605ac0a78005015a098c067849500aa05943ba85ff0a622ad4439870f20de29443ae8c89146e181c9f28c1b09ba25bc2ad810d0a2e22a476b8b610d460e1c06142638f5e2f1424f8277164a4c6a056c0ad016b02d41a040ad815a03ba127c8730eee0d5408882d8815b059400286d30ff209bc056818b05da0ed20c5c343109612444b88a6114ba296c04192a122a2117426640ad829e02b41da83730606123c0db84c10eb63a4c737816b18c241ec36181b7081a437416b890d03a2392c47340ad8da6053c3fc818b12e2298452d808314be4a8486e93e50a423ac48c48c970eb6227448688fb035e505c462892f082606d42f6884b0a760b6c26f80ad07d9062e36987f90366001c1318b630f5e4b744d18a75049e41ec64b86c30eb614843bb810b282e0c9c1e88157040604940c580d9107e0e14727862684df059400283a709760ed41f78373036e108413744bb868612ec4b88a6114ba296c041845d224e212c86e84cda27606ba25dc6d30923001c1a18a7312ea29dc9f284d31d6206c64258699120e0b941709173223a06c48a88898874f053c1d3848902d50e9e439814f0eea17fc24883a714d112460d9848990e61dd42ff83a785b207ec36486fe86bb1ddc12742d78f5e21cc3bb835522120b643ed81fb10ca115ca06424f8f5e41fc75a4165800a059407781d98a5e2b920b2c00502ca0d045388007150e14bc574416582ca00140a781d90a5e05ac534852f0c321b4c38787f9049e4cec16b430b8eba1d6c523424f8c321b4c38787f922c2017c1279387074e344420184eb05af019c54941d982ca00140a78fa30c321b4c38787f903b225c41da8a5d14b60d0c1ae884b19da11742468599224e0b5c24541d983b20bb61f78303036e108417684c121ba33b44aa875b1d62306414389f883b32d8c003806714e505b63bb8cd882cb00140a7830b01de053c002830b1f461b4c3fc8165081a)))) (q (q (ReplayFast.packedGroup 6 0x110c4314005806a00dc5368005002628ec1d98a97076e29545728005075e21cc1aa811114da0fcc98d8007150611b402e87b30151004e01b8a6d006a00140098f9d14aa00e40298ae5157226641f987f9000e14d416d8a8280a72b943bb87af158205b407a922c807300dc5728037000a00d453680131f3a295400080ab0c9a0fcc54b8007150606740ef87971619004e01b8005075e00d401c801300a6361c0358ae5157229b44cc83f30ff2001c29a8263150501ae43982032502193468b8f0502aa005c07f85f70e021f149964053892a00d201cc0350406004c01b8005075e000432684951b0e1e045728f0502aa0c5407f8d56806f00d400283af010605fc01b8077000a0ebc01a8083006e21cc0bf83550222014c5138a71076a25c40008a671d2e01ac13e91e3190200e435c86c3164e061c5348d57178a0c540578299023900e636980050ff229a401c8a5f0a4226cc5ee8cee8107014c53880350da600143fc811f0106003c6e383bf01ae071452f85210eb626cc0e786c122a2099a06bc0050106003c1df8dc7023e014c53880350da61fe40008a6700d602ac52f85211366073c36091e304cd02ae32681a48107047c0298a71076a25c401a86d3000a1fe400980f70eba02ac06b808314c20e9475892a105da462452d90dd121a230406f86a31c46297c2909171286227e44738a21036a0a0c209836927de0fa206fc053006a48d42448a6881af21cc08f8fa314be035c0e740ab806a21cc00080ab01af1a8c7ac40ab80a600d408f8a71039e125452f4053806a00145b685a500260ebc0298077849e0cda02ec46d01bd014e00283bb16da16940098a350e0a1d3c1dd8389075e21cc5b683550222144c1bd846d146e1e5c98d80a8802721cc1aa949b040652ac00985f70eee00043268702806b014c5798ad3006a28ec536800507662a5c1f9800700b900d60298a6d07e6001401a80771f3a47c41fb8a55029a054203bc03500a6504c57980ab155201dc1448ae51506035c6308ab880ef2b9403b832d157102ae01a805315a62bcc1f98005075e02ac1448a8308da20946518ab9044a2b92055caf31d7e109c55c4035823e014ca098ad315e629b44cc83f3000a2b7438280ab15521d442908ae517f21f6c07781531f3a295401a80071506167443391fb08ae0e320a9cad3000a11f41e38279051208ac54140ef8a3e23e2055cadd28262b4c5798a6d13320fcc0558523152d02ae0008ad315e60fcc0c5828900bb2a0c572847d003e0502029c005075e1fe404a805312e229c453284cb00ba299c055817f144e0d543bb80ef00ae297c15685210eb626cc677826510ce04343a28261140103be002805301561fe4538805d14ce05fc3bb80ef0a123ad419b40ef94ca0ed404a847d0d960c7a055ca65099629c408f80ab039e297a055c7f914e201745338a65000a025423e8ebf07f901761da8971060d014e0028095077601740298a33147e1abc05581cf145902ae00283370d5e00141dd838916da1ddc1aa87af19460c7c3478be080a701740028b6d0776025412a805301562ba45b683bb044204e4567816b0d1e0df2055c005075e02545b6805d00a60eec12a865301561ebc3bb835508da057498d811903ee49540a982970e6102ae02e8053000a02541dd8b6d04aa0d72029c005012a01740b2816b000a2db44088095015609c402e885f02ca0b3402983bb04aa1ddc3fc81b308da04e407783f924c247e40bc83a902f505965b68777077609543fc816506822af415983a682cb1ebc5b6877706aa285c02980ab10be0eec12a82a906d60dcc13f83df02ca19ec0f2427f86e609c405b824304fd0aa61dd8b6d04aa2db43bb87f9055204e4159c0ef02cb059475a42a988fa09da13fcc85041602042be8959158909de003825b847629ea12ac4f71d7e01dc1d38221836609ba03bcebf09ee1ddc1aa87af1d6a2b04398816d0a16256407a82551236088416581692636161c0a7405d800a2db41dd8095000201dc0c58a33147e0e244b48a350d5e1c143a7886706f6115c2898cbf00ba361203bc25b06822b5c556800700ee2a1c0a08ae884b74e6c1dd826f04b62b646c292b706f509be22181cf0605096e003847d03ce050400f8d5083cf42fc53a81cf93661ff20c5c77b1d9d053e3d7931b106903467c88cf8818719fc55840b58f8a357404040ad8a420322002c0ad000a053c06183f314da02d454b80d120362ae2068c0d115e502d60618af3016a02b4002814f0d72062c55c854b07e62ae43428a6d271a21cc7118203064e079c0e78ae508e21dd43d78eb7069e1cdc28384fd1849079e3ba84d0831702b40618af3000a053c068cfa309c5030e05680050da6053c38787f90186079c26684bb04b6062c603868501a22af212dc70f0ff2096c4d08a9b155a106c307875b0a42213442586890d162d6460586bb04de229c486809311ce25447c2839084df3d0c7c28c2884b708cc30c86d30e1e1fe4068c0d11dbe019a068c41b1a8e301c58684eb294645447908689118e034444b4233a0f22a220f3c0c3015a00140a7870f0a623e8c0f38a71076a297453086850d724f944cd8c4d1dae117c23083e083cf3e8c0f383411536406c55e41e79f46079c20683ef06e61ae44cd8eb10a2a218c22f84610a4a1cec28788a683cf1fe47d1818b2036) (ReplayFast.packedGroup 6 0x2a202fc05f027102c604c914f00d502bea058163101501ae00483bb16da007c029806b147e02bc0768ae8815f01ac00480990eaa2b84054c7051f5d023e0fc8bc513c60ae2035c00900a60eec5b68099075e007c29980f5003e11b40008a3515b202c410181f90d460d14477803913c62a8a029c43b001202643aa801f000a1f740298c730d861b045b6847d000e144c02d886514ea0ad44564053800e3eda004c005001214640048099003e29c45b78005022e3a8c43181bf14d202a4360803b88ae0f7c23e80df115a36d43cb8bc5283e005c2ba8179269500260548099003e00ec23e86d307be453c6a3875505e2419423689a111ce225c44d8909116e247c0048a5900a62d847be8885056e01ac234808f0d6e243419782690625023e4d0875519562d64486832f077901ae307808f0d76056c2b2866c80a71f6c7798bcb1b721aec5ea8cab13760b045568abd0c960a42004cd4720ca1d5417880191342227c46c889b11ce183c387827900a62d84103801b001209040358385147e02f402d806f992e2ab2029c7db1de62f2c35d8cab13762ab47d18138807701bc4d080f714b20264832875501520064387801f08da014c55e93c9205a416c06b889700da226c48e80af1efa2d8410388850d7e2cbc0a1838309e6211c6309431037a00ea057c7db1de62f2c97581ab01cd01be07b80990152006400f800516de1f743aa83df0e1e1b4c23e80af01e2479c3ee8863037e1d5408e8115107e0d947588b6100dd04763ee8863037e419404888e70f3e3ac46da88ac81231f7443181bf1212119c1869409012103c68328755149225b4816905b16c203fa057c7dd10c606fc3518457015e03c40588fa313222a9451b92bd1d622d846fe8d2681ef007c04c8019015203d44d0827920ca1d54387846d00a62af482d80f716c24a8407fc89f1136236410390c50e1a1afc120838481ef1f6c77992eb03f1014e236801f1f462ba455680b100a6148435187db1f3103d65b787dd10c606fc13c90650eaa0f7c369847d01e204e45cb80d711da24240b184670d820aec95083bc81e31f7443181bf0d46115c0588fa3154a4af4186817681af419482d902d11cd02a600c8099003e00140548971022e29c452d8ea316de218c22b846508c61b045b084c714c23e8c52f852117f2349c3a3870d02161214132941d075902a604c801f0da611f43aa800720ca2d8c54390390fba2dbc43186c3115a43d4186876b0e8e20fc29081150779026623e800514d602645b680a900320f7c06b8a3915de3ac457180f5000a007c5778eb108da0f7c23e80f125ca4574077c0df03f1039e5e2801681bf0f7c17f92eb115a32b206bc00514d602645b680a90032265400f820301ae2adc29a8ae305d210bc2168fe7178a30d206bc00514d62db400c801f015f19341018bad05d102660028a6b003e037c1dd8a390132016c553800715022bbc83c80ee8133001453580df077628e400f800115b619340038ae3150211b4577809901ae1bbc05886a3015d037e13c8005132a29ac00f86d308fa006438780071502037c51c80f70272039c29a902d15de4b9475893e5183603fc08e875b0a42055a08ec4f3112a247409988d1294903fe25f85251e521914351810b168609c458e40f7800a2bbc00280df147229ac003801908fa3ac407880f5847a1fa483b40f1800a2a0400f847d1f462c9455389b315c62f1424f801701620bfc35188ad10cd037e0028aef000a29ac0038a810032265400f80df027214d4077cae301db0f6c1018c3f1fce10bc07840df800a29ac0038019003e193476980d7954e2a042368bc30d4641e40588ae2815f333c4318bc50fb64bac00b40ab8d861194433406b913e226c46c806a803f007c01a406b848246a4442401f800a05c403b800502e201ac23e80af02fe0a2400f906525ee4cec6098e530fa2293451988630d822d843618b57115a045487a830d122a024200fc06b02fe0a24002817108fa2b448d3801f01561b2c55b40af800a01ac5c18279000a05c4035847d015e001c83292f72676304c72987d110c6017436086c30a6222b418680910e8620fc08a40af803201ac002847d15a2001c00f8a81258e333c43186cb01da29e478d406b800a01ac00940a9800e2a02035c06b000a05c40548b6d00ed02a6002817100d60a2423e80a914ca26247298ad10fa229344318b6f0d861b044568e0904d239848328b610e8e14dc5ab8115012102a600281710152047c23e80af1826001422092c70b1902be08f847d173e304c055c00500324b1c66788630fb6014a054c00502e201ac60991a681072dbc1b8406b800a05c4035807794d63db4639406b806a00140b8827908fa01ac03b83df010626247298ad10fa231cc02e86c30d8214c475f906525ee04e4456902d0121020e01a807707be01ac002817104f2047c23e808327622e7c02e87db25fa4bdc029831102721a3c634408388fa3afc365813880ef01ac0028171023e11f403b8ebf04ed01de00381e680d700140b8847d000206b401a8007003e13643578c43199e15043ed80ed02f205ec2be840f09b608242e786ce80bb4bdc43181bf258e176c15a817680a711b45ea82c100721ee42858575067e16a201cc449269500de0028b97205a394c56887d11f12419404881ae806b0014009c17108aa)) (q (ReplayFast.packedGroup 6 0x320408a813725ba02bc53b413780020f2423e8db11aae187c514823d178a52ac08ed257022f15d4512820b072d04564ba8a7b217e2e9465f8235115903fe00390991ec2425a07bc6090d0a425c83980dd0b3503d60008f3b10e60f2408887971b0a03c698d883681db1d3c382827d1092212c8ed84151b26139c44b861b1669035e17e8a7b086229cc4fe8be681634a9c9b240778002094c124835a80df27bc037840b17263cac22e848b091a1a2c344913b11ce2732037c00103fa2a4431a8ada80cf1d245438a7b14fa28a46659069093631e48cd81e913fa228c1d540478cfe2a7a01bcae9159e09f40684035909a19fc345898915ae0784566401b89b225d45438a7d0ff200fa00cc979152229cc54d8a8f0e9e3c3a003c36d000100168bb828b035d000600380191572001c1f98001152e00145758af30fba29b44cc80d72776377c81c890c8033001c579800515d61f7421c803500021024002800110c641dc3518fa3041219cc7fb93a90df1001e01a80050002001c1a0867114e22bbc4d08a9b161e1d5420d884d20ca2c343cf800f00322af434c889b16c203fc1038f7d076100660008671000a2bbc4d08a9b14e20d0420d8755109a4194586879f001e006408a8f5103e60d9419c833110f900660008a9b14e2001457787550ce226841a0841b109a4194586879f001e2d8430c80190da6226c4b082070c1e4e0c00d80d9017a2c04037400f808e0dd40ca88e6800f00140008037000e103427283b507de0dc422a824706e5001e01b80050002001c2d2800f12e2045c5358ea314c23724758905b04be2192003c037016203b401a86d320ca1f743aa8b6f10c6001c20d8c07161a4544275859900ee45dc06b890709ea019a003cb6f0eaa001c000897915164a8408e40ed806a1b4c0028001132a2a5455b841b1d624f940d88c06816300140008971022e29745358ea314c237245b7845f20b645dc0be406799023e944468ed8806f00d40028001006e13941b8845500322dbc43184210d461ae40b582090ce63cd45e281f90afa05cc2aa90f7168611146d24037800a00dc5358a691d46000452e803516de218c22b845d0d46296c28c8209178a07e4339857d25d60b1c0b98b430f0a3694222844c806f186401a86d30002169401b841b00ce41946038b0d09d6166403bc41b10764eec3ee8755061e01dc4b083391ea1019e00085a500321c3c0334037800a0004058821d0b4a006401a8fa3006d02c600085a500321c3c30c80350da6001413c8fa32762001c01b841b180e2c3441d84eb0b3227c422f806720ca1f7403bc30f12c2045441f83630ed632047474067883613ac0334037800a000401a8a9514e608cc5448a9316de40e44d9845701dd00d60028171016200140b8803500ee00dc07b80f4812b0ce4035c06b1e3a0ef203bc00500ed00de00281710002025401b801901da2b448a78c730d462afa076c001012a006400292f708ae1abc70e84c91cc500de0028171023e00d407880370a6203b403b80f7800a000404a929f20ca03dc81c91e70f3e2a3c4838ab081e300140b880770c32000404a8005023e05c409b80ed01e23c54832813b13122a3c729907906723e946038f51181904ee002800118861abc1258fa10692272209bc001012a3afc00c4037800a01dc0008005006e08dc621868f1e3500de01b8ab081ef310c4f58f1a81eb00040028ad1152a421c55b40f1800a05c4076800527623c5400089b303924eec0bb40ed800a4b1c0e78aa681cf00c457940bf885a3552000c00500022bcc57587dd017e1ae44ab40bf800229b4002851b150610e405f8ae5007203863dc8575178a30ba01cd1f9167200e206fc7b9027502fe0008af30163001467e40a988ca25fa035c0a9009601aca69884d032a06644804099947235c430786b9105e2e84058406ba072012c04c806b11ce3084486886521ea02fa035c6c300d502c613088ac815f4a840d740a98f420cd442582e30b8502663cf85e31092165436c408f8b6a2612035cf1710cd016e5c5898080771f6c621401fa07a24347c988e6801348141788c328003016c0048001000a105a000c0090002001401d400180120ed40008389077600141b881b704f200643aa801f0da611f422a834110c6219486e81bf2072017c451830311d6249c7d180af06e641142f440018002016e002800900770dc43aa801f08aa0d044318865037e1ae401d4001800a002420b800906820004035800506e21d5400f805b060626cc8a784a9007740e401d816a8003001400481ed08aa00046dd83028003002400283710002007c0358137068205ac8a7808e80d700241a08009036e01ac0028371003e09e402d805f060501ae00481ed0e0a0ed41b0800506e211541a0884300a71d54240863b10c50026029801f01321d540028a7114d200247518c73229e1b0c360803b10c9002600f8053000a11d404c8a7114d2002452d80a902fe080c035914f0c9a001423a8a711d7e2f1452f878317fe359c477406b92e201ac53040a992e209e402f8a5f00b63e8c18f806b9d6231cc36184c680bf1d544d990dd02ed014e04c87550012007c5b683b9077601ac02980b1134228fc30780a915c2016c5748aad0a4232ac64b90651a8e2d64a0b86bb02160b7458e870b04ca1d1c3ed87e1221e038402f40a98eaa) (q (ReplayFast.packedGroup 6 0x27dc57e84970a0e0d342e385a90b921fda0a2c0011e760f246d887c513ee142c9f385a91a3618da059c0010792006c0c6847d023a02446c3865301661ebc01291b9027601ec21f91c9221615f49cf413b800202bc4fb40258002009400089f7079202bc2ba8a25245502ce0e98ace81231dd4099865500aa2a34000813300aa1dd41e4921913ee4b8480584fd0ac202cc048872e826f00041e48775211a1eec75a82f3010213f490c8fbe826700041e487751591047600083c91b621f144fb850b19464f3208ac57d135903c600083c900f610fc2c090a120b102be03f8fe70aea4722048c8270279011e003804680eb001c23e801b015e29dc9f28075231a13e484c407580ea02bc53b92a127ca11f411d897501e22a045b7804911ce0242078c00108fa08ec53d8a7f0912268c3518f3b20d902be75880af00021b4c03a847d1f4629d498c8521136628a40788a810fba2dbc0c4874681e300043fc818d0192290a057c47d217e31cc0ea8a8080eb00043ae875514860634540405180022da488540498fba456a00dc051003610340db834103da0fbc210870516de0dc471e8c9f09221a8c22187db02d602bc01ac001041215f42ba86d523961ed473a809a8037014400d89a1150e2b8454d87050e9e2e4c74d905f1e5609f401a93c9157a41cc34c8b5b00f2225c4a685eb141100d600d8ae100a21d3c382827d150e2a6c19d905f17263a6c4d08035009202243078b590d16254442190730bd6225c1b4887e809300043698619150e2a6c795879720be2bbc382827d1d3626844b09319178a061c8938199032a3d4451f8457026604b41958049021601d4556852100962eec52c826516f101d6000931900de17fc32580591c5e3b547e7881308a100d60008ae10e9e1c1413e8f2b17263a6c20589a115ae00d47c88e7100f2225c45c80751e5e437c51f8eed1b8214845564075917e1c1422c8919121a149c5ad8bbb0c8e210450e81b500e9006e028801b272e2dbc9cb898d14fa2a4406580f126c903de5b78b93019603c67958053a2761664614401b80a21c143a7874904fa478c00d805301561e2c7c780cb1515014e53992dd14ee45dc6768e5e80370004028874f0e0a32048f1827d0e92006c06880ab121a1e2c4718415109a06640c7819500a64c640658a2b025a043407888410c7a3c241f68219177503c6382884320e6087c4e283eb0e82218432040cb88ba449a029ca8f028a449a00dc0010c3201443a787051902478c13e874920d229cc00d8ced114e1e2c48b841f109a1a540cc8f51032a29ec98c8a290266240414382810e42433c38c405180a207b43828341036e103402980af86e6123c046c84320e61d3c3828c8106d24624a0190dd05f20c02029c00100a207b43a78705068232040568053068641dc325816b08aa18d4046405380a207b43a783410e0a320405681b721ba02ac453840d015e11541b88b6100a6210c839829c815f03b40b540ad800206dc1a080ab21ba0f246d881ed0e0a1034221816b09c2218c6ab87db015a183c69f884320e6149406540ad80020f24057809f18ca4b8203ac21907d901be000864b06ed0146000847d079201445708a7d131a01bc55986cb0116181c5668eb11f1e437405581af098e0b542098adb10962b6479d879700ea495c04094ab0d8e0b0a03ac8730aea1e342d4931b10d2144436481fb24922c0a037c05114fa01d45709079154611f4056864b0d722634431806f15b2407c046c873011902b600386b9131a2b3433f88d680eb00041e48db100a229f4570847d00ea437475880ab11f624e407880f7015a2b6a07bc00118e62b6435182090afa15d4a4991ca81e304ec56c40ad80021b4c30c83c9029a495c424884b0b0a105434d4075800e263453e8ae1159a4aac62187db0fce1fa456c901f1aae32fc46b80ab0d264a6c16a8be880a3001c08a87050e9e1d2413e805100ea4f2455e907310864a4c7c78369112e236c5ad831b123e2cd407b898e80eb0004028874f0e921c145748075023a02b45778799174e0dfc42540ad80020f246d888731e76187c6ab8a3f105e2d64056811101e102b6000861f147e21cc3fc86d306aa296404680ad155904763698ae90c3209f40768aef18fa1e6474d8d93109503b60008bc529560f246d88d57023901d600083c915d236c40b88ad71aae51241e780af2432027c97080810b6e3bd403a40af822e0002028c74f0e0a09f43a481150a66478c02880af014e4b947c781ae815f00043a7870504fa478c06880af20d207f40768d8501ea3cec1aa8353026e054e7c780ab0f1504de0fe874f20d21c1413e80d101da1e5c64091e3149202ac593890d030e10544718081109a15d40c785a90f1a13743ed8f7d06023c22057cab11f1202ba028c0010e9e1d240fe90690e0a09f406880ed1b0a1e5c64091e30792014498c8bc50276053425880ab164e10544268199032a04b4085810d075a04dca0f8575013d05360008d85178a0f2407a9257069a15d46134051800207f4382874f1902478c8348533079202ac59388a711f61054449892f109a17b40cc8195027601445508e1b2799014600085311b8228cc09681330216043402883ad04f204da09dc457295614f4433413784ca4204670820f1389045623e84d912ea2a1c3fc87050e9e41a413e8a7f23c6) (ReplayFast.packedGroup 6 0x6c3d787f9000a1c3c6518d5f001e528c8a888fb1292018407b8f2b00c601943d440618f5e328c067400f800a007c1194005803e006c030800513422a1c54d817115de102c369875517263cac77881470f3e003c5b080a1157a4f2434c8b09117e22dc59a80b9107e1c341f383ed10fe09140da8ecb130624fa050caef0f3e1e5c0b886d3134218647d18961155a061c7a88521026a200c699400580c2007c00d870f0142479c0ad800501ee05f20c4c0010e961d743aa8e0f14a505f67c78a9516de416c7788169a07225ca002ca7325ba2a048a8800482b73c6c6bd40a18002006c00f80610812387435180a11f464c6410486731fee042e6f986fe81434b1c3ee935080c3007c00d806102fa0284543810b15d1044e22d91348217000454d840b157a26843fc870f17ea05249e48a5906162ab44258b93192e166434c810b185244ec19982e508ae0a348c78265071628fa062c3f50101028600080a10eb6044c050875d0e9605f4030801f0036052452880010292095c3ea8ee706be1cdc0838d6e814300040be80610ff2007c00d870f23ce02845fa814902b6047c0b480f721ba2a245458eb101561484a188e932542288404988a3112e031c06288e90826153c0c1c3ed0172212a0b4c6d3003e29cc4d192dd14ee33b48a891770d82397c0a7c89d23ee45ca0a4c0010bfe1dd43d780df1d6a1eec0a4873109fa0204128939f178a05a400b874d029d028600f801b0e1e4e84050417d80c2007c0be817f950e2a6c1628b9282fb007c1fb80610036000417e93510f2e1f6c89e8bf50f1e1e3416f92790eea3ae2030c0010ff2006c03086d31f464c640be8aad147e1d6c2908e1114b2012c985853f019216cc2d88f9882fb0004030931900363e8c3fc8e11003e006c387830b02b74cec369815b21ba03dc5228a2b15123ac40558521056103de22e80f682b71b4c5398a43145229d46769151009614840a2ceb113f1018600f801b00c200045438a9b1c2229643ae8b931e562ba43cb8ad70d2a1a4c54d89a107ee1fe438782231852328c3ed9173155a1b5c7cd411383062a92050ca7f132203dc54940618036007c1fb93510fb6088c89e401f803e0d0403080a1017b453c1b840a1803e018400d80a1017a0d0409b8342817b0dcc1a0824306d5028600d8011003e0d04030836b0d52006c0ab860f086d0186000801f068206dc00d806108aa0dc44318b6f0d46115c1e4844302d6058c045921913ee4b84181820127964f5c116805f07120cac2e1408b8002037c90c89f72216067c33940618002006c00f807500c23cec09b8303091e4462030c001031a0244221848f086d007e00d801f00c2022c0508abd00a34264201805081432ba40b8809780020f246d8816513ed022e0008061003e025c55e86090d0a006c0c68a590eba1fe454389a10e1e022c3698137155a3134623852109be505c5ac8d3d28621aec05e80c90225025e00f801b00c2004456b81570345018600080a1003e2bbc5438ef10eaa05c436989a10036025c55e8f8f20b62c24473893b028a14c42908c6128622ba40de816317961b1490c806121421e0c8a04145803e006c0508097157a05c45778a871f1e2684778905b1136245c0a2816315d10556673823e828b0004387921913ee4b84885825101b24e7c0a184bf09e5025e0008171012e2ba40b189f68143000400f801b0ff22a1c38780750116055479d93c922322ab2045c001157a2684162884d1092100c20a84132216036430e862a80eb051408e401f82b6007c0508075003605f48f389ef01162ada0bec001079236c44fb8d3902cb142c03f87b900b204d20b1c07d02c5056e000801f014201d400d83c902b6059403e807b087e4f2c88591b902f31fcc9cf81790afa28920bccacb199d05b6000857d190d0596000801b00ea028400f815b13ee16148f3815d02c702bc2ba81631fce507a0b1c0a30d8e45bc0e5415d95c62ad499c8ef11f1e36bc4b9415b80021b4c30c8fa32632025c4fb85850a164cec09a87971092212c2098d92826b000480682bf0e69007e050847d003e41dc7298b9f1dbe011a00fc0010142101403a801b079203c44fb801f23ce03a47f380af0aea1e3491590111b2e4c440e540e9999e4b1c13a8ace803f00042c292f708c6119430c850b279a3afc99d80b30f2e3f9c4258ccf082a104c963801f12c22122059c0010a1618dc3178bc727ce154c074809a8143006c059815b02ba00040ad88731e7604dc050800100fa01ec1008c98814300040ad81371e760f2443987c513ee028483686a310c61f6c418872b072e0e4c06c8135212e047c0e78a9c814300044fb87c502b604dc0c693e7040a000479d83c920da16a42b985cb2956196c050804316e904de0008f3b079206343ba813300aa04dc03e843f2016495c27e94ab0a52156a0aec01b0023000443983c91e7636c43e289f70a164f9c31b85a9013615ac39a94ab071e12dc25a81fb0021056e4cd907710c20474000818d08fa0244307942927fa2e2c023415780020f246d889c682ab053409b40978002080421f8103035218dc0e080968167000400d80b310e63cec0a2814d0f8a04dc83686a30d8e1b2443194ab002e1f6c1a6832506420ca20a6c00110e60f2403e820124ae2c54a554137800206340998055026e1dd479d88730f8a))))) (q (q (q (ReplayFast.packedGroup 6 0x293c0fe8a428353000443990e500de00846cd882d24324bbc885416d8002009479d809110e61fe408f861f040605b40cf8aad136e2af20cfd1e7074a41e454e416d892a0092048c001006e009400283af1e7605340b0810502da067c0d180910f8a4b443ed8bf320d902460008f3b10e61e0407a8090833f00141d7816101da52a20b6c005006e0ebc0128161026e05b40d1819f034b293c1e18a34834700040b0814d10e60d341a9811d01022c0c05d84a7002e15b49c781ca833f001c883816d0e9221cc3698005075e03d408888491096066c2018083096a186c34b8473295604742e992b714fe294413e884320e60f0c1b4831a82db0004325806f0c5e18cc28292ee82c3000479d887304064a0437f811d8d8e1002067c74f019e1d240fe4037800206341aa802510e600141d780f5022200dc0b08ae102da2af4601811d155905b6000818d15c23cec1d786351b62192c5568dbb06aa1f6c9688d5715d10586000818d06aa03d4439884b08060e8422b899a806f00dc012411d8bbe344a01bc001031a0d5407a8f3b10e6047401b884b080641b40b083a0806f00047b58873006e168468f83a1178252aa048c84b0806024201bc14d006d058636394aa823b000400283af023a06341aa80f50da618640ce809f273616143a488491096364c20982e311fa29f208ec35504060cf2082ca59078628fa048c83922ae12d2041c7491a62070a01bcf830001009623e8005004a00dc04880830a3a354407dcb9f008e0f0c4b64091a20e1d2402686a50cfe343c02386dd15c2164c38283ce809b2b3453d81ef02c100de0008025031a00dc4d08ad715c21c1432183ce806f0004012818d06aa09e423e8037159a29ec4c487050e9e183c35c884310ce3ac4839836908ca118c10b4037809a011c3a58748804b0014082803714b20f0c51f8091023a04cc6c38653004a2ba2048cad7150e29647c88005078628fc570818f0e0a158c9e48abd258203ec42140378002041423e8005075e00dc08e809102fa46e40e980b780021ebc09d843f072a05b49cf4091820a00dc08e80910ca6361c23e811f004a2b3c35792c50b1900de082847d000a441c3a480b702fa00dc11d809d07863c3c52740378002001408280b702fa441c3a483af1b62067c08b92b714fe027401b83c3149d045e0008d57022d067e0008db124324b84040839506a6093409e809b0aee289208cce550f1502de082818f000a0ebc07b819f00fa01fc3d985751b42321498d80b70232150a0cfc0012432067c2be839319b650f20c7c001000a16dca3b840324323bd44258797190a12f2082c001000a0ebc0c68105159a2b5c53d89890e9e3954055878b1f1e2ac40c78166820b00040c68005075e04145708a870e0a1d3c7c8827d0346059c51f93c9058a2af4960907313c2311a0d1c001000e268413c847d023e01141e28aad11f230dc4734105800206341aa8005075e06540b380f7020a01f403f87b30aea277c8e44105800248640cf857d0af652ac1ca84b3200a16040828738833f000490c8a250729059e000819d0cb2059c9e6419d8002027c1aa85050c6e067c1c782a704e2067404d419f8002027c2828637191e06762b88a24832b001c13c847d000a047c1e288f711fe233c0c7823b1a8a3e440f58bb321ba228a0c7c001008a16dca3b8403087a092442593cd0f2e36147bc91c8813b35147c88969146a31e404e418b8eea34120beca4d078628ca0b0c1e115ad057e2fa87ed1069055e95080c88013528c00440c98c0e06ba028c0510191032e0648b550195051e0b880cb173e2622098c0011bda18da089c0070ec6361456c8ab5154a2ff408940c993020322042cabd1fc60212061c6850185044e2768bde81932af40648a7681f741cc1b488da81ef12bc69740cb82e2011c53d89ef15a103264f78ab6817721cc0fd86c9160502e698c8000815326541d28ab6814304c4568408382ae024200fc52116b2007a032c6370a062562031d2750001007e41780c880370e94517400f84fa1092002c01f000a0d042108083001e00141a0801f0921003e0028341003e10840db801b001e00041b987f907de0d0403081d10eba437471e8c9f175605ac3ed8f3518ba1e3422185750d5e02ac0a4830309821434a1882b127ce02ec510406180c20002007c0050682007c21083ef036e003c00d406197ea05aa007c0010ff20d0470881d10eba437471e8bab02d63cd465184430606130435780ab26320ac41c440058002007c002800f00c226845438a9b02e22bbc2058b9305e21a2c3428abd1de2051c98c8897147e044c5ac88a280c3003c002801f00361c3c030806308ba2dbc4ca80f680c725d4540875516de0bc46e4845f061d0186539897913de2a52007c005003e006c0078a871536102c03090991579018600089a10ff21c3c7088a590eba2e4c33f86890d162b5c79593191f4628fc556804b1852014e19982e50525003e007800500a629fc22e80cb1e562e4c6af80a921ba44ec2cc929c80a7003c00f8a92801f1fe4002801f00361c3c007806100c6117420580cb21323cac5c9898100a5018e002897514ee1a14304884d1092107420f8d5f29464544187889d0546165c462862902c1018653989791516124c304884d1092104c20a8c290546357c05490dd02be0f8c07d88a6801f) (ReplayFast.packedGroup 6 0x944a0092de815f000404b8005075e36c44fb850b279a000404b80050032010402f810502fa0ebc6d889f7003a11f407d80b31fce0bea04bc041000a017c0828019003a4b541e1886e80bf010400c8005075e00dc6c380970026000400c8041000a0ebc01b8d87012e017c20287830b6e03c48b2900c812f0004101909a80bf0064009811f003211f40208147031d017624e8aac8083000413c801900ba01040db834106e2017c18b83028083000404b805d2142486402080518b0a0064028816323ce2ba40ae8a7e812f000402e90a1243210fc201804100323e8c04b850b026a1e5c425816a80bb09e400c84d915f20174055c0a70e92181c0558341011b07b4382808c8157001c3038af92542024c5708aef174e1c1406d827d20e62332049caf90e9236bc05584c702322b6a02ec001000a00640208af9075e36c404f807f00b202bc000801915f2027c0208005075e36c403f80590efa136402e8057089e2e043a48585096204945748ae1155a2bbc0498dbb1de21f843ef81ef105e30ca092c00100322be404f8041000a0ebc6d8807f00b21df426c805d00ae113c5c087490c321b4c24e812525fa4adc2148ad912064c3c83b81c2824b41e4049c001013e15d410481dd023a1bac8d0405d8002001c13c847d023e011498c83c5014e23fc02e8092815f115426084808127112c570405d9b5e02ac86e8092808300040928019080a05c413c847d000a0ebc0a593b102a6428407892190cb201048dc805d08aa4bf406580ae8083142c020813482a70004092814b00324ec402b817104f211f40d6877d089e017432c84550d96029c5c0809e8297000418b8001003205c423e8af9035a1d240a586af199e138436580a7013e14142ba82f482971aa402384e0824b000400c80452762047c0b88279024a428470f840304de017472990bd1e3504960008019008a047c0b881ad032a09ba07ec0010b464f3206bd321000100961d28047156100760e883c3071100660128005003200741148d19017202b4000800504520ebc06b814b0e960c2c3ae908d22360bcc5228a43010203f40ff812512b2062c3cb8f2a8297001411480d7023e1fe48f38eb102a60efc8a88a4902fe0e940a58a4682a7001475891e70452035c08f86d30ff229cc5458a4521ba02ac1d286072542024c44e890d11d223140a58a890a4250c48b889f9144206d4473828306d2104c0c18744829700043ba85ff0ca20bcc0a4911b275e02043518e7e81af479c0028eb101ae0efc676915114862924527890d1e564a8403c40d79d6229cc5488a8b1caa43740559069254230ca017c3bf149100760008019004a00141d78279003a0d041f783c107124c643ea806306e60c0c26081ed27363ac44d992210e0a0b7200ec025000a0ebc00e802f019e035c3a780630161035e000800501ae2fd430240d7a3ce001406b83c114e62a445458e5502a5035e8f38a29145628d45178e55029500be000801d04f2006401287f9000a0ebc08f87d500c64e6c36980d715c22ab49e48abd0a4250c43828c0b16b63d0c01740d7a3ce035c8a8816d15662a8c6d7817e82db45443828c8102da05fe3698ced04f505b624d91e7153a052e950812999da1e2a06bca89000e29cc5488a8b0e0a2d3c5fe8e551f1e2d943c58c3912e600341098867037227d200ec0010032009400293191c220074068c74f016328d41e08a90803b0004002802500324c640678e1101621d2400e83c114e607f454840b1800200141d78e11263209e403280b10301033e2e08a9a81631b4c3fc800501620f048a88a2901560b3a058c6d30ff200145398a91145643740558eb10a4236ec4fc86050fb604a4a23803480cb000498c864b06ee3f74138824900b20d441534019804a001400c8065015b0fbc1df81d080cb001401280191a320084032409d948a29346388a4880cf1e343c782df0aea15ec300927880cb00146948a8f0d962a2a010c001000a08a41d781010b6e51dc17b829b0b02008475f922b1b0e01940a540218002001411485b7083204041d789e70042185a00cc02500320d041b58421174900660128005075e027400080ad004a0014708804d2736370400c83c1055d0136000874900ce013491f85b6815b009400283af015a027604e80630e9e02c204ec001004a05fc04e80b117ea44f204ec2fd23ce1c143d287a31996320406b80d115623e240464067800a00641e08067147e027451940ad800200940028e11012200641e08a3f145237fc5194091800237042db94770832094c2238080804b00141d780250682033c1c483c303a202b4181809120f200041aa887302223cec0a6816b026f4c6c6ab8836815b009400280cf07120f0c0e88355075e024443981111a264c6c0b540918002009400280cf07120f0c0e8818d03da1c141a0840d08fa1fe41b58c79015a02441b940ad800200941b58341000a033c1c483c303a2063463c80ac819f009400283af019e0c0c1a0813720f2058209bc025019e048608f826f0681033e3fc8133092a07b43828341081a11f41b5803706e631e4048c44302422e9201bcdc10001009604880370ff200140b68105026e0094307819f07861ae4600402582da00dc09b8005020a02440128011019e069209bc005006e05b40828055012200943fc8137220e06a43a4801b0786)) (q (ReplayFast.packedGroup 6 0x14bc6c2884b03362ad434b8ad9000e441c6c2884b256e1d2400283df04fa04a4212401980061fe408f8019004a02340078019014b000408094770b6e3bd4201884b0f2e36146468636804b1fe400780190e7a03540528003023e2b8452c8a9b1a32009206ac00f019b00040808005079a16dc4f3840300a202ae6c2884a8033003c00187f9023e0064570831914b22a6c68c8037004b2b5ca2489a1058a2af42508fe9109a45dc03c8897112224a4066871b046226f43114019801e02ac3fc80d50186000c08f91070032009206ac001000a032e2db8c3b21f902ae01b80a480ff1b2c54740258e922a2c5248ab31562466c8ef8563289201fc3c5400f804a003c1a080ab0196000498c83730c121ae421b40cb80021f54055c00f0682047c13780ab001f000401287f9023e003c98c80cb015e000498c87f9023e067a065c027001d02be4d083a51579009e3ea8000801f003c00183f7004a1fe408f8027011b030c00c808d1579009e000800528ee16dc20190fd109603f442687970cfe0a7c3ed84988033182400c400f800200940018dc10a6209e43fc811f004e003a012c005004a02bc05fc52f02d502be09080ab80020dac0018dc106e6020e06a8340804b0004002802526321b4c3ea939b00f636144258d2f256e2b640fa808280f7076c5e2819080a300040ed8050804b0094002807b1c4a029601080f6812300041248b90804300140ed9085004200ba046d39b0e922a2c5598a9d156234c424d944916ca466c6658b2700ff27f4368407b800204042db8e4d21fa0e8c31b8d6f09fe05ea028c2c9230643f43d98c84804b00040018dc10ef614c413c87f91022003c02882bd07ee0094a19405f8e9e4a9a02dcc711525009600281db004a000400290fd0bf600140ed87b30aea20c4a1d81ca80a3001c08f874900a22b8416293c909424a843d29019188e036c44d80c12261014601080f7005f00140ed802587f6115c23c8867002e1a8c10640218002001420190fd07464e52007ca8b13022af45598ab10d5e00fc43390690906118422f8bf10dc5000e00083d7000a10ac007839501b25194980802506e60084001805080430004012800526020dcc00783d708560e5406c94650042000e3558002804b0004002842b001e51943558001004a00ba028c00107ae0014215800f072a2d24079805104062c9465a849f0ace005a028c001005f0014215800f28ca00ba012c001001e0f5c002842b072a0364a32930108fa047c3fc80210d56009484b89808043003c002813300022d241eb842b072a498c03f80f30a0215c426d927f194a14b2007c001000a003c3558020805f101400083d7085611b425a85bf24fd003e017800f0002011418181ed08aa36ea017c001001e01140029301027211f408f802f01521a14304800507be31f4311898d154613a407f87a1231900be000800f008a0014980813904f200bc697930f0d32044a017c0050042080c000842b17de07e2010c001000a11f49808097001f0084007802e809b0004002842b06dd00be000800526020dcc1a0847d07be1aac2218eb118aa218c43381bb0fd222b2012c3a5004a2af2007c001000a00841eb9301085611f423686ab220e003c05f8d0904ba0e4a007c0070e9200141ef8d851a5e4adc42592a71d36066c007402180020014980804508560f5c18e81390ff2047c09080272496076c6c290a5159d00763a78ab28033188c01683a48027000442591850e3d00160028013003a0134010802f003201440568d1903121f7463991e70d861b04263905b0092219412f8a72809b0014009801d1a320064026402f805e2a2a028ca95077e294a026c0ad094a0efc43740218026008400ec001002600141d7801d00a2013477390a10832069c881805b0a1a3ab4302405b80020c5c026405180020014009801d075e013412b8ee7062e42841af86a70206015c04d8df9053501360028013003a0064020c0cf094a0f04258401d8002004c00c801d0082095c773855d06be036439a84dd2692050c0ad8e1d0c4e1a8c30482088083007413c801909b22be4055401d8002047c00980191c3e4c646e08763004609bc026809080270004009805f000a0104052805b00a20ebc04691b9003202bc00e810523ce3bc47c7905b13de01ec0b181692671029652483c3145d01ee00089f7243201ec0bc910a80b7001451483c3148501460008005075e0064020805f011a004c8dc840501e205f400e810508fa032c12d813b00b603a2009c01900a20d0404680b30026138435c816302d5014604680b3014a017c02840b3800227dc03d943c814b0004046805f08fa00640b8840501e227dc03f85850166479c052825b01d23f9c4f78c5a814b010400c80a50b560d6400c840502e2017c00283af23ce4bdc22b84b50806212c42687a1086211944b984c71f222ac2059cab70d962b42057ca390786294a046c0af0da6017c0208019000a13640538d8923ce181c046834114b22b845778f8f06f22e9c38285630f320a145ad8093847e2032046c607011a3e3c04940af80be006423e809782e206b405386af0d96138202fc001008200141d7805f020a015400e8db1012e27dc05780b300321dcc28585850f06059453f9339199e2b8c23284631de211ac4258af7291902ce000864b0bf220b40378ec71b36) (q (ReplayFast.packedGroup 6 0xd02027c019001e016c1b981ed06e2000c1f7840d023e0d0404180ad03a20ce49dd848f1b5e33b445388a311262ddc7d684ed0e36013c208408380320d04007805b06e607b41b8800307de103413c848f1b5e33b49dd88a71146237c5bb8fad0e22210c22a821b2315016e00c800f0006047c05c803704de008a00cc157003202a400c805b23190066002808502ae016c00c8083043a038455a884b080604a408c80d501e614042b884db01c60822042c157010a018c02d80190da6000c00780a723ce024c0528ae1153629641bc80a08127016c001800f02ae029c425903f0c0e479c5778a9515b636bc8c4841d164d0216042805b013902160428019017209e4031805b0da6000c00780a723ce212c81f8159014a2b8454d8379200e1074243809282b3000c031905b00b6212c81f8607000a0f7c67380a515c22a6c0978705174e3cdc8628101842a06aa052c05b0006003c425903f0c0e33dc8c493bb083a397a042c06300b6000c0078aef152a26544258403083a107c10b8ced0f162b6a031c00f014a2be202dc1570202001410e858500c602143d080a90d0a183c42691e700b502a6042914f15790216007811f0151018e0028101043a018c00c80e1010a2ba20abc0b90031018e0808797000a018c0fb80cd041a07540c7873501b21374280934901e6440496941018032000c00780b9014e4abc8f3860719ee36bc8bb8ced01d61e849dd8e5e81d72b6c3d28b26814b4ec4106807c813b347c10b407d8eaa527a02dc11f0c4a065c036889b124a22cc3e780ea80330064001800f023e008c0528101013a06240ab807d00b602a483b87fb235d055e007800300460064052818925ee479c5478ad11ca62ac422f915b02ad016e001800f014a04040c480230032027402d807d8006003c0ac405b8006003c00c8083000a029410e810100b601f428085071b0e194c3c18ff5036a03ca0acd0a515162adc78d8c5280b7003c001800500464bdc22b80a50202087400c87970002056402d8ab482b3020c8408c5b075a272c4ac410180320562052c00f0006008c00c80a7035a31c467b40a1a00e3c1a00cc019000a07140b68101006e18dc28580a4803300140e2816d080606ec080800f019a00640f584290142213433f86370aea13fc5574159800a018c10b80cd041a0754201818f109621343cb873526921404257910101e5001e0038158844b001c5ef4001a7ce0002110d0a10001087e6478000843b2cec000421997ea000210bd4650001084e2568000841f0e84000420d8aba0002103c3770001043e0878000840b001c46b413d827a0002101cf3b000107fe355800083fb187c00041fb9b3200020fbce1f000107d672c800083e7372c00041ef93ee00020f5ce4d0001079e827800083cb401400041e1a21600020e0c1c10001077e358800083bb0c5c00041d5a4c600020e9c81f0001072e96f800083931eec00041c58b6e00020ded39f0001026e04d8000837751dc00040f381e600020dcce0f000106de8068000836b2d14000409f813e00020d9cc7f000101160228000836342bc00041ab800e23320d3cee7000106960038424833f08e40004195a79a00020c8cead0001063e8928000831b215c0004183a5c200020bfd219000105f61ce800082f346e40004171800e27b20b6d0fd000105a6886800082cb43fc000415da11a00020adc0071141054e6d88000829f342c000414b97da00020a3cbfb0001050e5bf8000826b0f24000410382060002080c101000104ce588800082530e4c000412587320002090c39b000104661ca800081d7001c07541138866000207ec435000103ee215800081f30e3c00040e984b2000206ac2510001033612b8000818f092400040bf87aa0002057c3cb0001020e1e6800080c70f6400040198002347c175400f801e018c1a080830685003e000801900c60014007816b01c22cea00cc005001e018c00c812080c700043fc811f00c6268405780bf074a4c6455e40bf815e003c0318001000a2cec0708ae8815f00040318005001e2cec3e180c700020f3455e82c5109a100c1f2406380c6020c0078001000a1fe408f8b3b0f8602fc0cf4063801e018c0578085800202e400191e70da6047c0028b3b01c22a4c0428865156a29448bb83bf16a61fa4064408594a20efc230845f23ce2ad48bb8084815f00040418005001e2cec3e180af018e0e8c8bf8ab4818f000405fc0f90b6d02be001811f10a2073c54440678f5e019a031c00107b2018a055c0010f5e40943dd93e2811b1d7452440859b5e053c0644083801e0064002407b8eba293200cc00105e62cea007c00f003207b41a0807b00060fbc08f848f22a21c145d091891086020c80080c71441020e05f800480f7003c00c837306d6000c04140198172003c01b8120801f01ec00c800f0ff20234055808501aa02ae000800502021934a3b85b71dea100c87e86391ef2169c3c980aa811b00041e6800f00f61cf400c80cd000a14bc6c2884b156a2b640008403263a08b41cd80d91ff22a9203dc07b001e1fe408f8005011a02bc06ad1070006047c06586e5074a21344cd8a8b15661074230841f0f15032e34284930d1226045248ab30ac6477c187408d8196000203dc005006e0064007802500f62ba2012c005004a2134697840303b642140174025800a) (ReplayFast.packedGroup 6 0x212c0cd8749007e107456c871d0e3e3a6c0e184dd1136227c3698195122e0064298823109e2002c0ad84c4807f2a443a492b71b0a00141ef8849109609f474d819b0349003601f8003001a12c4003802d045202643a4882f009e296457092af15de0ce42b1914905e22f2c78e88e6809f20bc307800507be266c80086b91a7e2e8422f810d18820fc44f288e50aca01a43448f02807f000c00684b1000e1d2402780a70c0e4a8402d8229013200fc369805914b22b849578aef0ac6360c0aa8cc880b3000c25880070e924a848a880590936032202dc00d009e11f404b8005008207e2027c00d000e000c3a480050c32004c114803f0da6013c57092af0e0a212c0e18848809f0034003800309620014009809919da1d24114803f03f20b1c17f86d31d62228c02c90690936013c6e9889680b33ac45278adb203e0ce46e4806a809f1b4c30c800309620014834849b0a66258409f818703c6449c0cc845712020fe402e811300b100fe04c8003096206b4011802183d2466c8b98bb322a20c22006c007000600fc010860f00da00340278981145e2acc524847d20d2016c786406d8006001c55e8a5915c2268451f81050d0a3134623870509de139c07280dd12ba1c7c4bb899716b201e4486404f800600141ef800d145e2af45598d311902013a010c0050a5e0134003800304521d2401f8021157a29645708a3f15ae2a6c16292c1188e45dc382945d22be4b6c86284e7018225ea02dc0cb1ae90086010803f800a00b4003803d0ff2000c114803f0da6016c3a4805501262124426879705ce107c0368003003e023c04385970b260d1a049c005005a001c01e87f9000608a401f86d300b61d2402a8689011e192c2ff820700da0b243d98d5702da375c407881d0e05023e00f9151061e126c83c8aa281130b84172918e803f000c52c8a3f003e2ab2043d4a30f1501b632585ff040e308c98d8815166500fe02d80070e92001401f8849109a100c6b48ae115ae1c143d184ce807f19fc3458acd149a2b5c67685630f1500f61d181db02da0ffc1fd8ef5073e04a2016c00700370014009c0fb24fe3bd40e5400d8c121a1400283df00262134311841f083a00b484b88490b2e01b44458925118a3e34261808e800f001c13c8087001a361495b801b0ff22ad456c8099261e212458b841f083a1a5c0d582150c36210a00dc00d256e3614043800704f2000c42587491a5e00f40cd80890d2e107400d8605007d006e9e4801b15c100fe043800d000e09e43a4803d011200fc56c401b8e3e0404421400d800e003405380930d0a006a04cc4a51535024e05392a10c0e1d2400283df10922134957946302e20b9c6768ba104be03247cb80ea8037001404880af0d1e064c0d686a303f2315423b827319fd003604380070e9209e43fc803d0132000c3a4800507be016c3078685212e426400d9177083a188c42480dd0b2e264c614806d11160034a0b9019124a23144c285b90125026613c8007010e000c3a487f9007a0014297802127922b8451f8a9b058a2b5c960862527e23fa406d8b3113c21c245ad86cc807b000c5178a8b157a00f455940938aca19aa043c007000a11f409c808701134adc6c2800507be212c3a48d2f0d321a5c0424087800a0104003813908fa004c02681f9012d004e3428013109102160d2827d15b101de0a18355023608046ab8380808311bc16381e680271824342800507be213431182e7005a165c07f4007800e010495b801280332124425819b0c32000c13e82250e3e006444d81ab0cb2245c006853109e10106019800700821024424884b080601dc33f81ad00060014057809103ca04640378103043e020427f857309b614b40518d9d0be246ec37f4077800a018e057809103ca04640c98103043e356404084ff0ae6367426d86cf00de14b2020c00f000a067c00380af0082212c20181190206087c6ab808109fe15cc6f840418082212c1168403025101065a680868067001405f815303a603ec001846d249600540198295096a12cc5b586f700ed00668d1862e802702bc0098ad8800f001c3cc87f91b0a0014957927b229e31cc0d686a303f2064c0638886800f09e4001800507be00640038a39132a2b6c9578099007b0f0401f40078032000c00383af0082033c05887a30e0a016c1e089690d72073c0c08065099e28ca003c0190082016c3a480050c3209e400183df007a2b8451f860f0f4a1e8c382808916b220bc4218951025e17ac89380791136001c486891709e214847a1403d815e09e401f860f0d7241e401e8aa300ca2b3202dc003000a0f7c54d8a2b1522357c027cccb047901066c28005033e1e5c00180fb017e0d540fd809f021e087c27f857303ae136c5a0924b01ea3eca00ccd850f2e09e40018005001e2b6c95780190082265401f8a94803303ec05f81fb013e06cc087821f18b643dc11784ff1b39003e00280030a5e067c1d181db02da027c04083fb0206071a001c0630032000c007804f00b611ec00c800f08a9016e027801900b6003c1b8800307de08341818d0104f20d044d9817680b700640f6804f001e0dc400183ef0682016c2478ba1277633b445388df010a115423d408584f2013c00c800f08aa462c47e821104d9013e00c800f0106013c002821d00320d0400784e1088603840b54083817a)))) (q (q (ReplayFast.packedGroup 6 0x2c019400f838204940bd80e920f9002e00480070016003c9d88aff00f9003e00480070e960014026830b0a1218dc08187c5036d002e00480070e9606e403e8ec50615002600c800f000e004c004801d134e2be400d945100064cec00380050a5e1a141d28e6b2132463400585970e2e32a200dc0030032003c009933b000e002400e89a700be213442482e727ca313495087171851006600480328027001c3a781ec801f001c00180d080130024a2880068013001c57c91072736006c002819f015e024403283f700120464081809b1aae020427d857325310026003874b000a05b428287b30bf620c498d80090136010c0ba4009800a05b42b985a8800f00241a08007001e0dc427084a908ae05ac1a080050886453c00f400f8012001c007816b0ff20d0401983ef22a2001410c80130a5e41dc1a187db0eea17fc055401386e60d04038836a801f00240b58009001e11541a08007000a41dc431800d0885003e004816b001e00240028007009a07441a080030712103479a8ca309821ae44e8400f800a001c0078009008205aa007c009000e004c0b54009801e00241d78007000600cc11480190042102430280070442100c0d380030322077432b85c501862132010c007000608a410c86048033000c0198229034e001408383af019a05941558604801f0024003800f075e001c00180050452033411081650806142c5e6400f800a0ebc00180fb029e052c236924b24fe003c00a9391044d004655a8685213246340848e6a8013004400c800915d22e5c30c93391b5e4f940198a9304be0a2c571401980122ba40088009156a001c0018005199e4bf43519077004201647d1867304123fdc00c402181f605a40f081cb03de492c06a80d30ae20822004c011000e000c00280130012008c54d89a1147e2bbc369800d0c1e2d64417828b192a0bc4506889711ce226c4518bcb04d62d841de8885021a325a00fc0e102da0fec1fc8173228d002600880070026007c001800522a24cec010800d192a00b40248008805b000c0278a388043000c99d9151000e4bdc230802d00921f74639802f004240e401d8095149900ee13c81dd02ee176a017c003188628ca016c00314720084568400d81c205b4006401f800a2a547d08b6f229e40e44318457037e03bc4284011803e00ec0088ae9152645dc0018b97000e1c3c51b91511d62181c9f29189035e228c20e91731226212c3cb814714a20224029812b024e189c910852509e5007e0168007043200ec5cb861900221fe40028a9b22ee00bc369852f003e00fe3428775229639aa017c003147e001c3878ad7058a4b040f488490b2e45cc614402d80762e5c0169177005e1a1484c918d1abe528c73582e722a2228c2cb8896805f001c3d78005204a00bc0c2816c805b00ec5cb80110ff2001c01f802d029201fa01dc03b156a012c01d8ae880970014003804d007600443fc800300b21b4c7d18a93146e45445288aa5009614844d9814480b32a4c56780032676008451b404d819a1ddc0a38dad0f8a040c0c6403b8022001c02687af0432000c0028abd145e2a2c8a88eb100b614bc1fb8ab10076019a026c0070f5e086400887f900060014651933b007e010402686d3003e357c8a8805900b700141ef90771336400430786b90fb604347b289e480b3000c83c8a2c809b1ebc65183f704461f6c83b851c8083076c29783a307ee088c0d88479263500fe00382190006001454d8a4514562a2411985210a5e21444e8401180221864019c00501f6000c14781e0805b000c99d800507be1a143049099074a212473593f10b2e05c2008c00708fa00b455a807500222b3c001933b008e2ba2016c007002700140a7800f800a010407d8003039604d4236924b0dea00541d6400b8c1201ca003c00702d6001c001838903da002c1b9800f07de0f04009837107de0d0420684e108aa1c144e18bb9190212a41ee840703c6039431f812c8027001c0058373001e0fbc0f68013000a14bc63d86090682528c3828ccb190223ec4218925000a0f7c4cd82a12001004e3fc80070682002c1b9800f07de0dac0f68ccb00e1003e23e80070026003c0b54013800e07b43828341000a0f7c270845509521d040df85b9199622b2007c00b002621cc007402b90e6010407d80bf00ed003e00280fb001e11b41074013800e0d04005837306d6090c026400b800e07b4005801306e20d0422a84091386218c35184430982192c35c8003000a2c9416986328027001c009800b0105004e003800b000a00ac00980fb004a2c940fd817b196a05ac02080168057001407d8003080a12a422b81e702662dac25c84b7017e16fa005c00702d6002c003834103da1c1400d83ef19963204790892700160d043fc80050056133435c91fb00dd00ae1a0800306d61aa4255853109a9006e019801a804b3a2408e867280331024085400f80060014925927f026a041c77a8120801b2f143ab81f880170014007803c800f00141ef800d1b0a4adc0038ad9261e21240cd874904fa3a6c47381a515d24ce4230845f02462b8a003c007001a4adc6c2800b15b200fc424884b0e3e1a2c20e802b010e2ba2005c00708fa003495b8d85000a0f7c42587491a5e1a243458084800f003457480070016009400680f68017001400692b71b0a0f7c30c802d1092) (ReplayFast.packedGroup 5 0x2b74579801700262ae200bc003152e2a0c2518003000a001c3a9870515e64a4c8ef85630d32239c00f86c30d82243200ac0030012006400d801d001e2a5c541800b003e1a8c01180570cae02bc5e282090ce615f46f9801505a200841a5801680471dec2ff80af178a0824339857d020e00540108017244a355c0d08118804302bc0e681f1135d007e0018e3d15e50076002800315722a5ca658a828037000c00c8ab9001e2bcc0048a971506000c303811f04f22b740138aa90ea214847588e3d0d86000c56e870505ba191200cc00300122a5c5418af308ba266c0018009152e2a0c005800f15e6004e71e86a31ac600d2007c009000644aa004c00f00120064009887301f604d423681ff24fe492c25a84b71dea041c1094019800600ac57240098006003c0048af31506004c55c801914aa1ae46308aa9092a000c57986b915ba1d4c55c8609147627a400d86410a4e477c8008f7d0909006e0018af30d722b744f486090e0a1f9c3f4884306ce12148004019800600240098ab9001e21cc57980bf06aa1ae46308aa902220a92009c003001e0024579860f0d72004c00181fd00aa06a429c4013801e000c1aa80bf10e6080c0888153026e2b92007c00908fa000c002800715e6011c56940098006003c0048ae5002304d40b08203029a21cc05d81a3026d003e001800903b2002400180ed15c900260018af315a6002400581db1d4e04ca005c00315c900260048003000e00145698ab90d1e11f4579941304090026001800715ba2bcc0048a550ea6002c554800f1476504c29089d0801f000c09a815302fa05fc08b8ae48017000c09a8153006e2b946ab811702fe060c0408ef506a64b2c09e4009826a00240b3800315ba2aa43a887050376065411694b4801304d4022819c800f000c4cc400587e6000e004800700061d543ae837100c20742001c0030012062400340038026002c004870f000e1fe400c830b011a244400186090d0a0014312884d0052107c0084005800e1d2c00281c90f5e0bcc0c590250e620d5c0b6808101aa057c0b7801708f20fea001c013000e0064005830b0012006c00e8005000e02341858009109a212420187970316003c003874b0006001406c81070c56298c26e8732803b0014003874b03921ebc0ed80510a5e0bcc0c5902507ee06c4040835705be035c6b590e080370014003808d06160024347807b0a5e007400d81250382298c0b9817b0f8a062a00dc5ff00060154003874b000a05b4089801b0f86532406a818b25161ba45a1401d80060014083802501f2006a00cc0190011006e003874b000a044c07e80b48033001c3a581b88027)) (q (ReplayFast.packedGroup 4 0x10e4066814f15e6060c0b180308013000c00280090017453c579400980062b9400080030872001c00080df02fe077c7d1808b03de02cc0c1800901e2015439481f30dd21bb42b0400982fe04d40f081ef0166060c01c8179041615f40de4007800a000c07340058002000c575400180062b9400380010016000c57980090006001401f8ab88017000c5728003000e1ebc651800115e6002600184e28003000c00080090016005454b400b80062b940a080008013000c5728007000201d4020400180062bcc5418009152e358c00280031506002454b800f0016001c3d7840b02a22bcc3c68c5d0aea05249a48e3d03ea000435180c4801f000c5798a8300122a5c64f80030012001c3ed8ae50f5e08643c68ca314aa15d455481310ebe148426e800f017232bc51d400f87ee088a004c00315ca000c00787db00122bcc0088003163d003e00480070f5e1e342ba8135016e02cc0bc400980ea001e007800900062bcc83b800315ba2bcc54b800509361f9c3f480071092213420f8016800f0014003868b0d12239c0094017800a001c03c801399da2432007c003001e002454b8013002b2b94001852f09ad004e001800f002600f45724013801e002c1d1816d00c5003e0018009152e2bcc541845d1336000c00a8a55001e002454b8a830016) (q (ReplayFast.packedGroup 1 0x2bca000c001000610e2004c003000a002c0018ae50002000c00284390012003c3c18af3026a057463986a3032619cc10481150275003e00080050006) (ReplayFast.packedGroup 0 0x18005000e2bcc3ee800100122b9400590770019002e0018a971916))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463183 : (runProg 6 (evenMask 217) (s2463183,get4 s2463183 0) p2463183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h43 h44 h51 h53 h58 h59 h61 h64 h91 h110 h122 h123 h125 h188
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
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
  have u137 := (R Z3401 u205 205)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2463183 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2871,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z781,Z3993,Z781,Z781⟩,(R (R Z1480 u89 89) u125 125),Z2059⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3319,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z957,Z4086,Z957,Z957⟩,Z1590,Z2333⟩,⟨⟨Z463,Z3598,Z463,Z463⟩,(R u7 Z1113 7),Z1725,Z2486⟩,⟨⟨(R Z630 u69 69),Z3917,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1291 u58 58) u154 154),(R Z1901 u69 69),(R (R Z2697 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2898,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z811 1),(R Z4013 u127 127),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,Z2135⟩,⟨⟨(R u71 Z311 71),Z3380,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z992,Z4105,Z992,Z992⟩,Z1623,Z2354⟩,⟨⟨Z528,Z3663,Z528,Z528⟩,(R u71 Z1152 71),(R u51 (R u43 Z1754 43) 51),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u70 Z667 70),(R Z3937 u127 127),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u123 (R u91 Z1357 91) 123),(R u70 Z1941 70),Z2768⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z868,Z4032,Z868,Z868⟩,Z1520,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z376 1),Z3443,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1039,Z4133,Z1039,Z1039⟩,(R u1 Z1644 1),(R u43 Z2399 43)⟩,⟨⟨Z565,Z3810,Z565,Z565⟩,Z1189,(R (R Z1825 u44 44) u164 164),(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨(R Z709 u143 143),Z3955,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1394,(R u71 Z1988 71),Z2790⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3231,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z896,Z4052,Z896,Z896⟩,Z1544,Z2283⟩,⟨⟨Z431,Z3505,Z431,Z431⟩,⟨(R u6 Z1073 6),(R Z4152 u127 127),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1696,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z601 u5 5),Z3899,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u57 Z1223 57),Z1851,Z2658⟩,⟨⟨Z749,Z3975,Z749,Z749⟩,Z1431,Z2022,(R u51 Z2813 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2883 u64 64) u184 184),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z789,Z3999,Z789,Z789⟩,Z1484,(R u57 Z2070 57)⟩,⟨⟨(R u7 Z292 7),Z3325,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z964,Z4090,Z964,Z964⟩,Z1601,Z2337⟩,⟨⟨Z472,Z3608,Z472,Z472⟩,(R u7 Z1124 7),Z1733,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z635 6),Z3923,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1912 6),Z2736⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2902,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z830 65),Z4018,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1506,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨Z315,Z3386,Z315,Z315⟩,⟨Z1000,(R Z4110 u124 124),Z1000,Z1000⟩,Z1628,Z2385⟩,⟨⟨Z535,Z3690,Z535,Z535⟩,Z1158,Z1773,Z2580⟩,⟨⟨(R Z682 u110 110),Z3941,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u123 (R u91 Z1367 91) 123),(R Z1952 u110 110),(R Z2776 u53 53)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z141,Z141⟩,⟨Z873,Z4037,Z873,Z873⟩,Z1526,(R (R (R u43 Z2196 43) u59 59) u171 171)⟩,⟨⟨(R u1 Z383 1),Z3470,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1048,Z4138,Z1048,Z1048⟩,(R u1 Z1653 1),Z2412⟩,⟨⟨Z572,Z3817,Z572,Z572⟩,Z1194,Z1834,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z721 71),Z3961,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u91 Z1402 91),(R u71 Z1997 71),Z2794⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u51 Z905 51),(R Z4058 u53 53),(R u51 Z905 51),(R u51 Z905 51)⟩,(R Z1557 u27 27),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z440,Z3524,Z440,Z440⟩,⟨(R u70 Z1086 70),(R (R Z4161 u53 53) u127 127),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1704,Z2467⟩,⟨⟨Z607,Z3903,Z607,Z607⟩,(R u57 Z1235 57),(R (R Z1878 u5 5) u53 53),Z2662⟩,⟨⟨Z758,Z3979,Z758,Z758⟩,(R (R Z1451 u61 61) u157 157),Z2033,(R u51 Z2824 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2888,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z795 1),(R Z4005 u53 53),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,(R u57 (R u43 Z2078 43) 57)⟩,⟨⟨(R u7 Z297 7),Z3352,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z976 u148 148),Z4095,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1612 u64 64) u160 160),Z2342⟩,⟨⟨(R u43 Z487 43),Z3613,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u7 Z1130 7),Z1743,Z2547⟩,⟨⟨(R u6 Z644 6),(R Z3929 u53 53),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1316 u89 89),(R u6 Z1920 6),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2906,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z849,Z4023,Z849,Z849⟩,Z1511,(R (R Z2165 u105 105) u110 110)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3413,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z4115,Z1004,Z1004⟩,Z1633,(R u43 Z2389 43)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3742,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1172,Z1799,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 Z694 7),Z3945,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1386,(R u7 Z1967 7),Z2781⟩⟩,⟨⟨⟨Z164,(R (R (R Z3184 u58 58) u64 64) u190 190),Z164,Z164⟩,⟨Z880,(R Z4043 u53 53),Z880,Z880⟩,Z1531,Z2267⟩,⟨⟨(R u65 Z396 65),Z3475,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1055 u69 69),Z4143,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1659 1),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z577,Z3824,Z577,Z577⟩,Z1202,Z1841,(R u51 Z2650 51)⟩,⟨⟨(R u71 Z729 71),Z3965,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1407 91),(R u71 Z2003 71),Z2801⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3306,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u91 Z926 91),(R Z4062 u127 127),(R u91 Z926 91),(R u91 Z926 91)⟩,Z1563,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z448,Z3550,Z448,Z448⟩,⟨(R u70 Z1095 70),(R Z4165 u124 124),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1715,Z2471⟩,⟨⟨Z613,Z3907,Z613,Z613⟩,Z1271,Z1883,Z2666⟩,⟨⟨Z766,Z3983,Z766,Z766⟩,Z1456,Z2039,(R (R Z2853 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2893,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z804 1),(R Z4009 u124 124),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1493,Z2117⟩,⟨⟨(R u71 Z303 71),Z3373,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z981,Z4100,Z981,Z981⟩,Z1617,Z2348⟩,⟨⟨(R u91 Z506 91),Z3637,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u71 Z1144 71),(R u43 Z1748 43),Z2554⟩,⟨⟨(R u6 Z651 6),(R Z3933 u124 124),(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1925 6),Z2764⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2910,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z858,Z4028,Z858,Z858⟩,Z1516,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3424,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1032,(R Z4120 u124 124),Z1032,Z1032⟩,Z1637,(R u43 Z2394 43)⟩,⟨⟨Z558,Z3749,Z558,Z558⟩,Z1181,Z1812,(R u51 Z2600 51)⟩,⟨⟨(R u7 Z701 7),Z3951,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1390,(R u7 Z1976 7),Z2785⟩⟩,⟨⟨⟨Z190,(R (R (R Z3207 u110 110) u122 122) u125 125),Z190,Z190⟩,⟨Z889,(R Z4047 u127 127),Z889,Z889⟩,Z1536,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨Z421,Z3495,Z421,Z421⟩,⟨(R u6 Z1063 6),(R Z4148 u53 53),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1679 65),Z2444⟩,⟨⟨Z590,Z3895,Z590,Z590⟩,Z1212,Z1847,(R u51 Z2654 51)⟩,⟨⟨Z739,Z3971,Z739,Z739⟩,Z1415,Z2013,Z2805⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3313 u124 124) u127 127),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z951,Z4081,Z951,Z951⟩,(R u91 Z1572 91),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z454,Z3582,Z454,Z454⟩,(R u70 Z1102 70),Z1720,(R Z2482 u110 110)⟩,⟨⟨Z622,Z3913,Z622,Z622⟩,Z1277,Z1890,Z2689⟩,⟨⟨Z772,Z3989,Z772,Z772⟩,(R (R Z1476 u89 89) u125 125),Z2048,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z784,Z3994,Z784,Z784⟩,Z1481,Z2060⟩,⟨⟨(R u7 Z285 7),Z3320,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z959,(R Z4087 u124 124),Z959,Z959⟩,Z1593,Z2334⟩,⟨⟨Z466,Z3602,Z466,Z466⟩,(R u7 Z1116 7),Z1727,(R Z2487 u110 110)⟩,⟨⟨(R Z631 u69 69),Z3918,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1292 u58 58) u154 154),(R Z1902 u69 69),(R (R Z2698 u115 115) u124 124)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2899,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z814 u145 145),(R Z4014 u127 127),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1500,(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z312 71),Z3382,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z995,Z4106,Z995,Z995⟩,Z1625,Z2382⟩,⟨⟨Z529,Z3665,Z529,Z529⟩,(R u71 Z1153 71),(R u43 Z1757 43),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u70 Z670 70),(R Z3938 u127 127),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u123 (R u91 Z1358 91) 123),(R u70 Z1944 70),Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z870,Z4034,Z870,Z870⟩,Z1522,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z377 1),Z3445,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1041,(R Z4135 u53 53),Z1041,Z1041⟩,(R u1 Z1647 1),(R u43 Z2401 43)⟩,⟨⟨Z566,Z3811,Z566,Z566⟩,Z1190,Z1827,(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z714 71),Z3956,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1395,(R u71 Z1991 71),Z2791⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z897,Z4054,Z897,Z897⟩,Z1549,Z2289⟩,⟨⟨Z433,Z3517,Z433,Z433⟩,⟨(R u6 Z1074 6),(R Z4158 u53 53),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1698,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z602 u5 5),Z3900,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u57 Z1225 57),Z1852,Z2659⟩,⟨⟨Z751,Z3976,Z751,Z751⟩,Z1434,Z2023,Z2814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2884 u64 64) u184 184),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z790,Z4000,Z790,Z790⟩,Z1485,(R u57 Z2072 57)⟩,⟨⟨(R u7 Z294 7),Z3327,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z972 u148 148),Z4091,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1609 u64 64) u160 160),Z2339⟩,⟨⟨Z474,Z3609,Z474,Z474⟩,(R u7 Z1126 7),Z1736,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u6 Z638 6),Z3924,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1306,(R u6 Z1914 6),Z2742⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2903,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z840 u89 89) u113 113),Z4019,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1508,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3388,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1001,Z4111,Z1001,Z1001⟩,Z1629,Z2386⟩,⟨⟨Z538,Z3691,Z538,Z538⟩,Z1163,(R (R Z1796 u107 107) u115 115),Z2583⟩,⟨⟨Z686,Z3942,Z686,Z686⟩,(R u123 (R u91 Z1368 91) 123),Z1958,(R Z2777 u53 53)⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z161,Z161⟩,⟨Z875,Z4039,Z875,Z875⟩,Z1528,Z2260⟩,⟨⟨(R u1 Z385 1),Z3471,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1051 u69 69),(R Z4139 u127 127),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1655 1),(R (R Z2429 u107 107) u127 127)⟩,⟨⟨Z574,Z3818,Z574,Z574⟩,Z1196,Z1836,Z2647⟩,⟨⟨(R u71 Z723 71),Z3962,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u91 Z1403 91),(R u71 Z1999 71),Z2796⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u51 Z911 51),Z4059,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1560 u27 27),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z442,Z3545,Z442,Z442⟩,⟨(R u70 Z1089 70),(R Z4162 u124 124),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,Z2468⟩,⟨⟨Z609,Z3904,Z609,Z609⟩,(R Z1237 u27 27),Z1879,Z2663⟩,⟨⟨Z760,Z3980,Z760,Z760⟩,(R (R Z1452 u61 61) u157 157),Z2034,(R Z2830 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2890,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z798 1),(R Z4006 u53 53),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,(R u57 (R u43 Z2080 43) 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3353,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z977 u148 148),(R Z4097 u53 53),(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1613 u64 64) u160 160),Z2343⟩,⟨⟨(R Z495 u27 27),Z3632,(R Z495 u27 27),(R Z495 u27 27)⟩,(R Z1132 u151 151),Z1744,Z2548⟩,⟨⟨(R u6 Z647 6),(R Z3930 u53 53),(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1921 6),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2907,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z852,Z4024,Z852,Z852⟩,Z1512,(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3415,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4116,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1634,Z2390⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3743,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1174,Z1800,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z695 7),Z3946,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1387,(R u7 Z1968 7),Z2782⟩⟩,⟨⟨⟨Z187,Z3199,Z187,Z187⟩,⟨Z882,Z4044,Z882,Z882⟩,Z1532,(R (R Z2270 u107 107) u124 124)⟩,⟨⟨(R u65 Z399 65),Z3488,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1056 u69 69),(R Z4144 u124 124),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1661 u161 161),Z2435⟩,⟨⟨Z578,Z3854,Z578,Z578⟩,Z1204,Z1842,(R u51 Z2651 51)⟩,⟨⟨(R u71 Z730 71),Z3966,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u91 Z1409 91),(R u71 Z2004 71),Z2802⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3310,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u91 Z929 91),Z4077,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u91 Z1565 91),(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z450,Z3553,Z450,Z450⟩,⟨(R u70 Z1097 70),(R (R Z4166 u124 124) u127 127),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1716,Z2478⟩,⟨⟨Z616,Z3908,Z616,Z616⟩,Z1272,Z1884,Z2667⟩,⟨⟨Z768,Z3984,Z768,Z768⟩,Z1457,Z2042,(R (R Z2854 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2895,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z806 1),(R Z4010 u124 124),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1494,Z2122⟩,⟨⟨(R u71 Z308 71),Z3375,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z984,(R Z4101 u127 127),Z984,Z984⟩,Z1620,Z2351⟩,⟨⟨(R u91 Z512 91),Z3639,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u71 Z1146 71),(R u51 Z1749 51),Z2560⟩,⟨⟨(R u6 Z653 6),(R Z3934 u124 124),(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1321 u122 122),(R Z1926 u166 166),Z2765⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2911,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z860,(R Z4029 u124 124),Z860,Z860⟩,Z1517,(R u43 Z2181 43)⟩,⟨⟨Z368,Z3425,Z368,Z368⟩,⟨Z1034,Z4121,Z1034,Z1034⟩,Z1638,(R u43 Z2395 43)⟩,⟨⟨Z560,Z3750,Z560,Z560⟩,Z1184,(R (R Z1820 u44 44) u164 164),(R u51 Z2606 51)⟩,⟨⟨(R u7 Z703 7),Z3952,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1391,(R u7 Z1977 7),Z2786⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3208 u110 110) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z892,Z4049,Z892,Z892⟩,Z1537,Z2276⟩,⟨⟨Z424,Z3498,Z424,Z424⟩,⟨(R u6 Z1067 6),Z4149,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1687 u105 105) u113 113),Z2450⟩,⟨⟨Z593,Z3896,Z593,Z593⟩,Z1213,Z1848,(R u51 Z2655 51)⟩,⟨⟨Z743,Z3972,Z743,Z743⟩,Z1418,Z2016,Z2806⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3315 u124 124) u127 127),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z952,Z4082,Z952,Z952⟩,(R Z1584 u127 127),Z2330⟩,⟨⟨Z457,Z3583,Z457,Z457⟩,(R u70 Z1103 70),Z1721,(R Z2483 u110 110)⟩,⟨⟨Z625,Z3914,Z625,Z625⟩,Z1280,Z1892,Z2692⟩,⟨⟨Z775,Z3990,Z775,Z775⟩,(R (R Z1477 u89 89) u125 125),Z2049,Z2862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z2880 u64 64) u184 184),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z786,Z3997,Z786,Z786⟩,Z1482,Z2061⟩,⟨⟨(R u7 Z286 7),Z3321,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z962,Z4088,Z962,Z962⟩,Z1595,Z2335⟩,⟨⟨Z468,Z3603,Z468,Z468⟩,(R u7 Z1118 7),Z1730,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R Z632 u69 69),Z3921,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1293 u58 58) u154 154),Z1905,Z2729⟩⟩,⟨⟨⟨Z35,Z2900,Z35,Z35⟩,⟨(R u65 Z821 65),Z4015,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1502,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z313 71),Z3384,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,(R Z4108 u53 53),Z998,Z998⟩,Z1626,(R u43 Z2383 43)⟩,⟨⟨Z530,Z3670,Z530,Z530⟩,(R u71 Z1155 71),(R u51 (R u43 Z1760 43) 51),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z673 70),Z3939,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1365 91),(R u70 Z1947 70),Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3158,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z871,Z4035,Z871,Z871⟩,Z1523,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z379 1),Z3446,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z4136,Z1043,Z1043⟩,(R u1 Z1649 1),Z2406⟩,⟨⟨Z568,Z3813,Z568,Z568⟩,Z1191,Z1828,(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z717 71),Z3957,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1396 u27 27),(R u71 Z1993 71),Z2792⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z898,Z4055,Z898,Z898⟩,Z1550,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z434,Z3519,Z434,Z434⟩,⟨(R u6 Z1076 6),(R (R Z4159 u53 53) u124 124),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1699,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z604 u5 5),Z3901,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u57 Z1226 57),(R (R Z1875 u5 5) u53 53),Z2660⟩,⟨⟨Z752,(R Z3977 u127 127),Z752,Z752⟩,Z1440,Z2025,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z2885 u64 64) u184 184),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z791,Z4001,Z791,Z791⟩,Z1486,(R u57 Z2074 57)⟩,⟨⟨(R u7 Z295 7),Z3328,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z973 u148 148),Z4093,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1610 u64 64) u160 160),Z2340⟩,⟨⟨(R u43 Z478 43),Z3610,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u7 Z1127 7),Z1741,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u6 Z641 6),Z3925,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1307,(R u6 Z1915 6),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2904,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z845,Z4020,Z845,Z845⟩,Z1509,Z2158⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3390,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1002,(R Z4112 u127 127),Z1002,Z1002⟩,Z1630,(R u43 Z2387 43)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3694,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1168,(R (R Z1797 u107 107) u115 115),Z2586⟩,⟨⟨(R u7 Z688 7),Z3943,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 (R Z1369 u89 89) 91),(R u7 Z1962 7),(R Z2778 u53 53)⟩⟩,⟨⟨⟨Z162,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z162,Z162⟩,⟨Z876,Z4040,Z876,Z876⟩,Z1529,Z2262⟩,⟨⟨(R u1 Z386 1),Z3472,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1053 u69 69),Z4140,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1656 1),(R (R Z2431 u107 107) u127 127)⟩,⟨⟨Z575,Z3820,Z575,Z575⟩,Z1198,Z1837,(R u51 Z2648 51)⟩,⟨⟨(R u71 Z726 71),Z3963,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u91 Z1404 91),(R u71 Z2000 71),Z2797⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3304,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z919 u27 27),(R Z4060 u124 124),(R Z919 u27 27),(R Z919 u27 27)⟩,(R u91 Z1561 91),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z443,Z3546,Z443,Z443⟩,⟨(R u70 Z1091 70),Z4163,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1707,Z2469⟩,⟨⟨Z610,Z3905,Z610,Z610⟩,Z1269,Z1880,Z2664⟩,⟨⟨Z761,Z3981,Z761,Z761⟩,(R (R Z1453 u61 61) u157 157),Z2035,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2891,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z800 1),Z4007,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1491,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z301 71),Z3359,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z978,Z4098,Z978,Z978⟩,Z1615,Z2345⟩,⟨⟨Z501,Z3633,Z501,Z501⟩,(R u71 Z1139 71),Z1745,Z2551⟩,⟨⟨(R u6 Z648 6),Z3931,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1923 6),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2908,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z854,Z4025,Z854,Z854⟩,Z1513,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3417,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1028 u5 5) u53 53),(R Z4118 u53 53),(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1635,Z2392⟩,⟨⟨Z554,Z3745,Z554,Z554⟩,Z1176,Z1803,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z697 7),Z3947,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1388,(R u7 Z1973 7),Z2783⟩⟩,⟨⟨⟨Z188,(R (R (R Z3205 u110 110) u122 122) u125 125),Z188,Z188⟩,⟨Z884,(R Z4045 u124 124),Z884,Z884⟩,Z1533,(R (R Z2272 u107 107) u124 124)⟩,⟨⟨(R u65 Z405 65),Z3489,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z4145,Z1057,Z1057⟩,(R u65 Z1670 65),Z2437⟩,⟨⟨Z579,Z3866,Z579,Z579⟩,Z1207,Z1845,(R u51 Z2652 51)⟩,⟨⟨(R u71 Z732 71),(R Z3969 u53 53),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1412,Z2005,Z2803⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3311 u124 124) u127 127),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u91 Z935 91),Z4078,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u91 Z1566 91),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z451,Z3560,Z451,Z451⟩,⟨(R u70 Z1099 70),(R Z4167 u127 127),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1717,Z2479⟩,⟨⟨Z618,Z3911,Z618,Z618⟩,Z1274,Z1886,Z2685⟩,⟨⟨Z769,Z3987,Z769,Z769⟩,Z1462,Z2043,(R (R Z2857 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2896,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z808 1),Z4011,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1496,Z2124⟩,⟨⟨(R u71 Z309 71),Z3376,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z986,Z4102,Z986,Z986⟩,Z1621,Z2352⟩,⟨⟨(R Z522 u107 107),Z3641,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u71 Z1148 71),(R u43 Z1751 43),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u70 Z661 70),Z3935,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1353 91),(R u70 Z1935 70),Z2766⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2926 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z863,Z4030,Z863,Z863⟩,Z1518,(R u43 Z2185 43)⟩,⟨⟨(R u1 Z370 1),Z3427,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,(R Z4122 u127 127),Z1035,Z1035⟩,Z1639,Z2396⟩,⟨⟨Z562,Z3756,Z562,Z562⟩,Z1186,(R (R Z1823 u44 44) u164 164),(R u51 Z2607 51)⟩,⟨⟨(R u7 Z704 7),Z3953,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1392,(R u7 Z1978 7),Z2787⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z894,Z4050,Z894,Z894⟩,Z1538,Z2280⟩,⟨⟨Z425,Z3500,Z425,Z425⟩,⟨(R u6 Z1069 6),(R Z4150 u124 124),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z596,Z3897,Z596,Z596⟩,Z1214,Z1849,(R u51 Z2656 51)⟩,⟨⟨Z745,(R Z3973 u124 124),Z745,Z745⟩,(R Z1427 u124 124),Z2017,(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3317,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z953,Z4083,Z953,Z953⟩,Z1587,Z2331⟩,⟨⟨Z459,Z3585,Z459,Z459⟩,Z1105,Z1722,(R Z2484 u110 110)⟩,⟨⟨(R Z627 u69 69),Z3915,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1281,Z1895,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨Z777,Z3991,Z777,Z777⟩,(R Z1478 u125 125),Z2051,Z2863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z2881 u64 64) u184 184),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z787,Z3998,Z787,Z787⟩,Z1483,(R u57 (R u43 Z2067 43) 57)⟩,⟨⟨(R u7 Z287 7),Z3323,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z963,(R Z4089 u127 127),Z963,Z963⟩,Z1598,Z2336⟩,⟨⟨Z469,Z3606,Z469,Z469⟩,(R u7 Z1120 7),Z1731,(R u57 Z2496 57)⟩,⟨⟨Z633,Z3922,Z633,Z633⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1909 6),Z2730⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2901,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z824 65),Z4016,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1505,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3385,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z999,Z4109,Z999,Z999⟩,Z1627,Z2384⟩,⟨⟨Z532,Z3689,Z532,Z532⟩,(R u71 Z1156 71),(R u51 (R u43 Z1763 43) 51),Z2579⟩,⟨⟨(R u70 Z676 70),Z3940,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u123 (R u91 Z1366 91) 123),(R u70 Z1950 70),(R Z2775 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3178,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z872,Z4036,Z872,Z872⟩,Z1525,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z382 1),Z3469,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1045,(R Z4137 u124 124),Z1045,Z1045⟩,(R u1 Z1650 1),Z2410⟩,⟨⟨Z569,Z3816,Z569,Z569⟩,Z1193,Z1833,(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z720 71),Z3958,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1400 u27 27),(R u71 Z1994 71),Z2793⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u51 Z902 51),Z4056,(R u51 Z902 51),(R u51 Z902 51)⟩,(R Z1555 u27 27),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z437,Z3521,Z437,Z437⟩,⟨(R u6 Z1077 6),(R Z4160 u53 53),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1701,Z2466⟩,⟨⟨(R Z605 u5 5),Z3902,(R Z605 u5 5),(R Z605 u5 5)⟩,(R u57 Z1234 57),(R (R Z1876 u5 5) u53 53),Z2661⟩,⟨⟨Z755,(R Z3978 u127 127),Z755,Z755⟩,(R (R Z1450 u61 61) u157 157),Z2028,(R u51 Z2823 51)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2887,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z792,Z4002,Z792,Z792⟩,Z1487,(R u57 (R u43 Z2076 43) 57)⟩,⟨⟨(R u7 Z296 7),Z3351,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z975 u148 148),Z4094,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1611 u64 64) u160 160),Z2341⟩,⟨⟨(R u43 Z481 43),Z3611,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u7 Z1129 7),Z1742,Z2541⟩,⟨⟨(R u6 Z642 6),Z3926,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1312,(R u6 Z1918 6),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2905,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z847,Z4021,Z847,Z847⟩,Z1510,(R (R (R Z2164 u105 105) u110 110) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3412,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1003,Z4114,Z1003,Z1003⟩,Z1632,(R u43 Z2388 43)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3696,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1170,(R (R Z1798 u107 107) u115 115),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 Z691 7),Z3944,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1375,(R u7 Z1965 7),Z2780⟩⟩,⟨⟨⟨Z163,(R (R (R Z3183 u58 58) u61 61) u190 190),Z163,Z163⟩,⟨Z878,Z4041,Z878,Z878⟩,Z1530,Z2264⟩,⟨⟨(R Z391 u137 137),Z3473,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1054 u69 69),(R Z4142 u53 53),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1658 1),(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z576,Z3823,Z576,Z576⟩,Z1200,Z1839,(R u51 Z2649 51)⟩,⟨⟨(R u71 Z727 71),Z3964,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1406 91),(R u71 Z2002 71),Z2800⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3305,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z925,Z4061,Z925,Z925⟩,Z1562,Z2317⟩,⟨⟨Z446,Z3547,Z446,Z446⟩,⟨(R u70 Z1093 70),(R Z4164 u127 127),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,Z2470⟩,⟨⟨Z612,Z3906,Z612,Z612⟩,Z1270,Z1881,Z2665⟩,⟨⟨Z763,Z3982,Z763,Z763⟩,(R (R Z1454 u61 61) u157 157),Z2038,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2892,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z802 1),Z4008,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1492,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z302 71),Z3372,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z980,(R Z4099 u124 124),Z980,Z980⟩,Z1616,Z2346⟩,⟨⟨(R u91 Z503 91),Z3635,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u71 Z1142 71),Z1746,Z2553⟩,⟨⟨(R u6 Z650 6),Z3932,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1924 6),Z2753⟩⟩,⟨⟨⟨Z88,Z2909,Z88,Z88⟩,⟨Z856,(R Z4027 u53 53),Z856,Z856⟩,Z1514,(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3422,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1029 u5 5) u53 53),Z4119,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,Z1636,(R u43 Z2393 43)⟩,⟨⟨Z557,Z3746,Z557,Z557⟩,Z1178,Z1806,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z700 7),Z3948,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1389,(R u7 Z1974 7),Z2784⟩⟩,⟨⟨⟨Z189,(R (R Z3206 u122 122) u125 125),Z189,Z189⟩,⟨Z886,Z4046,Z886,Z886⟩,Z1534,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3491,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1060 6),(R Z4146 u127 127),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1673 65),Z2439⟩,⟨⟨Z580,Z3868,Z580,Z580⟩,Z1210,Z1846,(R u51 Z2653 51)⟩,⟨⟨Z735,(R Z3970 u53 53),Z735,Z735⟩,Z1413,Z2011,Z2804⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3312 u124 124) u127 127),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z947 u115 115),Z4079,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u91 Z1571 91),(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z453,Z3581,Z453,Z453⟩,(R u70 Z1100 70),Z1718,Z2480⟩,⟨⟨Z619,Z3912,Z619,Z619⟩,Z1275,Z1889,Z2686⟩,⟨⟨Z771,Z3988,Z771,Z771⟩,Z1468,Z2045,(R (R Z2858 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2897,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z809 1),Z4012,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1497,Z2126⟩,⟨⟨(R u71 Z310 71),Z3378,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z990,Z4104,Z990,Z990⟩,Z1622,Z2353⟩,⟨⟨Z527,Z3661,Z527,Z527⟩,(R u71 Z1150 71),(R u51 Z1752 51),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u70 Z664 70),Z3936,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u123 (R u91 Z1355 91) 123),(R u70 Z1938 70),Z2767⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z866,(R Z4031 u127 127),Z866,Z866⟩,Z1519,(R u43 Z2188 43)⟩,⟨⟨(R u1 Z373 1),Z3441,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1037,Z4132,Z1037,Z1037⟩,Z1640,Z2398⟩,⟨⟨Z564,Z3757,Z564,Z564⟩,Z1187,(R (R Z1824 u44 44) u164 164),(R u51 Z2613 51)⟩,⟨⟨(R u7 Z706 7),Z3954,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1393,(R Z1979 u167 167),Z2788⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3210 u110 110) u122 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z895,Z4051,Z895,Z895⟩,Z1543,Z2281⟩,⟨⟨Z428,Z3501,Z428,Z428⟩,⟨(R u6 Z1071 6),Z4151,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1695,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z599,Z3898,Z599,Z599⟩,Z1215,Z1850,(R u51 Z2657 51)⟩,⟨⟨Z746,(R Z3974 u124 124),Z746,Z746⟩,Z1428,Z2019,(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3318,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z954,(R Z4085 u53 53),Z954,Z954⟩,Z1589,Z2332⟩,⟨⟨Z460,Z3586,Z460,Z460⟩,Z1110,Z1724,(R Z2485 u110 110)⟩,⟨⟨(R Z628 u69 69),Z3916,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1286,(R Z1900 u69 69),(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z778,Z3992,Z778,Z778⟩,(R (R Z1479 u89 89) u125 125),Z2054,Z2869⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463183 ok2463183)
