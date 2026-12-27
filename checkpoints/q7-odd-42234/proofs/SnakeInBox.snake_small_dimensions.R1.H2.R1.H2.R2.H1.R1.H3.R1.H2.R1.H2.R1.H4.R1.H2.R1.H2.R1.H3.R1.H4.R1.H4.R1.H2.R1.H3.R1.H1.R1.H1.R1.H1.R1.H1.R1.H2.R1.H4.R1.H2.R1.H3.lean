import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2464015 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277117) (lf 155653) (lf 155653)) (node (lf 99517145063587) (lf 15301853284) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956091) (lf 1843297)) (node (node (lf 9961593105864873607174) (lf 1785861) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1417261) (lf 97926681079912863791333380) (lf 495455339819909162)) (node (node (lf 10671546515) (lf 14228267092) (lf 10671546515) (lf 10671546515)) (lf 132504104607913) (lf 1679437) (lf 8523735087)) (node (node (lf 4228112407) (lf 12482953274) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 5704933395) (lf 3227907))) (node (node (node (lf 73733) (lf 3162443) (lf 73733) (lf 73733)) (lf 3154436131) (lf 35738356260913) (lf 827491)) (node (node (lf 1187977) (lf 139271) (lf 1187977) (lf 1187977)) (lf 15906250925) (lf 47833655337027) (lf 59930565189677)) (node (node (lf 119307817394325) (lf 16912621692) (lf 119307817394325) (lf 119307817394325)) (lf 29140480991253) (lf 15906480325) (lf 62129789599792)) (node (node (lf 53328528793629) (lf 131954281152576) (lf 53328528793629) (lf 53328528793629)) (lf 855787295844155546) (lf 51682885648406) (lf 3162383))) (node (node (node (lf 1630343) (lf 3195245) (lf 1630343) (lf 1630343)) (lf 252227970163589128) (lf 106115557105825) (lf 55531914428452)) (node (node (lf 29138736029715) (lf 14228185172) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 44535120453641) (lf 132507057873069)) (node (node (lf 120409073885339) (lf 138548666662936) (lf 120409073885339) (lf 120409073885339)) (lf 12819308695) (lf 13893198023) (lf 9445818463007429755056)) (node (node (lf 123705863938201) (lf 123159530176596) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311917) (lf 15101288661) (lf 3244315))) (node (node (node (lf 630829) (lf 10200743941) (lf 630829) (lf 630829)) (lf 58827831894059) (lf 3615931174303144902723) (lf 7382548518)) (node (node (lf 117110136283283) (lf 16912539772) (lf 117110136283283) (lf 117110136283283)) (lf 62125695672361) (lf 8560262142083443769480) (lf 1957999)) (node (node (lf 10537361557) (lf 102266661453876) (lf 10537361557) (lf 10537361557)) (lf 35737953443865) (lf 101553901283135817486237712) (lf 8523726910)) (node (node (lf 11208532131) (lf 15302606948) (lf 11208532131) (lf 11208532131)) (lf 106115557138605) (lf 1008926177527169180) (lf 3244331)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244351) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 15704506474) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705567) (lf 53332622835744)) (node (node (lf 1302663) (lf 15301640197) (lf 1302663) (lf 1302663)) (lf 3288703013) (lf 125907571876035) (lf 130857723322570)) (node (node (lf 13745439023113) (lf 1786001) (lf 13745439023113) (lf 13745439023113)) (lf 8855301943827497287824) (lf 5436448837) (lf 131957436268750)) (node (node (lf 10805829787) (lf 128655343566906) (lf 10805829787) (lf 10805829787)) (lf 34638576050203) (lf 1744981) (lf 3293443))) (node (node (node (lf 1122437) (lf 3342667) (lf 1122437) (lf 1122437)) (lf 11745435815) (lf 35738221944865) (lf 876643)) (node (node (lf 1204243) (lf 10201653272) (lf 1204243) (lf 1204243)) (lf 8707709976289488486564) (lf 5839069255) (lf 62129722662989)) (node (node (lf 7969822190145161576596) (lf 98966247473176) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 270246767524986916) (lf 6376005711) (lf 141303419347177)) (node (node (lf 35736342732825) (lf 116561655005256) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 123709622493337) (lf 3293455))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104447402149) (lf 9445602264933595545760) (lf 130307766132901)) (node (node (lf 29139004497941) (lf 1785991) (lf 29139004497941) (lf 29139004497941)) (lf 11745452199) (lf 43985364631560) (lf 139104127639757)) (node (node (lf 120409073868947) (lf 105564391079976) (lf 120409073868947) (lf 120409073868947)) (lf 12819161239) (lf 16040714439) (lf 6577340466)) (node (node (lf 8264866511433774596240) (lf 14228062292) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 95507501207548606221221916) (lf 14698586317) (lf 3277089))) (node (node (node (lf 1286277) (lf 12080021509) (lf 1286277) (lf 1286277)) (lf 10994736881380318609451) (lf 111063963566275) (lf 128108474212521)) (node (node (lf 117110136348821) (lf 10201735192) (lf 117110136348821) (lf 117110136348821)) (lf 91882494582086001678942224) (lf 1486246156383641666) (lf 62129856929839)) (node (node (lf 12684894365) (lf 12080300084) (lf 12684894365) (lf 12684894365)) (lf 11511056563710483300376) (lf 123709085573321) (lf 141304224686305)) (node (node (lf 1351717) (lf 16913219708) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 69825498701911) (lf 3211569)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 16912449656) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405487) (lf 15101321425)) (node (node (lf 1695903) (lf 16107044869) (lf 1695903) (lf 1695903)) (lf 7315234853) (lf 125907840344261) (lf 130857655943338)) (node (node (lf 18143619751945) (lf 15302008932) (lf 18143619751945) (lf 18143619751945)) (lf 3959840803) (lf 14027432139) (lf 1974385)) (node (node (lf 10671579287) (lf 12483280954) (lf 10671579287) (lf 10671579287)) (lf 270248416591036442) (lf 46734747664404) (lf 3211529))) (node (node (node (lf 1105927) (lf 3342673) (lf 1105927) (lf 1105927)) (lf 31338833174565) (lf 292766964886405152) (lf 7181459491)) (node (node (lf 1812127763) (lf 12080701492) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 98530627489893313900199942) (lf 68726792429645)) (node (node (lf 1269787) (lf 116558433779736) (lf 1269787) (lf 1269787)) (lf 103916265447589) (lf 7449731147) (lf 141303419314353)) (node (node (lf 87045020344130017658339344) (lf 125357748158536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 33539064504365) (lf 123159866671256) (lf 3227925))) (node (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128105521225897) (lf 1597507) (lf 127558718357668)) (node (node (lf 83417800140907063963435012) (lf 15301927012) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040452263) (lf 128107668906183) (lf 132507057823917)) (node (node (lf 2214830107) (lf 14631108648) (lf 2214830107) (lf 2214830107)) (lf 104465954029718) (lf 53331750412361) (lf 1024060)) (node (node (lf 2885984291) (lf 15033172054) (lf 2885984291) (lf 2885984291)) (lf 106115557187757) (lf 16980336797) (lf 3227941))) (node (node (node (lf 1679517) (lf 12885426181) (lf 1679517) (lf 1679517)) (lf 129204227498147) (lf 46734412128323) (lf 128108407095464)) (node (node (lf 7822230220957885309060) (lf 12080783412) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106114751783085) (lf 129206375243971) (lf 69826572574799)) (node (node (lf 1548445) (lf 128654940913716) (lf 1548445) (lf 1548445)) (lf 12953526441) (lf 132505178579145) (lf 141304157569248)) (node (node (lf 29140078370853) (lf 131956428636256) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697964) (lf 69825364418639) (lf 3227955)))) (node (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (lf 8412526040113556504708) (lf 12819325103) (lf 17248821457)) (node (node (lf 139273) (lf 16912449541) (lf 139273) (lf 139273)) (lf 12684992683) (lf 8412634141899923931268) (lf 62129722712141)) (node (node (lf 252219172996677640) (lf 16107315312) (lf 252219172996677640) (lf 252219172996677640)) (lf 31339638579237) (lf 14027432133) (lf 62129722499121)) (node (node (lf 14966579351) (lf 14631305280) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 118761551593620) (lf 3244301))) (node (node (node (lf 581639) (lf 3277151) (lf 581639) (lf 581639)) (lf 26940786647049) (lf 141300197744829) (lf 55531981545509)) (node (node (lf 10403094675) (lf 12886007872) (lf 10403094675) (lf 10403094675)) (lf 4228243495) (lf 113263053914246) (lf 110016824868412175078228012)) (node (node (lf 87421711769747) (lf 125354526933016) (lf 87421711769747) (lf 87421711769747)) (lf 103366442524820) (lf 14027448523) (lf 9445818464107210014896)) (node (node (lf 106113677910169) (lf 138551887888456) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860061) (lf 14967070875) (lf 3227927))) (node (node (node (lf 237573) (lf 139269) (lf 237573) (lf 237573)) (lf 8560118009301034123400) (lf 6644342851) (lf 7449665575)) (node (node (lf 99516071190675) (lf 16107233392) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622121) (lf 8560262142083443769540) (lf 139104127590573)) (node (node (lf 4093911069) (lf 131952670539816) (lf 4093911069) (lf 4093911069)) (lf 66524816023605) (lf 62127843418185) (lf 17249050813)) (node (node (lf 3422871587) (lf 983126) (lf 3422871587) (lf 3422871587)) (lf 103916399665309) (lf 16980385997) (lf 3227943))) (node (node (node (lf 385041) (lf 14227767301) (lf 385041) (lf 385041)) (lf 129205167022243) (lf 55530505183301) (lf 61030211084331)) (node (node (lf 10256524826167014998022) (lf 12886089792) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 132504104607919) (lf 129207314800843) (lf 7449960495)) (node (node (lf 6375612447) (lf 12080627764) (lf 6375612447) (lf 6375612447)) (lf 106115288703129) (lf 8855446076609906966672) (lf 3162371)) (node (node (lf 88253503491431971867082756) (lf 128658162139236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298023808193998979228) (lf 123710025195727) (lf 3211577))))) (node (node (node (node (node (lf 286739) (lf 3309885) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 131957099724906) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956079) (lf 53332689952801)) (node (node (lf 1302673) (lf 1785989) (lf 1302673) (lf 1302673)) (lf 3288703019) (lf 97926681115943859833552900) (lf 486447590205374506)) (node (node (lf 711652314142883974) (lf 704529) (lf 711652314142883974) (lf 711652314142883974)) (lf 7084346957107568115856) (lf 5436448843) (lf 110621361578709332567638062)) (node (node (lf 6375596055) (lf 14631256122) (lf 6375596055) (lf 6375596055)) (lf 34638710399027) (lf 5839151171) (lf 3252619))) (node (node (node (lf 172037) (lf 3195211) (lf 172037) (lf 172037)) (lf 10846892702916925472774) (lf 35738356260897) (lf 7181475939)) (node (node (lf 1319057) (lf 1187847) (lf 1319057) (lf 1319057)) (lf 12684992677) (lf 4899528771) (lf 68726792478797)) (node (node (lf 119309428007061) (lf 1032209) (lf 119309428007061) (lf 119309428007061)) (lf 33538930286629) (lf 1941709) (lf 62129655382064)) (node (node (lf 35736342749209) (lf 12885884992) (lf 35736342749209) (lf 35736342749209)) (lf 103366643761306) (lf 47834259308566) (lf 3211535))) (node (node (node (lf 40134926082057) (lf 3244397) (lf 40134926082057) (lf 40134926082057)) (lf 252227970163572744) (lf 141300197728417) (lf 486444291670442020)) (node (node (lf 46730922074131) (lf 704519) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 44535120437257) (lf 139104127639781)) (node (node (lf 102815008776339) (lf 10201579544) (lf 102815008776339) (lf 102815008776339)) (lf 1564857) (lf 14966972619) (lf 811091)) (node (node (lf 123708011454621) (lf 125358553464916) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311901) (lf 15101288653) (lf 3277083))) (node (node (node (lf 9887797121271134814212) (lf 10201636888) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 58827831861283) (lf 13356277955) (lf 60479716769830)) (node (node (lf 99516339658901) (lf 1032199) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446957) (lf 8560262142083443753096) (lf 7584211051)) (node (node (lf 12684861595) (lf 105565196386356) (lf 12684861595) (lf 12684861595)) (lf 66524816023593) (lf 101553901350691461298487312) (lf 8523595838)) (node (node (lf 11476967587) (lf 15705260138) (lf 11476967587) (lf 11476967587)) (lf 106115557138589) (lf 1135030265628426396) (lf 3260715)))) (node (node (node (node (lf 1204357) (lf 3277119) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 16107110512) (lf 99517413531813) (lf 99517413531813)) (lf 11732417495893935505438) (lf 53332622835744)) (node (node (lf 1433735) (lf 15301910628) (lf 1433735) (lf 1433735)) (lf 4094042157) (lf 125907840311491) (lf 130857723322538)) (node (node (lf 31337759301653) (lf 15033171985) (lf 31337759301653) (lf 31337759301653)) (lf 3959857203) (lf 7315529805) (lf 131957436268718)) (node (node (lf 10805829783) (lf 131953878499386) (lf 10805829783) (lf 10805829783)) (lf 279256166205636650) (lf 46734814781461) (lf 3326211))) (node (node (node (lf 1220741) (lf 3178833) (lf 1220741) (lf 1220741)) (lf 783718705347707014) (lf 292768064666533936) (lf 811075)) (node (node (lf 1543675923) (lf 11274616839) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 47834057990211) (lf 62129722662957)) (node (node (lf 7969822186296669536392) (lf 102264782405656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 270246767524986900) (lf 7449747535) (lf 141303419347121)) (node (node (lf 53328528777241) (lf 13422477384) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026797) (lf 119311307448473) (lf 3326223))) (node (node (node (lf 110512261243017) (lf 3342703) (lf 110512261243017) (lf 110512261243017)) (lf 128104984289447) (lf 9445602264933595480224) (lf 128108474179749)) (node (node (lf 46731190542357) (lf 15033171975) (lf 46731190542357) (lf 46731190542357)) (lf 12819226795) (lf 43985364615176) (lf 139104127639725)) (node (node (lf 837756402579759250) (lf 109962437656616) (lf 837756402579759250) (lf 837756402579759250)) (lf 1564839) (lf 16040845519) (lf 2072701)) (node (node (lf 8265006124671624773776) (lf 138552693194836) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 95509714830349899919622172) (lf 16980336853) (lf 3293473))) (node (node (node (lf 1417349) (lf 12080685108) (lf 1417349) (lf 1417349)) (lf 102816082665643) (lf 1613893) (lf 132506789159081)) (node (node (lf 6641530511650192507012) (lf 11274616849) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 91882494649641645491191824) (lf 113813212455107) (lf 8523751535)) (node (node (lf 1319069) (lf 14631206964) (lf 1319069) (lf 1319069)) (lf 12953526453) (lf 132505178595529) (lf 141304224686273)) (node (node (lf 29139809902627) (lf 1785982) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 53332690001951) (lf 3309873)))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 1032312) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405471) (lf 17248821471)) (node (node (lf 1695919) (lf 16107217008) (lf 1695919) (lf 1695919)) (lf 7315365933) (lf 125908377215173) (lf 1941613)) (node (node (lf 252219172996694036) (lf 15704342545) (lf 252219172996694036) (lf 252219172996694036)) (lf 3959840787) (lf 13758980293) (lf 62129856946257)) (node (node (lf 12819095707) (lf 109964048269376) (lf 12819095707) (lf 12819095707)) (lf 279255615845777434) (lf 5704810516) (lf 3227913))) (node (node (node (lf 73735) (lf 3277139) (lf 73735) (lf 73735)) (lf 26940786663433) (lf 106115691421881) (lf 1876069)) (node (node (lf 3422740499) (lf 12482723847) (lf 3422740499) (lf 3422740499)) (lf 3154468903) (lf 113812943986883) (lf 68726792429613)) (node (node (lf 32437673631771) (lf 10201251864) (lf 32437673631771) (lf 32437673631771)) (lf 103915996881045) (lf 6375989319) (lf 132506789224625)) (node (node (lf 87046200935750735069642768) (lf 128656283091016) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064504349) (lf 119311240331416) (lf 3277077))) (node (node (node (lf 237585) (lf 57349) (lf 237585) (lf 237585)) (lf 6789194545579406164104) (lf 4765294659) (lf 129757741613220)) (node (node (lf 83418980732527781374738436) (lf 15704342535) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040583343) (lf 128107132035269) (lf 139104396091597)) (node (node (lf 1946378261) (lf 123156577386536) (lf 1946378261) (lf 1946378261)) (lf 1515577) (lf 62127843434569) (lf 8389492796)) (node (node (lf 3422855203) (lf 15301640278) (lf 3422855203) (lf 3422855203)) (lf 106115557187741) (lf 15101239501) (lf 3309861))) (node (node (node (lf 1679533) (lf 12885991488) (lf 1679533) (lf 1679533)) (lf 129205167038635) (lf 55530505150531) (lf 131957033337000)) (node (node (lf 1237015) (lf 12482723857) (lf 1237015) (lf 1237015)) (lf 132503030849709) (lf 129207314784459) (lf 69826572574767)) (node (node (lf 1302559) (lf 131953475846196) (lf 1302559) (lf 1302559)) (lf 12953526425) (lf 132506252353741) (lf 141304157569216)) (node (node (lf 55528357437477) (lf 15033368672) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697948) (lf 69825364418591) (lf 3277107)))) (node (node (node (node (lf 1597603) (lf 3211591) (lf 1597603) (lf 1597603)) (lf 1368103) (lf 12819325087) (lf 15101206689)) (node (node (lf 270353) (lf 16912523388) (lf 270353) (lf 270353)) (lf 15906218155) (lf 8412670172895966150788) (lf 62129722712109)) (node (node (lf 88520954929301) (lf 983057) (lf 88520954929301) (lf 88520954929301)) (lf 31339638579221) (lf 1712333) (lf 62129789829200)) (node (node (lf 14966841503) (lf 123158187999296) (lf 14966841503) (lf 14966841503)) (lf 105015911211163) (lf 52232641470535) (lf 3260685))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (lf 2066251531580122365960) (lf 106115691389105) (lf 59930162274341)) (node (node (lf 10403111059) (lf 13422362631) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 1646665) (lf 132507057873125)) (node (node (lf 102815008792731) (lf 128653061865496) (lf 102815008792731) (lf 102815008792731)) (lf 101167217803412) (lf 14027448519) (lf 8892402629997261095088)) (node (node (lf 123705863954585) (lf 13422805064) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977645) (lf 14698504347) (lf 3277079))) (node (node (node (lf 368645) (lf 1187845) (lf 368645) (lf 368645)) (lf 8560118009301034107016) (lf 5033746499) (lf 7382777926)) (node (node (lf 117108257235091) (lf 983047) (lf 117108257235091) (lf 117108257235091)) (lf 62125695688745) (lf 7969930299079227113608) (lf 8855504637150434525356)) (node (node (lf 4093878293) (lf 11275272232) (lf 4093878293) (lf 4093878293)) (lf 31339638497305) (lf 62128917192781) (lf 140754468831420)) (node (node (lf 6644097059) (lf 16912449622) (lf 6644097059) (lf 6644097059)) (lf 139100906021045) (lf 16980385949) (lf 3309863))) (node (node (node (lf 647185) (lf 14228168788) (lf 647185) (lf 647185)) (lf 837765199746654370) (lf 55531042054213) (lf 59930565173291)) (node (node (lf 10256777031044682629126) (lf 13422362641) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 106114751766697) (lf 129207314768067) (lf 69826438324303)) (node (node (lf 2080595991) (lf 105565599039546) (lf 2080595991) (lf 2080595991)) (lf 101716973658265) (lf 8855446076609772716176) (lf 3187075)) (node (node (lf 88255274378863047984037892) (lf 131956697071716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1564735) (lf 123710025195679) (lf 3277113))))) (node (node (node (node (node (lf 548883) (lf 3162431) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 15704457322) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956063) (lf 6510329936)) (node (node (lf 1433745) (lf 15033171973) (lf 1433745) (lf 1433745)) (lf 3020251173) (lf 112713432342723) (lf 495454789460115498)) (node (node (lf 1253401) (lf 1187926) (lf 1253401) (lf 1253401)) (lf 8855234388183685070992) (lf 5167996997) (lf 132507192090831)) (node (node (lf 6375858207) (lf 123157785346106) (lf 6375858207) (lf 6375858207)) (lf 34638710399019) (lf 5839151123) (lf 3260675))) (node (node (node (lf 303109) (lf 3244363) (lf 303109) (lf 303109)) (lf 96218610196643) (lf 35738356228129) (lf 6778806339)) (node (node (lf 1450129) (lf 1105937) (lf 1450129) (lf 1450129)) (lf 15906218149) (lf 47834058006599) (lf 68726792478765)) (node (node (lf 6789122479188201341064) (lf 1187966) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538930286613) (lf 1695823) (lf 141303419363561)) (node (node (lf 53328528793625) (lf 138551351017536) (lf 53328528793625) (lf 53328528793625)) (lf 104466155389082) (lf 51682885550102) (lf 3244303))) (node (node (node (lf 79790579942186610048679940) (lf 3309933) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318121824421) (lf 7121298999747529801888) (lf 59380406452260)) (node (node (lf 46731190509587) (lf 1106006) (lf 46731190509587) (lf 46731190509587)) (lf 12819243183) (lf 43985364631620) (lf 130307900350669)) (node (node (lf 120407194820755) (lf 98967321215016) (lf 120407194820755) (lf 120407194820755)) (lf 1515687) (lf 16040714443) (lf 811059)) (node (node (lf 123708011454617) (lf 128657088397396) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810925) (lf 16980386011) (lf 3178785))) (node (node (node (lf 1286289) (lf 11274616837) (lf 1286289) (lf 1286289)) (lf 10994520702001000833058) (lf 13624713411) (lf 132506789388489)) (node (node (lf 117108525703317) (lf 1106046) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446953) (lf 1486230763086635074) (lf 69826572574827)) (node (node (lf 1286299) (lf 109963242962996) (lf 1286299) (lf 1286299)) (lf 66524816023577) (lf 114912858317001) (lf 69826371108926)) (node (node (lf 11476983971) (lf 16107913328) (lf 11476983971) (lf 11476983971)) (lf 139101174472885) (lf 1826911) (lf 3309867)))) (node (node (node (node (lf 1335429) (lf 3309887) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 138554572243056) (lf 125905692598437) (lf 125905692598437)) (lf 11732696719070832476190) (lf 6510215200)) (node (node (lf 1695879) (lf 15704342533) (lf 1695879) (lf 1695879)) (lf 7315267629) (lf 125908377182403) (lf 1071986469458493610)) (node (node (lf 18143619768329) (lf 15033573472) (lf 18143619768329) (lf 18143619768329)) (lf 3557187619) (lf 7315497029) (lf 131957436039342)) (node (node (lf 12819112095) (lf 12483231802) (lf 12819112095) (lf 12819112095)) (lf 279256166205636634) (lf 5704925252) (lf 3350935))) (node (node (node (lf 1351813) (lf 3211601) (lf 1351813) (lf 1351813)) (lf 1384489) (lf 292768064666533920) (lf 811043)) (node (node (lf 1812111379) (lf 11275395112) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 5839052867) (lf 68727060930637)) (node (node (lf 7969822190145161576584) (lf 105563317338136) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 252230719546621972) (lf 5302214727) (lf 132507057660081)) (node (node (lf 53330676293661) (lf 14631370824) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026781) (lf 123709622395033) (lf 3178773))) (node (node (node (lf 6198790635083801870468) (lf 3252619) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104984289445) (lf 9445602264933327044768) (lf 129757943210180)) (node (node (lf 46732801155093) (lf 15033491552) (lf 46732801155093) (lf 46732801155093)) (lf 16040452267) (lf 119310502125765) (lf 139104396091621)) (node (node (lf 981871590655615122) (lf 116559507521576) (lf 981871590655615122) (lf 981871590655615122)) (lf 1564823) (lf 8781650092566125297862) (lf 1024108)) (node (node (lf 1335331) (lf 14228111444) (lf 1335331) (lf 1335331)) (lf 95509714816837451367415836) (lf 14698586269) (lf 3178789))) (node (node (node (lf 1679493) (lf 12482723845) (lf 1679493) (lf 1679493)) (lf 129204361732267) (lf 46734143692867) (lf 131957033566408)) (node (node (lf 7822122132367603810436) (lf 11275477032) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 91882494649641645356941328) (lf 129206509478091) (lf 7584211023)) (node (node (lf 12684861589) (lf 123157382692916) (lf 12684861589) (lf 12684861589)) (lf 12416622761) (lf 132506252353743) (lf 141304224555201)) (node (node (lf 55528088969251) (lf 125359358771296) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 69825498701903) (lf 3162419)))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 16912466044) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12953575599) (lf 17248821465)) (node (node (lf 927837191354318982) (lf 983045) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879686315) (lf 125908377247941) (lf 62129722712165)) (node (node (lf 252215324504653832) (lf 15704662122) (lf 252215324504653832) (lf 252215324504653832)) (lf 11289668610479358230546) (lf 1679563) (lf 62129856946225)) (node (node (lf 14966579355) (lf 116561118134336) (lf 14966579355) (lf 14966579355)) (lf 105016045559979) (lf 14564368581) (lf 3178765))) (node (node (node (lf 188423) (lf 3162463) (lf 188423) (lf 188423)) (lf 31338833174537) (lf 106115691421873) (lf 59930162520133)) (node (node (lf 5570224147) (lf 12483354682) (lf 5570224147) (lf 5570224147)) (lf 4228243499) (lf 109964519030918) (lf 110016382146554406048989228)) (node (node (lf 1270031589472165906) (lf 14630977560) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 846777897163456660) (lf 7449731143) (lf 141303419117745)) (node (node (lf 87046201075363972919820304) (lf 131954818023496) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570860085) (lf 123159866572952) (lf 3162391))) (node (node (node (lf 368657) (lf 1105925) (lf 368657) (lf 368657)) (lf 8560118009301034123428) (lf 5033730115) (lf 1062977070777794724)) (node (node (lf 83418980840616371454885892) (lf 15704580202) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 8781505959783715651750) (lf 128107668906181) (lf 139104396091565)) (node (node (lf 4093878299) (lf 125355600674856) (lf 4093878299) (lf 4093878299)) (lf 35737953542185) (lf 62128917192783) (lf 8389492796)) (node (node (lf 6644080675) (lf 15704342614) (lf 6644080675) (lf 6644080675)) (lf 139101174472891) (lf 16980386005) (lf 3162407))) (node (node (node (lf 918828892453732484) (lf 13422362629) (lf 918828892453732484) (lf 918828892453732484)) (lf 129204361715875) (lf 55531042021443) (lf 1925227)) (node (node (lf 47830433718291) (lf 12483436602) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783081) (lf 120410416439491) (lf 8523735147)) (node (node (lf 2214846487) (lf 12080578612) (lf 2214846487) (lf 2214846487)) (lf 12416524441) (lf 132506252353737) (lf 141304157438144)) (node (node (lf 55528894308389) (lf 138553498501216) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 12913153249393488019486) (lf 3309875)))) (node (node (node (node (lf 873787397950718084) (lf 3227975) (lf 873787397950718084) (lf 873787397950718084)) (lf 2751782947) (lf 864796144299262110) (lf 17248821409)) (node (node (lf 401425) (lf 1032197) (lf 401425) (lf 401425)) (lf 11879686309) (lf 8412670172896167501956) (lf 68726792478821)) (node (node (lf 119307280507029) (lf 1187960) (lf 119307280507029) (lf 119307280507029)) (lf 33538661834789) (lf 15906513101) (lf 62129789829168)) (node (node (lf 8191210140627843104918) (lf 125357211287616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466222637226) (lf 52232641372183) (lf 3293453))) (node (node (node (lf 1237127) (lf 3342687) (lf 1237127) (lf 1237127)) (lf 252227970163589156) (lf 141300197744825) (lf 59380406698052)) (node (node (lf 84672462880915) (lf 13422878792) (lf 84672462880915) (lf 84672462880915)) (lf 7449600047) (lf 44535120453701) (lf 139104396091627)) (node (node (lf 102814874558611) (lf 131951596797976) (lf 102814874558611) (lf 102814874558611)) (lf 103366241058964) (lf 14966989007) (lf 9445818464107209818288)) (node (node (lf 123708011454623) (lf 14227783764) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977629) (lf 122610245001371) (lf 3162395))) (node (node (node (lf 368669) (lf 1089553) (lf 368669) (lf 368669)) (lf 1400875) (lf 5570617411) (lf 7382777894)) (node (node (lf 99516339626131) (lf 1106040) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446959) (lf 8560226109437932765320) (lf 9298240007368015970476)) (node (node (lf 270233571774644244) (lf 138549740404776) (lf 270233571774644244) (lf 270233571774644244)) (lf 66524279119913) (lf 62128917192777) (lf 69826438225983)) (node (node (lf 6644129827) (lf 1032278) (lf 6644129827) (lf 6644129827)) (lf 139100906021037) (lf 16980287693) (lf 3162411))) (node (node (node (lf 385031) (lf 704517) (lf 385031) (lf 385031)) (lf 1053937981860438178) (lf 55531042086981) (lf 495455339820105802)) (node (node (lf 10268893331) (lf 13422960712) (lf 10268893331) (lf 10268893331)) (lf 132503030833321) (lf 981897982156300482) (lf 69826438324271)) (node (node (lf 4228112411) (lf 109963645616186) (lf 4228112411) (lf 4228112411)) (lf 106115288604825) (lf 5839167571) (lf 3195139)) (node (node (lf 88255274414894044026257412) (lf 15301804132) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738356244527) (lf 123160269275294) (lf 3309881))))) (node (node (node (node (node (lf 548899) (lf 3211583) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 138554169589866) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 6510329888)) (node (node (lf 1695889) (lf 15033475168) (lf 1695889) (lf 1695889)) (lf 7315234859) (lf 117111478853827) (lf 131407411765419)) (node (node (lf 18143619768341) (lf 1785873) (lf 18143619768341) (lf 18143619768341)) (lf 8855301943827497320592) (lf 7315497035) (lf 132507192090799)) (node (node (lf 3468267126628559306774) (lf 125356808634426) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 34638576115755) (lf 12470386349580669698066) (lf 3285391))) (node (node (node (lf 565253) (lf 3293515) (lf 565253) (lf 565253)) (lf 11342766243) (lf 35738356162593) (lf 6778806307)) (node (node (lf 1712273) (lf 1187975) (lf 1712273) (lf 1712273)) (lf 15906349229) (lf 5302198343) (lf 68727060930661)) (node (node (lf 7969714099905612644488) (lf 92369177608216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661720085) (lf 5436465223) (lf 132507192074417)) (node (node (lf 53330676293663) (lf 12885934144) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 123709622493385) (lf 3260687))) (node (node (node (lf 79791760533807327459983364) (lf 3342701) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 92919941079177) (lf 9445602264933595545776) (lf 130307766132933)) (node (node (lf 46732801122323) (lf 1785863) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 40136872591368) (lf 130307900350637)) (node (node (lf 120409073901723) (lf 102265856147496) (lf 120409073901723) (lf 120409073901723)) (lf 1515671) (lf 14966972615) (lf 679987)) (node (node (lf 7084274890716363292816) (lf 131955623329876) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570810909) (lf 15101288605) (lf 3211553))) (node (node (node (lf 1417361) (lf 11275378728) (lf 1417361) (lf 1417361)) (lf 10994736874783114616866) (lf 13624729795) (lf 132506789388457)) (node (node (lf 117110136316053) (lf 10200743953) (lf 117110136316053) (lf 117110136316053)) (lf 91880723694654925561987088) (lf 1486246156383649867) (lf 62129856929871)) (node (node (lf 10805813397) (lf 116560312827956) (lf 10805813397) (lf 10805813397)) (lf 66524279021593) (lf 123709085573325) (lf 69826371108926)) (node (node (lf 93469629776035) (lf 1785976) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472877) (lf 53332690001999) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 16107159664) (lf 125906229469349) (lf 125906229469349)) (lf 12953575611) (lf 15101321433)) (node (node (lf 1433759) (lf 15704563818) (lf 1433759) (lf 1433759)) (lf 4094009381) (lf 117111747322053) (lf 129758144315562)) (node (node (lf 31337759301641) (lf 15301640209) (lf 31337759301641) (lf 31337759301641)) (lf 3557187603) (lf 486432745389113412) (lf 131407344681134)) (node (node (lf 14966595743) (lf 138550948364346) (lf 14966595743) (lf 14966595743)) (lf 279256166205571098) (lf 5704925204) (lf 3178761))) (node (node (node (lf 1613957) (lf 3244369) (lf 1613957) (lf 1613957)) (lf 26940786663461) (lf 292768064398032928) (lf 7181459523)) (node (node (lf 3422724115) (lf 12080021511) (lf 3422724115) (lf 3422724115)) (lf 4228259887) (lf 5839118407) (lf 68727060930605)) (node (node (lf 7969822190145161560200) (lf 109961363914776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 270246767524872212) (lf 6375989323) (lf 141303419314385)) (node (node (lf 53330676293657) (lf 123158724870216) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311931) (lf 123159866671304) (lf 3195157))) (node (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128105521160357) (lf 9445602263833815416992) (lf 129757943210148)) (node (node (lf 46732801187861) (lf 15301640199) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 128106595147973) (lf 132507057823949)) (node (node (lf 1286173) (lf 11274993704) (lf 1286173) (lf 1286173)) (lf 1368215) (lf 1712209) (lf 8389492796)) (node (node (lf 2617548835) (lf 1785942) (lf 2617548835) (lf 2617548835)) (lf 106115557187765) (lf 16980336845) (lf 3195173))) (node (node (node (lf 1417373) (lf 12483338298) (lf 1417373) (lf 1417373)) (lf 102815948431523) (lf 55530236715075) (lf 131957033566376)) (node (node (lf 7822230220957683957892) (lf 12080021521) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 97318524526761) (lf 120410282221763) (lf 7584210991)) (node (node (lf 1286293) (lf 125356405981236) (lf 1286293) (lf 1286293)) (lf 12416622745) (lf 123709085556937) (lf 141303419248833)) (node (node (lf 55528894275619) (lf 128657893703776) (lf 55528894275619) (lf 55528894275619)) (lf 7084401006900703232156) (lf 69825498701855) (lf 3195187)))) (node (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (lf 8412526037914533249156) (lf 12953575583) (lf 15101272225)) (node (node (lf 1187857) (lf 1089656) (lf 1187857) (lf 1187857)) (lf 11611234469) (lf 7822338331541218279556) (lf 68727060930667)) (node (node (lf 252219172996694024) (lf 16107044881) (lf 252219172996694024) (lf 252219172996694024)) (lf 1482805) (lf 15906480331) (lf 62129856716849)) (node (node (lf 12819095703) (lf 12885606464) (lf 12819095703) (lf 12819095703)) (lf 105016045559963) (lf 14295802005) (lf 3195149))) (node (node (node (lf 319495) (lf 3211615) (lf 319495) (lf 319495)) (lf 31339370061861) (lf 106115691421857) (lf 59930162520101)) (node (node (lf 10134659219) (lf 12885426183) (lf 10134659219) (lf 10134659219)) (lf 7449468971) (lf 113263121064070) (lf 110016824881924623630434348)) (node (node (lf 1270046982634954770) (lf 123155503644696) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 103366442524836) (lf 7449862223) (lf 9445818464107210014928)) (node (node (lf 88521357631641) (lf 13422755912) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860077) (lf 14967070923) (lf 3211543))) (node (node (node (lf 630801) (lf 1089543) (lf 630801) (lf 630801)) (lf 8560118005452542083208) (lf 5570601027) (lf 7449894983)) (node (node (lf 86321931657363) (lf 16107044871) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 128106595131529) (lf 139104127590605)) (node (node (lf 2214830101) (lf 128654135607336) (lf 2214830101) (lf 2214830101)) (lf 35737953542169) (lf 53331750395977) (lf 17249050861)) (node (node (lf 2886000675) (lf 16107044950) (lf 2886000675) (lf 2886000675)) (lf 103916399665325) (lf 15101239453) (lf 3211559))) (node (node (node (lf 253969) (lf 13422862408) (lf 253969) (lf 253969)) (lf 129205167055019) (lf 46734412161093) (lf 61030211084363)) (node (node (lf 47830836387863) (lf 12885426193) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849705) (lf 129206509461699) (lf 7449960527)) (node (node (lf 4228128799) (lf 138550545711156) (lf 4228128799) (lf 4228128799)) (lf 106115288703145) (lf 8265082710607389065360) (lf 141303352131776)) (node (node (lf 55528894341157) (lf 15033417824) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 12913288357932668928030) (lf 3178809)))) (node (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (lf 3154452519) (lf 1581121) (lf 9445746397715736690848)) (node (node (lf 663569) (lf 1089662) (lf 663569) (lf 663569)) (lf 12685025453) (lf 1630279) (lf 59930565189709)) (node (node (lf 88520954929289) (lf 16912449553) (lf 88520954929289) (lf 88520954929289)) (lf 33538661834773) (lf 1679557) (lf 508967238280806448)) (node (node (lf 1318945) (lf 128655746220096) (lf 1318945) (lf 1318945)) (lf 104466222637210) (lf 51682885648454) (lf 3326221))) (node (node (node (lf 1368199) (lf 3178861) (lf 1368199) (lf 1368199)) (lf 252224121671548936) (lf 141300197744817) (lf 59380406698020)) (node (node (lf 1220629) (lf 14227767303) (lf 1220629) (lf 1220629)) (lf 4058562945784431853606) (lf 40136939708425) (lf 132507057873101)) (node (node (lf 120407060603027) (lf 10201530392) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163456660) (lf 16040730831) (lf 9445818464106941382832)) (node (node (lf 106113677893785) (lf 14631469140) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311925) (lf 122060489179290) (lf 3195163))) (node (node (node (lf 630813) (lf 1187973) (lf 630813) (lf 630813)) (lf 25841543503907) (lf 6644359235) (lf 6577242150)) (node (node (lf 117108525670547) (lf 16912449543) (lf 117108525670547) (lf 117108525670547)) (lf 35737416605737) (lf 8560262138234951729288) (lf 9298226494919463764140)) (node (node (lf 10805813403) (lf 11275321384) (lf 10805813403) (lf 10805813403)) (lf 66524279119897) (lf 101553310987325458780586000) (lf 8523726942)) (node (node (lf 3615787041520735256611) (lf 15034171488) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139100906021021) (lf 16980287645) (lf 3195179))) (node (node (node (lf 647215) (lf 1089622) (lf 647215) (lf 647215)) (lf 1053944579064422562) (lf 97926090784102505085681668) (lf 495455339820105770)) (node (node (lf 10671562903) (lf 14227767313) (lf 10671562903) (lf 10671562903)) (lf 132504104607917) (lf 1053955576194228418) (lf 8523735119)) (node (node (lf 6375596059) (lf 116560715481146) (lf 6375596059) (lf 6375596059)) (lf 864792845361676440) (lf 5704933443) (lf 3219847)) (node (node (lf 95119098552483) (lf 138553766936676) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244511) (lf 122610177917086) (lf 3178813))))))
set_option maxRecDepth 524288 in
private def p2464015 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17042ff4b7b8d4e1d325bcc3a708892dde073812e96eb1bac3af4b738dc618a432d4b55893e2d52211c4230c0d2dc60fa8a5c96df07d43204b6d8d2618f25b5c0cd06592da62ae860496bb0dcc096460f8bca021c04189250bfa17fc30785c50b722d7449088f90ec61d441fd8401074e0e7c47a4b6786e604925b2c57d161d2d765b38901120a2d745b288e9014a028c5a880cd11e20dac22783a707ca1d444904b65814602845b24b67810e020c30985fc96cb049c5b1c0bf16a12d861d3875096bf06bc3034b5d81e62404482857d0bca16825adc57d0b412d66172871c96af15f42c64b558dc2196a5a9c6e50ebd2d462be858e969f06943054b4d8afa1d225a5c6230c7d2d2627f85be968f1bd432d4b458bd21d7a5a1c55d0e352d062ae8722967f12a432f4b3d87aa23d259dc6f50cb92ce61b5844e966f11e431e4b358b061dea599c0bf16630dbc19d4b2f86261d22596c57f0b0228c2595c6230d3e11f431e4b29817e0cea593c69d0e9d2c963118b238d2a18f23bec8510ef92c860d68a3f947e02023ecc28f051210c23c1c0810f4a1e0c3ec8222963f1a1433f850709c92c76064832a952703345494b1b8b8a242258cc35906160ea419447958f2a018a58bc40f08892c562be8b0c96270c3c3bd4a3787f60e723bdc77b146d2c461fd83a708952c3e254859e961b03342c74b0b877e1d42584c0cd06552c1e34b874c960b11ec31e476588021d92410c84f10410fce232851309350fc61f9806f07e12c0e3b58b030bba29fa581c75b0bbe2aba563c573158d29fe1f48a7e96031764546875b0bb629fa36fc52300ea176c36f4aff8a3e125a57ec51f09352bee57a8af98db2290257bcaf50daa290257ac75b07ce2902579c35b15e3010c08c4a418ba22902577c37d038a04b2568c5ad0c3d2a661f28338950f0c042234a85953221e2540c6930c992926370875e90a7223434e88888cc70a8c03a4059912a21f402c836706be0d94432886910e20d4c56883a715090166543886910fa03dc524889d00b22164012802300420cb453781190e8a214c0da87c50ef61e844028a8108160ae415e86630b3a1d7a429c85910a617a4553875f15a61c0456bc08108162b2e3d3884910152a1e43e80f7149221c41b5889d01e6008c010811914ee22245778891150e1dac3b78ad6950f067c438836b00b2216454381b50f8a1dec3d08a8107f62b2c226830110c92a1e1b58aa707f60d4410d8a8695df03cc3758a7b0ebe0fec2ce835115cf086c3304ad7913a22143b885e9154e1d7c1fd86f515962234572886494932274012802300422b5c434832d065e29bc08c8745074e108c1df886d035e1d8444c88850dd629243b4889095af227401180211532046443c81af110a2b5c2ea889895af1d440128021084610a45738ad695db083c333864e95d718a4574c4a90cb52b9e3b08a770dd61bd44448891111a2b9610786670d76193a542ca7715092ace2948ab295c70ddc54f4a8386ee2a0a41ac84f10692b8617a844495bf009c56ec0230b251eae1e783368f1b02043c687aa8f0f1e9c3c388390be9292642d8027004a007c524875b02ca1a4c29180750c861b644444adb829216fa56cca7711112b5e121886495ab1b3c03a4ad38dfe1d7a568c35310b6007c54c887914ee2224107833707c20f8c03a83e5092a2264567c653159b1a4c3a74acb804a00841b58351043608fa564c4930c992b1e3678740955f1b4c5574ac589522b0e3758ac18c42196a55fc4a9157b188432f4abb8c421bac32e4ab9859e025255bc49f0cb52ad62f6860b156714ac3af4ab18bca1d7a557c6d500e92ab637a86628f7b213c3de4aab8ec614dc3b047bf90a21efa554c6a714b92a9e2f48762954b1234545c4eb08d12a1e1b5844d113a2a1c2f488650ebe0c045454aa38b3e14d43af4aa18de21d7a54fc30108992a761ed839e95370efc1974a99804e008c5494a4990b6007c5244a978c52197254ac49500e92a4e2be859095230ebc3a84a8f87aa0e7a546c6d900e92a2e3758890951317943b14a87804a008411f4a8190b2214c3b187610a6e2a02542c889041e0cda541c301089d2a06380808094ff0f9c03a4a7d8ed21b343ad4a7b8dd61d8253bc62114ed29e6244801c94ef009c012864094eb129c32d4a738c421902524c3a30eb6176c2918a4894e321343ec4a6f861629b6012802306591e8e040877f0f4529ae361875a94d312bc2cf85370cb51dfe3bf87bf02692076426881c94cf0f943ad4a65895e18a437b865a8fc721243f14a6386160ed41944a618a3e01d252fc47b0c812976310863e94b70f8403a4a5988aa141427284811042213c4084a578ca2193c29086d100e92956328864f0a42125a527c549149d294e31186950cfd29460f4833c949f0b4c04a4a4d89f609e400e4a4b8c461a12524c29b00e928865108008948f02fc2c74a4588ea18f2521c47b0b1928be00481f7145d29062e780748a2f1a2c34882a70a2e01d251fc7a3147b018c3bf879694771b8c32e4a398ef6031c51bc779001128d627d868e9467033c518c009145f018c3bc884f0f2928b63d0884f105528ae36586c900e928a61e7839e944f1a9c512c3bf0e9d288e25984f508d12886040877d10a21e8a50fc7a301012876232868894370dd40964a1981ce166250bc20f0ca1) (q (ReplayFast.packedGroup 6 0x15e2075c02b01d503b601580ec81df00ac0774305814a0c12181c0a506050c260528308838f028c0e3404d80760132027c03b009d072605181c8949f01045274103807a040a24bc02f092d03c601580f0860f029418341cb8146072a115c03f0455126e017849a893300bc24c449d805e127210cc02d043108560168214842f00b410b4213805a084a0afc0a302bd1e5e289879687e700bc1f94c25835e0d5c2164c2382e2178c03983f89843012c0964c1f89f21a3a60ec1c3089d306e35e875a98331ce429f874084ab103c12a4c178096138260ac4f90a992f1e2f78bc69827012c0974c11841a096a607c82109c9303624484689817124432a4c098d8a1a24289864c980f06541cf4c058d7e1b0403a4c0394561d6a600c27307391e863d0808097ff0a6c13e4bfd8a3e194a5fdc4c90996114c2414bf9878e1d425fbc5ef0ec52fd606483c706551e1e3c380808f3b018c41d879c97e71d0c31e4bf18d26194a5f7c6970e9d147639c851d0e7d2fb60e1844a97d718844e14acb959602023bec77d00112056426881497cf0e9c1ce481390a2204a5f0c1e304312f6e025812497b30a5c1ce4bd18dea1d7a516c561145a02025e7c27907392f260f4832894f3083c3d54a4d893e2f820afc18902be072212ac37104aa0d4410d89cd137a29344e18a79135212a432f86610e8618a437086eb0b3e27144e385e90d760c0433389c10ede1ce253cca4d13860dc412a8351044e08a44e689bd120221ec3348a790dc21bac37a89c7138a0c045e78bd30d76058c4e0873b04e6153c5e4819f0c1529e61a8821b1182240432e875f0cc217942f4849f138226fc53c8095037a051c0ce4a798c522714460887b17b213e456d801c949b0dc412a8351043626f43108a4d167e26a2526c62106e209541a8821b139a26f4480887b157619744e386e10dea0c043358bd3138a27040b185e904e62f240cf860b0a9e1cfc39d84430d7e0e7c0af807484ab0d3c1b8890110f629e412a8a4d138e0c04333844d088e09640c5816907a2047c03a8ac70391293612a8a7901e627344de86eb149a2f444d48bd589522f52526c6eb1182240443d875f0bca26fc57d8bdb17d6272a12aca79069e03cc1b889cd137a2304480887b138629344e38301089a111c0c58169079e0f4403a825513522f0c2f489c10b8626fa12ac66b04b209540258219002e040a526c621139a26f43758a4d17a22ba44d44a4d8dd6230443d875f0bca26fc5ed8191149a0e944e28be584ba294a5edc8c102062f9c05d8a8f13952f4653c8371139a26f443d80fd00961d7c2f489c1038a16b42248bdb025d29e61a780f306e227344de890114f2271c180876f138217a43af8bc30dc226a4335825917a2012c0c584430392057c1cf4a79869e03cc1b889cd137a230443d86eb17ca270c3af85e50bd227044df876d13962f5424f84a9135229e45f38beb949a2fa25f3c8c112022f9c5f4cb07138929e62d68a7897cf040c05d83a50b7e09dc27c809494f319a407e804b04ae137c1018a7897ab2f5432d4be5939a1bac1b889bd0c421d7c2f489c10eda2b0c4e5859b0d4e1d2431f874f03d20c743d5896697c711ac5f0c54f09b52f7e38e81e905ae094a5eec3a70e9d2f6e1e783d301dd2f663108629138627142448bd789ee11a25eac7430b452f4e3b785750e7d2f46480887b089a11143b583a707a60f444e5874f00ea1a4c2b8873a979f240443d85e9179e27040e1876f0aea2b543a04a4d828e04041d28a4d0b7d2f3e480887b0bd227044df876f08920f4c1e885c300e92f36248864c9797086c07983509793240443d844507a601d435f868909e626fa0b1c3a5073a058c28b4ad58da22b525e3c2e701021e843f34819909e20625e2c07100de1b6a5e1c4a90b492e8e5d18750978317cc3b14bbf92a627c44fb898505ca10042154bbd859a09f25ddc5df0bba01d25dcc5d90bb601d25dbc5270b3d2ed62ae86e30d2e1c6a5d9c33b066e05b40764bb193120ebc4cf4a5594aa00bc3284baf8c422c125d5c2030c9d2ae601f8ab896cf232404a47a1909e1e823cbc46509fd097e48289090b9624042be85c5121a244445180970c422eac2d8810504be163c32d8a690cbe168c2cf82bb015617ac3bcc08101f21e9c42487ba84bf241424f89090b9617144868bab0b5e16c448889010afa029c0508b6711f21634235847d09ba163c49280bf122212b42578105014602842f485a10c0a181c07980ab034e06b4092825f06ea19ba12fc4bb0c42228c04b885b0e2219ac2b088ed105620b442788510ef21e843cb87af0012020403180d1043a07bc186825f03bd2d9e48485cb120a17144868bab0b6224042be80a3014224942f485a101e6163c05f8b66975b0c2c1944bab920224942be85e90b1a11ac5c2859e97531a743a64ba78436197a5d2c2e50e452e1605380a1093e12a45c24b838c422e0a5d1c1590c0d2e861b8844e973f11ec2c94b9d86fa11125cdc6e312292e660d7860c972f029c05088a7010e1384271848709712e56375865a97271b843b04b91895215742624b8f88021d825c6c4a915812e2e34a8b4a8f4b1e940404b898952168a5c3c66711d92d2600c814916912e1626d88fc97071a9c31e4b8181e616925bfc3b50ea12df633286211221183e2e089088bff183c04380830bfa) (ReplayFast.packedGroup 6 0x4d20a9c763080e10243af891f11be054c0ab86f5072218241338ab30fbe287a44dc763080e10241d383b319991a46370892111361bd450388c10d221a2c27986c70b9a01d2666c76307f61d7c56989a51132247c46f8a1f0f4228f43e286f5140e332432986930d76181c506819f0ab6112c16b8722999333244e54ccb8d8e194a664c46b0926181c4dc81b10aae327e02184ca98ef28441ae875f195e226448f88df197a31dc1d98c9e82a30d7448f88df08021d843b185370bde054265accb5198f172c4e64cb58b9632d2662c6a90ab61c6a661c6230d3e19fa650c1f50c422dc43808ca0996b253465a8cc18bd226f20a8c30b08020ea40a84cbf922a2d4c48c4cbd83ea2eb2322c1f50c8932ee3758a0c997302b40a987a3856e1e8a0a8c32b071a10ac612842d015a054416c80d30f621e9265ac87b120232d44e18afb196f32944ca4cb590f62404466899515ee271c5a989c518db173c2e88c6c99671bac4f84cb188d61642657c35d191b0c2c6464cad865a32ae3a1858b0c8132a60f581f11659329e2bf85810ef532962008762994707d43108b7115a632863208a1f0a1a28f264fc1f50c422dc437586410a1a177c64ec6b700c6211a63bc1f50c460d7431f8c771759326e1758242993306c43064c97843e08745104c958aae1812649c46b0ca21934152821299231b3439b4c8f85ca10aa646c3b1191707c41944c8985ca1c82643ca030aba26ca63dcc7b13d6273c62b896b061626fc642c57d0e92167c32b875e99071e143dd4c81895226b263fc6290e9131ee4f48c7b13d531f64dd82e5168131ee62b888312121d8c3af84011332177437a89e298f30b6c3904c778ec61d7c37d869f0d4231d61d98c738812101c51f4c7181a61e143d94c6f8f621e622efc09f0136182a2eec5df0bba31b65158a7f0eb52d9e4848b6698d71204004881698d30c2c3a44c67880e1de2632c78b0f91318e1858749065a2eb43128627019e031c1d8877b0f2a318623e858c98bf18843a44c5d8f8a06c262dc6271441316662c836306b2251262cc94906ba258a466c3a91199315e4f589df0bd2273a62ac26d0d19314e29e854709c1314613c8162989f22544f988db1236282c49f86070c0a06ac0d28c4d8ab6155451f4c4b81d20f8c19c4c4986ce010c1214c4795aa01d424a8652988b09e4602868a9887301434445438126150c34888c904f531062a3854308d12cee3148b3a987730ec61fca090d3a280261dca091876280261ec6210d3a18f261dc6230c7930ae6158a030d3a27ea61cc54b0e1a30de04785fc986b00b4015833a9867023404485fc98631c943948688985f06640814c2d8dc627ba028c0a100a130ae34b86a713f12f860b7859891b317fc2e488d896030a5434548d5802e2352547cb7f0e9a1a9c4b74a63807a00fc1a848e58d16238632988c183c6230246ec1f514c523662db85cd119201d246ac0e111a30cec19c82a304292336185835503ea0ca2464c68905361a42462c1af06c210c2460c297042522f60f98a5c91731db4580401d9126007245ac87f116922c643d88b0915b21cc45648a9913622a2453c887114d229644b88a490ab227c42a4851911e2142427c877109d2136435884c9093218c42448419116210241dc867107520ce4378832904f220c413485f881e2a3a411c85f1045203e42e880e807700a401d403190ae00c2402c01f100902560168be080a300a4028404d80520132027c029009d011e04c8046808b0264022404981320122023c033008d01160198044809300cc0244015802a0252009c013012900460088094803b236400e48b5918a0072458c8c1003922b645c801c9153238400e48a7919a0072452c8dd00392156472801c90a3235400e484f917a0072426c8b100392126454801c9083234400e483b915a0072419c8b50039209e464801c9047229c00e480f914a0072045c08b00390226044801c8083010400e403f807e007201dc03b003900c6018801c900b215400e408d811a007201ec03d0039018e40780628013203c0044081907602023c4c83b0f111fd641d88268f9720ec3e5479b90921e6a3c5c8490f151e1642487848f4f21343d34781909a1e023e8c84d0fa11ee642687b88f6321343d84793909a1e4a3f6c8510fd91fce42888408fe3214441147df90a21f7a3e7c8510f9d1ebe42887ae8f53213c3d447ef909e20123eec84f0fb91f5642787d48f6b213c3da45879066161a18ac7f306291fb63f783148f531fb418a47a78fe20c523cfc7f5062902063d480808f371e9c04040638f3e018a3ccc79900c51e2e3cd806280131e2c00447898f1200223c2c78500111e063c080089853148c03a4af78ed62bda613c6e315d52ab63148aac85d7027417542e9813a0ba2176c09d05d906c604d81b0836b026c0da41b3813606ca069c02301a5035601180d485cf027417341fd804a07f20fcc02503f107ee01281fa81f700d407d40f9806a03e2111c037044512c601c84b08903009c2404a59804e296223fc02708fd120e01384828abf027c2af40478042011a022c0210089158e04f85628ac3027c2b0404980420122068c02301a12f8614b8be094f30ddc53c4aff805e2bfa57ec02f15f912e602084b8896b010425a44b7808212da028c03b00a115ee053857a8aef029c2bb4579814e))) (q (ReplayFast.packedGroup 6 0x230c1ae8d149933100420385e90bda17bc4ed887d1186265c3b587a113ae31343e28c9898f31bcc63c4d478812101c50f4d118d6622f20a8cd1102a235164bc88ef115e21a44b68d3f1a872e8c6a0c763080e10243a8874d0c0a2bd41db850b147d34fe2f489689a7b14442bb4d3b835e10b269cc8f100220054009884c98bb177c57a86070f42055c62e4d3782d604ba69ac6eb138d05ee0bd80b1026934ce15782409a63154425284c89a5f06040bb81169a5b06142f38a1e9a57004c41d4d29815a034a693c013114931be63780d29a4b14d405ac5a50b3e02d407c4d23815616142d04d21947a2bd450f467b8cf6099a010c0230042016408a4d1f8926195268ec4cb11f5345620084070812345268dc1eb146134566468a3d143e17b468a4d198f8604d268bc003000e161a68ac7c7143e2acc0d8860a9a2705dc3034d1196fe0542551c5f11545339e29a859e98f717c45694af58bda339a0a8cc7b02a225e44bb8af50b96259a685cca512c53406626860499ff11f451f4cef8dd625ca57ccaf90eb52bd64b68af5154e25a264dc7a1143e33542c7858d08fa11d43ca80c50ef92bd64bb8409080e100457a896298c71e8450f8c6319aa163a631c0cb01861e54238877c95eb23c44358afb12de23bc4578af515ee31b4349897312e2188c3728b25165619f45a984750a5e13943f88a1e977f189c312877c847717a45ad415198f605444fa823b0b96270222fc6f513dd08ee4a989f70476266c2008355075232f44f6890b11960e043b0876308be1b345df445f8a6e0ea46778179085908ee486888715f627b40fa830b13e60d7465e83a7065a031c06689370476117c3b04c5b8a6e15f42f987490c4e1894631445f921a221c57b8c6d071327c437289ee8477242c44288cb07f610242038373088e0b5c11e821b06a203cc4e8857d0b42168c3a485f108be316a0a8c1510712257450a823b19362502672cb0d19ab15fc2c0877c99a31e843d2878108e21e5264dc0cd06b6226448f88df06163334646832d03d633fa0f2c1e504f508ee4ae823b06ba2842633c40918cd08ee4ae8a11123e237c11d89a5080233e458c423b820a226448f88df083e320c5d68899123e323420f88df020a320c68784070812333467485ed0f421e543c78cdd06e60fec18583a70f821d2422381db05ae08ec2c68477008d320e6468ccd03d633e46728409080e1d7467447c18afa276a1c4c151071231ea255c0cf018e1e543cc877b0f260874023823e87130e244af84ab1425190e2be89dc8957249449188e3113a227c185835d19e233346468a0115f6269c1d48b19065607ac06386430956335409a838c89570d741858925113e248c471889d19e2280457d89a707520cac06680c7163207ac6468ccd07fa0ffc66e89dd0bce15f42d0859f01f212ac64146438f821f0c3c084710f150e263218c9b12b631641c48763199f17a44a74389880e1024476886715f62554455886511d60c2c2e88ccf15ee2bd44ac86931456255c3118749164a18fc529871b0ebe162c1918cd10712180c0ae8c4c9937190c1ae83551346341c3af891d112e174457b8af5141628ac3728a048fc711ec2c8464386161f8c20f86431a0229b46668c8d065a03346858cfb19fa343c204840719d217b43d0878f0f8a1f9c3ca81b10c1a155c2ad8047193533a667481b10c0d343e185832d019a031c6468ccd14da1d843b185ef0bda340c66e87a1143e1e3c3e287e70f2a1efc0d881350c1a0e4c2ab855b03ae011c175823a9a1b1e4c0234d0b861629b46848cf1006600dc11f4d09813202741214d078bd22762682c47b0b1a1d0c52f4d0385620aec11e4d01804a07d40f581f1199a33ec67e8cff99ca33e43ae8409080e2b4c66e4cfd90ae228c57d88ce99f31d8c2f685ef0ec233340f58025061633e267dc85d012e2bec4874cf999da318c2bf858d19ef11643a44c638f0a1e043e187a5026a33da321c30b11d623b4432886711562bec4aa8cf9065a318c3a1858b0c861a4c57a4cf991da219c57d8955115621944758cd103de333c6724cf7856e0e4a67ac58f0b26329c23e879499e71e843ca847d0b253396666875f0ec217bc2f6840719bb1e843d2879508e233b43c047e399ca33742f487e3132d33c618581f5195a318a677cccd06161d6c1d3838d07161e8c676c581018e163a238c57f08e216323f1c3a9175a339466e85ef08021d840f881eb075210041858ccd0656031c1c6838b026a0adc3e187e30dea099a675c58d19c711ac3294cdd86161d8c2048407080223e447b88b7199a181c67481b119ba338a674c7c50f42339e559860499cb0c2c47588ab129210041d487610ec617bc2f68ccd06560e341c580c70f45338e3ad83a7161133864cf86e51341337e31189d499bb1a4c2e88873148228ac36c899f133a336e3118cd983ea18fa66bc2710d15333e43388ed15ee25643728cce99ab0ea4669c1a7085933461d8886711da0c2c0fb828512aa0e2c57d84011291333e6368956999b0c2c1d98cb5819e0caa0a8cc7b196a054450a4153802a004401f415182a6054263bc0430481226e33f85070d09054e2f489da82a325745088c7713fe272c4ae835d0ec6101c204875f195e054448f88df06161a4444d8329065607ac0a986f5199a2b4c50f4ccd8f7e1f7c1338391015a) (q (ReplayFast.packedGroup 6 0x12ec3008d9d0afa1d2467e81f50c8a18943138d091472368601c80350b4533f658a8cfb00fa33f4463407d86ba32bc1858a6d193201f46cfc6e50ec133ee67d890680fb17c42f9835d195e0c2c5368c990ec21bcc03e4d9d8baa17144df4d9b8a1231ca6cbcd9714193666121823f055a0baa6cbc5c513c936565ba8d94991b018c4184a3986163234666832d14721e52322c47d0d5219121f4ca6b07d222e26c2c35b163a0c2c5368c8d03ea342419680cd117e351c6c28c729b2b28344eb830b0ebe36542cf86570e9136562be8d93938e32e62e589e48cf734346c78cb9191a19ec6a985c5133119ee200867a9973343418588d7122e268420083a906560e341c58aab0ec205fc65c4d8f96ea363a6c8c4011aa5363e65289a083b728440ed8d869b1b143464f4d8796ea283215bc1511b0e363415b87729a1b0d741aa89a2856f0adc6c78a7a80fb1e94686807c9b1f10044d1835d195e19ee4cb8401116e23dc4388601193219ec4cc4d538752323a33dc5cb13290ade18586011416235c48b89a106ba10041d48d5306560e341c58aab0ec210b40ab817f056e19ea6a9c9a107520c2c6a985d5138d36363b68a1103b7283409acd8d14f501f650f87df0f7e32bc1ae830b0afa33343d1874916a20c2c19380c7047e04d40ed807c9b1b276c657835d1132247c46f860113d2362c64cc5f1061633346768c989b1717044e54d878ec610043af8d871b131bac4d04d878ebe1db465d4d8583ea1aa4196863f01822efa6c1c4a91b03196c3a1859e9aff1bcc3b04d7d9ae235ee6bb87951af31ab43a64d7787721d426bac8150f3135ce5d18c950f2935c61db8d458d5e1d3a0a8c15119d635126b7c2b1057609026b6c2910e9d35ae3328ac89ad31a943a7415199d605444bb4d678d561c726b2c62d043a197262ecc5d0d1534fe232851309310546675896d12f234fc67581511aca1dac4b98b7512f13596675897912da258c69f8ca49abf25b46aacd3f12f133ae5bf8cea99e312a42624ceb8066257c49188e3113a284c1ae8d55139a33ac6788a009ab718140bc860c99d700cc50a8a131aaa05446af876b134e33ac58c46438c8627325fecbfd1ab533ae4e681e90d9a190c6754d5f806628546aa89f712be284c4e68d15195e0c2c0a887571abd358e2f589dc9abf283c6af86331246227450486430e92163422c846b0ca6230434586e11ac21e643ce8815108a120435c8b429ac3156c286871a99c707a46714d5f8c8631fa6aec6310e91356e329864f0e4a199450e84968c5f18bc3c04d598942353a6abc1ad0c0d31c66918c709aab00cc50a8d498b9627aa33dcd49036507760ee867a9aa70d6c5844d51892616626a7c5830b3d3536356871a9a4b02743904c4d813e3132683c12b025a059c0e54ce98afa167a667c55d0e4133263328c838d761932632c77d1a8d00ce5bf803298bb23043274c25819e2d423dac6070c0a05d40d8855b18c91a4620083a9184900ce019869113ea1ed462b85cb13e91a662ac86990e351ed666781508d23054464187630ebe10046748c831a0e257434889db06ba247c46f87630802101c204875f18ba181c0d887c50f6a34943d046919a0e1a444f44ca38086131a348cd0712ba0d7458e8caf190605443b88899123e237c3b18401080e10243af80330b122b4c37a8ca31a8e1e6c50389ff147a1f2435d8cc90d22194a683c1510066320c6834d4b836235263cd87c89a0f1d8c2008b750b9626643b589e481d7058405c80ea98bb1d8c200840708120c2c62e4d018aba33e638d8721051a0b9a641c03318ae17a42e589da8067054401989f513e6320c667c7630ebe10044cd876b1965320e64181508f470c2c195838d0716031c0bf87a29907254c4e0890b110a232c1858d15195e33b4641899b0ed627c453d890b110a232c64c85f113a13266203840919a21e6c41c85f50afa18b43a44c8399da32bc68a830b08020ea458c876115560e2c1c681eb056e05fc6684c5d98ba0ecc1954c4f96ea256203ec267072500ce1858151190601f43b18409080e1004019895d11d62194455895b129a25241af80cd0ed62564666832b0c0a0ec462640338ec61004203840906b600cc4e5887911fe22fc4e48995195e1dac4e38b1d1a0100ce1ad87630802101c20480331422268c3b58c8d020a313a38fc1eb065900ce6878af5006501f6185807d12ba23ac43288ab12b625341af80cd0b26333419583a9076225243b589590e3e29ea631c6c30ca51c7e2f685ef080e1d746a387a1189a28f43f3850d05ce1c7a03ec5e900fa26f258ec30b07662c7203ecd0f18c6343c68380cd06b617b42f7830b006601f467c832c98c717bc2f684071a0e00ce066835b061632bc537832d03d6318c01a80330229320e0a88c8312ba333c3b1875f080225243b586eb12b1320e0a88c830ec61d7c2008c99139626543b58d349933177c3af876308023264674ca1113461dac3758a0a99331d8c200840708120d746578d1514de33a4303860511be22dc0d8876b0f8e235c2ad8a3c990717a44de81511932343c6414c999932343e04f809b0c19320e2f48d490bd217b42f7830b19060ea41aa842b071a0b6467681350f86230c3cd4c838bd2276443e88c306ba320c6874c99993217a46a4c9d91a2b0d746664c998bd2326402d806113b2) (ReplayFast.packedGroup 6 0x2acc2af4e2b90221e3c02380cd08fd38a6358874c9c4f0f146a2461786fa185a712c02f005a199c32a4e23801e003400585cb104d38861e58e1f8f16200270ec76b150d185e01580290c2d10ce19d84330679386e22a84e49a2717ac68943c98f1620041e44e1987aa0e7270bc02b005a0f9419e4e15879e0e72709c2c7060938462048bf696130d7c5844e0f885e05642154e0d8a122d5a705ce09085a055c5a84e0982b62d42703c721084e1832702c6f10bda1d7a701c1ef19a92a862f88aa09c030ed43a74dff8aba18326fec229082a0d426fdc1f71bf30eec1944def95ea1d7c3b1885d10ae007c3ae82bd174637bc3034df784ee1a2a6facaab0f0d37ce6f9874c8c7318e42c84df38e9218d42c64df1865a18ec2c94def82ee28fa6f6c5c1104d3796014802d1bc937ae0cd8195074137a63b18aab0f45379e079819f02493796180825a9bc7329c3e681f89bc301ac014802d04ae096c16183069bbf1bac38e47198e32090a6eec12f0256062c0e54ddb8d7a1a226ecc65f01ee325a6ebcced03ee07bc6eac0cf1ba711f423a8a3098530ce419b875b01c60a946144dd18d66373e1e08754969707dc5a54dcd8d8e1b1403a4dcb81ce0ce26e4c4ad095e28826e3c3eb07da01d2530c75b07d60fb453046638eb6193c0b886629b8b0fec1cf4dc38aea13826e0c463097136fe2e089ea9b7b0e7c14c83a49b770acc0eb82649b73083c3274db7878606a42184db58c7e36ce3a283289b63083c36386c5066e0cec0b680749b5f24340098011114d28be0f78a2e9b570f146d3c6b30e9d368e313830d0e9112f631086eb097a196a6cdc0391b4512f6375875f0a6612f401c87611b36061431086a718da1c6c3d0878d1056207c31e853308a6142425885e90abd368e51e8d84897b1bac31086a70e3612f431e4d9b85722aea6cbc3790f5536162998d15830a287a54ac59902e22a5252dcc4b14b53196334804b09bd28ee3148a3a94fb004c00a803c8c2f071409740fb96fe100403e830b02a229f407d83a70c2e237c48f8899134a28441ae8329065607ac05f8d1513962c2406389410b5a07141b980511372276c092857d01e62d6c2d185f10942319268accaf06ba16a44a08b1d1a29185e20086171b09319e2be89d88c2f0d7418583a70656185c06380cd0802349447b88b7125a16b44c989970afa12a463d8c670b4534961f388838b8a24244414d1d813e026468e4617880217542ec85c5121221ec53f899481f7100420483fb0616180430b88df11322844692835d195e2c7468a80fb1395345644c891f11be169c4dc89db008612a426484c71566366a30bc40107f6185c2e289990b8a24243b4844b05fe220e4418bb894fb100403e81511a2a29f45088d859346247444b8af713cd29f620083fb06160e041ae8a7d074e2c246c289a512821dbc0e28373089a0a7c0b883f69b0b1da42ff830b06ba0e9c58484010bb217144cc8a7f005200ac43181c506e604ba53ec35d08020fec1858a7d161234943b485ff06160d74584840107f6361253ec35d080210241fd830b0c020ecc53e88df1132349407dc0cd065a07ac0668ced162a163c66a80fa94fb29f41ae830b1b2307d41968cab18bd29f63b485ff080229f44ce888b15ee27826c2c5c50ed2266444189351772071417f844a9a2b01f468a81509a4b26944a0876f1b211ede17f873c836b0bac11e40fb8f6e1f1c07d81b5022534562008cfd1396240443d899515ee26fa67ec5d50b8227a2133c38b03a20a141334cfb8dd631b265ec6a70e3501f65bf807c993319cc3274c758afa25325dfc4cf08c6126215bc1f5171501f603e8959056e2524579c40114f50ade03e895912ba05443b68c4f056e253a33dc82b0abd0ade455886710ca23b4475895d061617cc2f8895115f6172c4aa894d0afa1d2462d8a1f19da2efa0edc5db1b4d04d623580bf0b2101f60a8867b026a0adc0a88d9703b605445ba807d19f9191634a871a80fb01f41ae8da31b5a175432285d5137a17146d289e0947303345794645861629b445d89b1135207d4322832d195628e43a44c6d813e349262dc4071afd2a3636b8a8c80fb0d74657830b14da18042f88cfb1b5a316c03e8c6d0dca1d8434c8c750b9636146d5847b164931d61ae89e1118e31d465e4c5b86ba36b4657830b14da215c445888303ea32f42e5832d076621ec64c80c718b61d82636ccfb1636180403e8d1518da17144f14dad9a1207d44874c6d963631b26d5c30b14da233c64c4d8586ba1d841fd89c3197a36141d389311b2307141b9844898db36446368da583ea3412636cc6d13c1364663689be9a2b172c6c8407d86ba0c2c45d88fb135a26c42e581f513520cb4066807c99f717141ae8b1b1b4a1b943b0863319f617c4657830b14da26b4463869918e634546d4c5d5137d36961f489e3111e2bea6cec47709890fa61f48d958d8600b401786529b2317744f145ff8bfe369251cc6250c4e28e209ac151026a19ee686867b141a36444d24135856e05446ca8d97026a284467ec5c513cd04d60a8813506ba32bc1858a6d0976054467e8d9d199a368c6d481f50c8a34241968a3d019a32ac3c88749008e1894313823f006e28e26d4c5c513c1369e60183e71771369605180a70c3d368e43f890515f6273a6cec5d5137933f61ae830b14da)))) (q (q (ReplayFast.packedGroup 6 0x2dc446e869301e6223c1a8406d8a06222c014802d1bca0c0443b8253095201b246ec89f10fe003c005800d18f630d44268069083e185c46e8503111612f46f348dd801a002c0078c35109a140c445861711ba227c034841f10ba215c10f8e550cb2394c3b04e5590fe227c42e8857003e168c2d285830be6161464b4e358b961db443d823b110d223e006821b1b4a2cec4474de58cd6379270bc4bd003936966d2822a9bcf140c445885d003e07d47148dab17f208f43ce87eb05d60ac415787609bc3172c4584da585a238d2678c449088a1cc43b84863801e003400588270b962dfc45447358dea1d82238c2d70e750cd623786250c8101ae42b801f061e0c343bd4069801e0034005887308e201a400e8de100d620ea036c21b157901ae281888b005e00a4007800d0016227c43f86eb158612a4644849f109e153c26e406980d601a40368c3507de0cd2036c06d066b0034005800f005a00ac19a884d08e2385c43d802f005221fc39a888710c633c442784e30b5a2c544244cf18a06222c70b887b10fe11c4014802d1b4a12a44338abd0436095a431c5031116153c2ba887708f633c239ace1710f6003c006800b10fe227c016802b066a218c426406d88e2003c006800b1c2e21ec0358069005e00a40168c35113e21fc1fc857d1bce1b8437a88510d7a1a2c344839504ee01b43b488870bd208ec2cf8b0f01e6127c427835109ba08ac39a825a80db0034005800f186a21342388e1710f601b439b853910c613f4715c5c5110d379e281888b001e0034005862108e200bc014865b093e12a442784dd0aea2d14443486b9566158a238c02b005a21ac30b85031116385c43d887310ae007c6f388931c56219c335887708f6188431e8a5f052207bc2c980c7019a033c72a850b08e2132c3bd8e5d8f1e011272ac85d10ae007c51e87950f221dec02284a3098d38ae281888b10ba215c00f81f51b4a2dc4539847d08ea388c187830d0ef61e04255832f07760ef43cc44ab8a06222c23a847d03ea217442b801f019a38ac255828d0485388e281888b03ea217442b801f065a322c06684aa9b4b140c6d2888a9bcf140c388866f0e22003c0058e1710f6140c035802f005200b43368de71cca03cc1a7825305ae0c1c44f887f0126023c375823b0972040c39088870a9e16b426d4de78e22140c445806b005200b46ca8e6304a5218e01580290bd22c5411d86071bce218a70bc00f001600344398e2311520034005800f186a2c2c4264897880a28fa30bc00f001a002c1a988a5186a213430b835910e5185e007800d0016225c45888a506a630d4426835f10c60d744338503111600a401686210c2e16ac70b887710fe0c045d3c4a9174e094a30bc00b001e003444b88b1114a0d4c61a884d06ba219c1af88630c2e221c0158029025e067c43f8e670c0d385e281888b0c4200a401685ab10ee19b443f84a9174e095a30bc5a90c2d225e44b8353005600b472a8e171cb9399e2f4889e9ccb140c44583511cc7086c55d889e9cbb0d4c006800b001e00b40158335109a3974730c74706370c6c2c74e5f954e22d270bc00f001a002c70b884d16c222a41ea886f06163976281888b0c422d3443f4e17874e003c006800b1c2e1d444544e5590e60d64435c33b10d539362a586889c4b05dc0bc87629b2b0b1418345038a06225a5f8c373038a1112281c02f005a2fc4007800d0016140c41d8e5510e6397400e82e51c4a1c7437188511b2a3932712ce5510e6003c006800b0a0620ec72e801d05ca00ac01683a7067a21341df88a91b2a389272ece5510e6003c006800b005e00ac01686530d261b34454874f144a0e9c19e886a9cb70c3c3a44e55801e00340058e55112600bc01686530d261b343a688a8975b0e9c1ea8bad10dd3956388800d0016003c72d884d083e140c41d802f005a194c44f86930dd61c6c03e8e549cb700ac0168e5986d60cea72ac6eb1caa0b6c38e4e5590ba215c3b08ab31ca71d7c0c28ad68a0700bc007800d001600b428188ad1caa0074729866910ee21fc61388511b2a194c4548e578d261d3272ac3710cce3792729c02f005a1942712c88f0dc61c72281c00d0016003c712884d06b2140a712c02b005a14b61b6833a8a07003c005800d005600b428183a7067a21341df83bb077a0ea44548d95111e18a4712801d0dc614b432e4e258d9a3892296c88f0c52217400f865b1caa394c00381d711361a143ca852d181d394e1168e530fae088a72ac2b90ec2227a729c85d003e1f7c51e8dbb1135140e017802d17e2140a3f0c2b90fc139466dd84e50d09393e0ec81cf06511f86156842a8a07003c005800d045a2174014801f005a393c00e874f1152365444786e30c521c6c38e867d0cfe197416b82dd05c6075c10d822304a629c4281837506da1f843cc8849109a2c746dd4e4f801e00340058e250d9a39363a788a89c97183429485609c9312a42b04e4787b60cf2722c85d10ae007c32f865d0a6a287c51e847d14e607b4721ccd50b1939061728cce99170eec6454e3f87760ca471ec289085537fe02e83bd086237fc1744e3b877a06b42164e3984ee0e9271bc5330cb538d6164868a9c6709f41d14d1b83e2346a65ac3bd196912962f884a50b3d37d66fa87629c631df46c247558d4e1d52717ccd5143d1bee37d87a09c5b) (q (ReplayFast.packedGroup 6 0x156c42b4c338dc625c2614c4d515fd30161718a3e94c3114c6a7400b8016298252dc00b14b5300e0058dc694fb002c53e4a8d80162a325ffc00b1b992eee0058c028bbb002c2ee4bb9801636c2331c00b0cc52a560058a9495f3002c57c41538016054a5d9c00b188d2eb60058c449607002c628408b8016022a57dc00b18652bde0058c4291b3002c46c40898016022201ec00b0079298e0058a62811b002c046403f801600fa020c00b00812b560058bba9597002c56a4aaf80162ee20b1c00b02c529fe0058c0494af002c5d946df80161b7a526c00b155d29060058b02946f002c57d48b9801622e2517c00b14fd28ae0058af6913f002c52048938016295a03ac00b00e9145e0058516911f002c5154049819a06bc014811919ca1e44024488b82e205941d048879bae2d4243fc5ab024d21ee28984fc90ef0d9469d486f84fe0aa236dc00b007e00f436d876d10aa21bc4534867852e09ea36dc00b10ee0f94045887b0db60ddc18282a10eb51b6e005887b10ee0f9404588230eb6219c1508523060a01d436d816f041e0cfa43dc00b10f60f94044882306d6113c19c8c2903921754076487b8ba2209a43bc00b10462bdc41348738a523452433c6bd003a2154375885510e6219c456487390aa002c4118069114e00fc01e886f86d60d441fd8e5e80d3002c03448678016208c5c7883307b6219c3658a41104d219e005808b17fe28dc3b0485d8be610143b348578bd218123cfc47d08ea28ba33bc745015e1d7c3b0865b0cba114c0ec82b91c61185e3a687510ebe1d840ad82930b1a14343ce88450d6a37cc18f81850e8a02bc1c1865b0cba14cc0ec82b901021e7a281ca69095712b416cc4e708c1076e310802f005601b40ed42338b4614cc2d0402b94ba22f401541db992e287c11e828d147901b610f8d030cb901ae07b85a102f2044a034c76d03b500be0f9802b83da28c2014c1ef061a0cb200fc37106a1003e16f88c4801b0644081400b80d2185c281888b001e0034005806d10e600a4116837506da2124426802b10f60334016802f065a002c007800d00d200a41b6884d00da21cc1ba8849005621ec281888b0c2e08b4066802d005e32d442e8857003e07bc67a402f819a140c445885d003e1d1c2c8847d08f611d4035878f0f2a01240d48118805b0eec0fb832e8057003c006800b104e003c006800b00d200a41b6884d00da21cc2e58b0b115100a643f800f001a002c41d806d10e6140c445802f005208cc443802b0b1215f425588490b6206bc43b884f005a167c526860a805b21fc1198e67110d00ae005800f001a22c4119888710fe20ec036887300d2185c281888b10ba007c41385cb115200ac082836f109a07d45b883bf0d621acc197832917f20c3c637402b801e0034005883b10e601a430b885d10ae00ac016884906fe06bc306833d16be2a4429483a70bd217ac462842d05b22b2c2064233801e00340058233104d12ae281888b001e0034005883b00da21cc31080690c2e12aa119c5031116003c006800b107601b4439862100d2185c2e0887b046612ae1b7884d19b207d44378a7314be12aa119c87f0a06222c007800d001620ec3108617109219dc119865d111e227c43381ed047e04245a8488f8a06222c30b806d10e6003c006800b1076212411988dd10fe188432e86770afa29a45ad888f112606a4722889f8e02227a46ec2df03e608f2449c87f0a06222c007800d001620ec03688730c2e217442b801f0226032c0618893085e08f415e81ed1b91224e281888b10ba215c00f82df05b233fc5ab488f8be6227a119c67710fe003c006800b107601b44398617043e08744338b5b111e068c0c28117046610ba447c21f043a217442b801f1b92030c5a8486790ba215c00f88668cef21fc2be85031116003c006800b10761884534885d10ae007c2d18abd0cb603dc07a821f192e287c23a84610fe218f4283867709cd21de254847b194512ae2868475095601ac711486f8a06222c0fa8b7114e60cbc1968293077a140c445885d003e143423a806b0f2901b6007800d001622d444f800f001a002c036882690cf03dc07a8dc880db140c445800f001a002c034841f06d621341b9884906e220ec0fa86210c2e336463d886714e6143442e801f00da21bc07b8e25178616945ad8113095a11fc0648d7490cf003c006800b00d20dac30b837106e6212420f85f10be6209c036c5031116003c006800b0c42213441d8cd903ea217442b806d10de219c32e8761043e2b5a433c6eb10cd21be281888b001e003400582931b560cbc45480cd1bc1219e42e88570e02287c3f986f50a06222c0fa8a730a1a007c65086b710c70f1c064832e80db003c006800b114a140c445883b109a217442b801f01f62c746578ca10ec101a6281888b001e00340058069186a21fc426862100da103c437830b0e9215f443188b080db003c005800d0a06222c61a884d10fe227c034806d10ce224c3b5876f1152221c2f48dab1c5237ba433c06d001e002c0068503111621fc44f8069097a1bac73288a901e61db471a8c570ebd01b6007800b001a30d4426887f113e01a430b88771152223c433806d003a1bac3af88270bd238aa447c503111607d45b88693175a1d6a43bc00f00160034281888b186a213443f889f00d212f4449806d1076) (ReplayFast.packedGroup 6 0x228c42d877b0efa1e3c0228d3118e2248455388a3014a028c04b83fb1a8e2cf42224c71810e02140418e491a72042c486809710b636ac6b94b798216243404380850106392469c8e6d120a17a42d588fd1ab231c42c481051d2a2de2638c10b121a17a4451809710b61d1c187830d154e1d7c55185a10f020af472f4b79821624342f48087010a020c7248d390e7e23e431980a5014631c472288ed19d607d447a8329081e2de2638c087010a020c69c88a300ce216c0f4821906520cb40e6815b18e1391605280a104b6094c10d8e449d2b1cfc1b988f89b4f0edc6d34e498e7e23e472a89210ea20e9c1b5873f11f202940518445021624341fd8aa712092fce310863c91bb2fcc2c6473f8216243448e841f1d161b8437a89150dd6246439f87010dfe228c04b89050bd2119c74a88dd0c16392408285b5097615844158e970f413926085890d120a17a448e8e8b0dfe1c043758919083e1b8437a89150e7e119c74a88dd0c16392474bc405154d392645180970f4a1e343dc88311c9202d246ec10b121a228c04b885b035a06bc0d387a50f421ee43ca80b50cb212a447e866b11da0d8c46e4e958216243445180970c0e06bc0d388e90f4a1ee405a84a911fa16ac4808e938afa3182748c50b0c193a3e14582e89d1b0dbc19b4e8b82162434744cb4512093a1e310865c9d0b17a44824e838d3a188c593863f074e07a419b4e818d561e5239fc10b014e029439f873b0d7a1dd273fc5a916ed39f657882e896fb228c04b8ad68c1f1a4c5ee410b8216183c480410b821615f44824b1b8ec62c460c085a0821724944828b7d11f22c6c4908b110be217cc08589190ede029c05280a30e9a1d4434983a70e7a112c3708bf187f61d82085c9250216241473e8b7d11f22c6c49088a3014a025c42d874d0ea20a4c1d38e090f2a1e8462d88f5081e2fc2588cb1b124224144928e7d1146025c42d8b1112322a843a687510ebe1d8c2d082931c121bcc0c08a3e962324945be88f9163624843b780a501461d4458887629cfb2c6c490874d0a1a2e165ab890496fb2c6c490810b170a16b448288fd0afa39ec6028b7c9cf70f0c3a84b7d920a15f44928b7d1cf6228c04b8aa308b21e8273dc10b170a16b447e8905124a24745be8b1b12420414300809710b61e3c3e2882b0f2a06cc1e08d2306c60114254874f09921abc4354d2387821d3c1468430980b11dc2c64b859cda24925bec925080a2df43b1406581460284032812f025a02dc0774b7d924a17cc482471985ba301233bc6af05c61c722ffc0d1036605e469145b3814602845c28b510b4602fc0798126821724942c4810b0bfe24142d98719123215f458d89211146029c052809710b6163c2c6874d0d261d0439e8b7d0dc219dc3a4471991d224142be8b1b12422e545518589021617fc2d984bb0c021d343a886ad0526382437587189c5b31bc2164d458f1a20f42fb4ce7878235125cac0f70be61682478c6af0e9e0a2c38e47199146025c42d8063147a20c450f8e2d1aea1c820c3c53719cd04de104833c821724142be88e91636248404b885b021624643b788f9124a163c06180cb0b1a1d443a68a910a1a0a4c3c58a3d0f8604dc0c388a3012e31ec50f845988061c043b0418781ee17cc7128405030d042e482857d11d22c6c490809710b6163c2c68b150ea21d34065846b0a1a23c414986930d4e018c48888170ca607a410788ed124a116425480430b461324085871888b3120422c8453172939e62358a809cef0ebc3a74e75878210aa739c5290a6e1c6a738c6e5171d39be12e86290cfd39b623389049cd70a342154e6982920e8a733c69d0c7d39963d880d08fbb216c04b879911461f7410e87808fbb228c04b885b0f321e543c087dd061a09a40ef4c8d82ae2e5e64685608f0b20b42b0471f861a1c7a18ac78506292e1e235864c88cf029c0508e6508ce242447e8b97120215f42cf849f09c219945ba89189213228c05380a5012e216c2548b0f0b4a36043a185850b061b8437586f50dfe1d8c32f8919122a060435d8c97170e1cea233c91108ce097c486890912412e5e5cb8665092624645c286eb1b0139962f4890d010602140438b670b8224042be85c5124217c42f988a3012e216c2c6846b170a163c3a6875102b614341498a3d143e398e380866105721d8272fc1810f4937062b0860a921317a4451809710b62e8c3a68b4518f62a9c35986b10e02344c51f46178bd22d7a233ce55124212f445180a70142025c42d808712121d342e086930d3a240448a857d0b1e163430b846b08f61b8447e846709b512e62708dc109c5119e25c84670d113956319825e9ca71f6c1114e45957a12a447e8abb0cd6246271ac6c509161a242a484689c57103c71181611451388e1b583389bdf0c0439c4de787b60e726f2c6950cf9378600c80ec9bb309e43474db186760cdc0b68db09baf0cdc6e6c3d707b201d26e3c33b066e193c328816d0a4236c615380749aeb0abc6bf4d4f873e0e940b8829900e934ee6c0859f0b4a1bfc3a185830b0a376268ac52302e201d267fc5db155e293467ac3dd0eb52cde3588b3699cb0ed41e2840b0fde1e522a8cc950c0a181c2a88159147d31be3b08aab1c4a0ac450f4c5190c2239c3ce4c4780c6211c35a4c458c6e36ca621c8e9002600540088848986b))) (q (ReplayFast.packedGroup 6 0x151e2a3808692330a8c1ce4915930e07d44a3491180de178a486c0bb02952426032801114f924166198972920315fc0f78a3291fb14e4288857891f30fcc2df81650a3e178a47ac0650026005400888a891db012c12d48e980960962439c2d1010b0194042485b877e216a07dc31701f500ce18b803290cf1a845a5470b80ca058403a47098e12024c38547b58bbe1ed242dc3c719c903ee11680fa805f0094017479f804a1e7a411c0391b9101f618b807c8fdf009465447658d762ff22a1c037192d13ae2758e348a77026c6a544678c4637921aac355191507962a5854283bb18a45a34153813e21ca09ac0391b09042e1b88dfc814f0a1c0ee40a585920792051c1e310cd028626f853b09c5025e032801300220054456400d81760032043c0651571021600981528107272c50a823b13b50196032892480cf084c3294065812e244448488fd00ca19943348087010a119a032c85b010e021404181351a7201941ac891c80cb042c48688f50216243442d8087010a020c09a8d3910461d9449089090146028447c874706160c3c052891900ce0cbc05f80cd11d22414053812506ea23b41728243047a10c421580470fc2069c3c7858d0fde019420640a782162434079823b12490296085890d014e0294664873b0dc23a2449248f9812e244447c8919199219342358b8491f3021c0428083026a34e4411832900cf1c443b2892110b60e9c20f8e490d26019a411c905012e24440f4810b121a208c32748f592022df4411890490b7025c488890911fa216c476866911f2042c48688f51242245448c89250dd63a2247ac087010a020c09a8d3916fe23d45b08b1690b72e6c42d89210ecb1d944824b7d921223f404b8ac91221216e5cd822d11f2245448c885b16fa23d2033c13500ce24125bec1350216054248ac0a7014a33243b5874090b70e043888925173608b409a809712220214043870d16fa245442d8c5c96fb1bac085890d16a61d8459d8e050bde087c5be4b9b810e0214116890911fa025c4888665124a119e3868905012e244448488fd021624343328919026a33ac233891509aa216c47248239992216c48c891519d6249209ac135012e244448488fd0cca246449286eb1d1504d609a88f9121223f404b89110216241449284671942124c2448901173616c42be882306f208247364ca18216243448285e9012e24443268cc910b632fa5cdc901120a04d447c810b121a028c05084670b620de406c8ca102492de605f83388ecb1d34349890911fa025c488864d1cbe124c480413596f2107c085890d014e029409a89210e9a1a4c4928775120a2d1437086eb0e7a246209ac0971222242447e81350cd21994476891905ca2e6c48c841f021624344928e49120a17a437583db0eca23d25cdc69310b62e6c38e4135920a2404085890d121223f405380a3014215f449284670bd208ec2d8859f01e60dbc24f84dd026a0492736c0971222194409a833a9cbf025c488874d0d262e1c5ab4e55802e082452b4e4982161ddc3ad4b21834e2c82722ce250aa10d8602183610485387e460839c99d717a45a9485b812e244434986c310b52426085890d120a025c48889250bd22422664c09712221a4c366885a91471d0c2c7485b8e9a24822d9c0190295019e0438085010634e4676874d12422c545ab88e90b662464492806588d6162404b891102162434451806710b6215c61a85e90aba2d4c530891509021b0c408865300ca1dec0e682128b67042c5ab846b0afa162404b89110d9a193433285af0b65019604b8911021619343298669049e16bc0324ca181e608ea638c0e706f60cea622c36d066d2de6085890d012e244448289250bd224245a288fd0dd61bd424989191992245204bc09712492ade0f182148fbb387c1e647d5956e136a39fc47b03d20cd62c980bf067d097e13c868a843310b421882af05d1069623f881101931f5411140c18c4e073c31f40978c66025c12f8920812f030404380850106392469c873f11da2dc40fa8a730a1a188410c88e902162434451809710b62fe46d584bd1b461d243ca8063061e1dec4188453066a196c37f8ca10ac206942f7860a8183021c04280831c9234e439f88ed16e207d448e8a730a1a0864474835f0c4201b40858ceb0e8e115c194832d0526032406087dd1caa1a74490473f810e02140418e491a721cfc47c8b79188a2dfc4904c4586e202940518c450ec61d7c1fd86eb089a1dac48c4c4582163a144864b798216243447a8af516f12e9e406840a96f3247404380850106392469c810b121a0864474835f16f224846d58bf9045a1cfc47c88a3012e216c6388ba70d62018c3ce8a3d10621f6c58b83a7188a34c450f81a50bde182c3b185611a5e130c26086410cbe07bc1114d318e021d8415c8e8698e3248439f88f90d4e2e9e3a783a7162d2de639f88f907aa2c5a59ec5550de21c6a58bc0a501460dc458b4219843224144808087010a020c7248d390216243439f85e90afa2d6c553875f15462cf40c082bd06162df259ec57d18bd086604380850106392469c891d0216243431980a50142019c73685ab120a23f42f48b7906a60d744768c71167a07343138219174d31c62c28b0e967b247404380850106392469c8b7906ba0d4c085890d1cda24142f485ab11fa3564082873f11f2) (q (ReplayFast.packedGroup 6 0x25a27c7c4a91945008601088609f1b282434b8a0e9f170c2c1d4838c868327344c88a0913ba25e418586291699049e0938341025d3e260a8899094df29bc4364f878e6a267a1bfc12706fd3e062f28f809f0b1dd439e866c9f070fec7c0c46b1e5d245648a89609eff3d447914f7d86d623427bdc0930bf93de60a88989130e263c4a3896119b71a7466d4f778dea281a7bac37b06713dce26985190aed3dc61f882a89edf085c1544f6d940228243118b6e9ed7004400e4f6787f63d9a7b4c76b0e793d9e3b18f65940228245928a0e9ec707a41294f6188d63d7e1fd8f5d8bca3cba591c9ff140e2c8c5064f5b897a282a7acc4d30a3212727abc07100e60fd27aac20505513d4e61589ff140e1a545064f518ec61d843758f109e9f0b4c165868a9e9b1dbc39e4f259e4a284a7a5cf0b0c823c845004f2b8066263c4a389871e5626227a4cf3d01d2081403a4f4782a2263a59fc9dd167e26ea7a2c6970e393d0e4e3857d13ad3d0631489c49e7f30b40a88f389e7b3aac79dc36b066d3ce64c0857d12fd3cde7858f309e6b27e44e989b11e6712a40ee4f318c8230f44b881f512ad3cbe3b18f22887710f421d873c9e5b0de46e54f2b8d3a3362794cf290e6a281a794c7611e3a30f4793c99f161625c2792c73514093c8e61d8a149e433c2c3b086411e393c7e37a8a049e3b1bd44fc4f1b8b1a2732761ca13142a269c4bc8c591d852dbe5b789789e3319045004b6f92be2dbc5004f1786061dd439e482f884620ba78ac337067a0dbc0764f0f93723c3c5064f13942a276c2f489f49dff3bfc4e94f11941e275c2f489f09e1f276c6138a069e1b12a44da4f0b8c4218a44fc4f099e162772616cc2d141a28544ed8a0719d627d2616cef51e123c2c3b08aa718593c2e5ab89cc9e1316344e34f078696079a782c9d90bd227ca781ca0312b227ec66d89729e03281c5c589fe9dff17a44f64efd866e0cf41bd80ec9df7188c3204ef99386271459289c69def274c4eb8b2513a93bd64eb8b0713a93bce4b4897312e2309c4b24ef187be01d2777c071002a00440b28eef1de2353c4194ef18022005404289091dde2a445bf8351115a0dac4264eef82e205bc008801506860ce469c8b7f161620cc20788ac9c2f385c4204eed80ea3bae2798af6986737346194b4b8ede2d2a774c377067d22e62ed88b89dcf087c772c6f90cb906d610e81b49d77004c75d4ee3882a1132770c47b1656240652f8ced0b2624042c64edf913e0f9c2e885c510be103c0a3844708960dcc0e44edd87d61b543ad4edb8e7a1cdc16082950cce0c0a76ccb57139d144624284dd0a2211a2398c0751d561cc2568c57515a13b5e33386509cf31c6c73c84c49dab082c19f4ed3901a1032768c363191d06560ca83a5180e0a6413e4ecf86e60d42766c3b517dd3b2e11483509d930bd41294ec781fe0d42762c4fb0d113b0e1df842c9d830dd402881269d7f103c1cf4ebd858a1cf275dc011002a21523e8c7d10f313ae627d8d849d6f0054008801311690c1e12c8257053a0c1a52bca5701da01bc10a4eb586ce010c08a4eb386ce010c11f4eb1853a0c12757c2c306091bee37e86fa9b3b38346ce4ead8afa168a398c0e30671108e2f4875108462a9a394c7310e520aa2755c3e307c201d2754c3dd18013a9e1b68db09d4b24ec1b2899e871f0e4c1c7831106260ee41db8a309d471d141c5427584ea004a750c62918d13a7e1d1819302993a761e983d100e93a6e3e481b29d330f7c1ee807499ff1da467f4e97929e3a561b189969cd70a4c7354e3d851e38f268ac7050e0e0042032c0651a29353e0328d4e9b6301946d84dd780ca375a67fc06519fd371e0328dc680d30194034400b80ca002a52dc06514b5300e0328c02951b01945464bff80ca2ffa5ddc0651775177603285dc87d301941f44bb980ca2ee2331c0650cc52a560328a9495f3019457c4bb380ca2eca5d6c06517592c0e0328b0295ef019457b401380ca004a008c06500210056032801495ab019456a4acb80ca2b2a0b1c06502c529fe0328a7e8dbf019436f4a4d80ca2932520c065148128de0328a369173019445c4a2f80ca28ba515c0651455224e0328892809b0194026404f80ca013a527c065149d01d603280748a2f019428b488f80ca223a745c29307913a2628687989d0b07dc52e8293065139b603285cd0b9201d2733c36f1c6b039c71a4e5f8c46399a724c06518061d6c6dcc2a50679349e03280151a4d1946032820f1b7219442908db09b9b01946e64e3580ca372c19d8a5b1bfb0a8c0b883f4905f17a42be8b4517f2181c5868af50ec6389415e853a818b20ac416882f0f4228f411080c50f01227e032889e9bcb01941ee889e9a57019400a8d2a980f066c6034dc980ca174c2eb80749b0b1a3c34482cd04f5359e1718d669a9701940098011002a20ca69ec0650b9e17446018bba99cb05bc19c4cc980ca124c326865117c2148c1528074997f006c27b827c9953019427985c700e9328600c8102921b06444864c9783d20aa2645c167038d31760ad8a3c986705041d14bfd84e61a2a5cdc6f512e123a633588e8970b0f04171842a96fb156423c84c49697071430f4b478cd61d0258bc25d05512ae63118748955f019439c82ff155d29f60cb80bc924b14e469e4921837a34e248ec4bd12e5) (ReplayFast.packedGroup 6 0x3af43938c238a9a0052167c397081e0fec7a582cf03d23c521a5c1e508d6066c7af8f4f143a1c1400a41e581e2147c1fd81e50b82172c736834b183e184c7a8843c983f199c3358498982b27542f489ee887b28245078b0714290d2e1a5843d03c91e5e0cd87968c2f337c4e9443d8cde124c339434b81e2103c0f285cb01e2165c21e84930b8239b42e6834b08d61dd460a805107f6106c0e581271f1e3e94139868f09f23adc30b8096982b024c7b98ebc887b03c4207851f0932134c26b81e51cda172c2cb85cd0b820d2c078846b0eea3af421e83fb0836072c0938c1504e61a3c27c8eb7012e3aec30bcdaf0c2e310a60acf291e4510f67368dcd1f6607a414b820507460524539884083cb03c428f846b15fa2bfc32586690cca07942e38075087a184e7a782730d161a3c27c870c887b17147d583fb081e0b3e7b38b57132e25a458589da83cb2bf428f846b087a0b3c7a7843703c90c261cd85be83cb106c207830903ca178c61181410b7e0e8c27c82791dde23d221ec51f038e375c2f1800b087a1dda167c3fb081e1ddc1678595913e0f7457c42cf985a3d0c53d8f0883cb227c6f282730551064e5ab88b081e303c47a78193003610fc0f2819b0029064e07882cf0b82064c0cd88d90873152c2fe42cf869603c421c8f4f0c96147c2358aff09a619a433284370c26171c2e28075059e12d679f8b571f222772167cf3d059e322a21bc5b70d12152c386434b8b2a30a20c9c0f10872192c28f86130926165c2ca8e6d1e9e0fec6458f5d0cce15ec0c98c1f083a0dc417d84b5069a0d2c129804f007604a400880bd086e305409882a90dc209747bd8f97130a26447d7cb4513013e5e18583929ef73d444bc4f5d87f605444c28991154e2602645c3430675184e325851f08d62bfc334866508663cf40e387770c252d764c68b7f12e919e654889948c2734f42f1443f803213ec7dc40f18872322c246801b01e2066c325851f08d6184c44f85c50bfa024c20e827f146e28bc21f82a88c2700641fd861316ba3d72309c01903360fec3338b5d0cf218462fc86130c223af400a4b5d838e2d72766c5c700e9322e64585cb08721704078819b0bca192c28f83fb0bfa024c20e8a5b0cf2199c7664c8b81e210e4325851f08d62bfc3348665191617142198f7180163cf43bb4c8b8bca0fec766834319151f063e089ca81e303c400c8f7a9ecf271439a89cc9ebb0fc47db8b7f1e0f25cc58389709a7f1d444c789cb142225dc4a0830b16112d765ae80ed06de322e19b8b611f6d2d7619e8b61120b281c39a8a14838f05bc69f40f1887203c40e385c109260fec7a88fa8838f03c421c864b0cce0fec2e086790a3e296c0e3467982a2262439a8990838f17042e5849300a216542cb85cd0a3e0fec2358f25038e19e43cb81cb024d071e2e585c107f6399c19e83a71ecd03c621c864b0a3e0fec2358aff1852135c26986690cca03c42e281c7146e28bc21e8337086705441f8c97f1e7216320e3c77700163d441a040f18a3e071c0b785e300ea0b3c79e80ef01e202dc0e28b5c859f1dcc30f818d1916107416782cb058a0aa41f880d903ce022a0e3c51f07f611ac78385c700ea071c1fd843312093cfe4bf89cd00fa259a482cf9d1f2e24143a68b7f1f363e320e3c7730c3e06340e3841d16620b2c1628f709e0f178c79f8d3f82e20cf221dc54b002910e67ae84390b6e3ebc0cd843b1cda17040cd8c1f03ca17f221dcafd0036079400a44399eba147c5df8d3f09aa135c2698fbd0b8217342cb85cb1cda121c21c843b0327024404781930e1a335a21dc77108760b4c20e8c1f1e0e004427c866f0b7e0bec1b8890d0256057c2278fbb85321a3a783c8411f8e22a260fc271183e004a21dcf4f1f9110e673685cb0b8219ac21c87070e0a10ec20b8d4b00263df40a8443b9f7606340c9812704e23c1c1028151130226144bd892b0c2e264221ccc1519ae064c7dd84150f6e10ec6a58439067205420c9c197032602f40444fc9982a335c47a801110823f1e5bd801c9f8b0ed41d789629f07261c548899c9eff3aac19c4f5d9efe17947ae85cb1f053eee20e87751d7b0b4c75e4f7f9eba172c2e083fb08d63dfc7ae8d3f09a611ac2e585c11cda165c3358fbb1ef2147c7e1ceab1c453eee79183fb0eea3ed269fc51f1a7e3eec24c4fb597261cf414e829f05fa0cf47bc4f7b88ca3ee2591cf5316453d9e3a889f5134a21dc4a047978122064c3cb85be9ebb11ac1f98f5915fa00647da8f5d0b7e066c2f2889f1ef6005420e854b1ece3da617f8f689ef717140cd8f7a9f832d5c4e14f5d87f611ac7ae8fbc9f7f3d4c3a64fbd87e62bf47ddc0191f733ed42df4fb793962d5c4ed4b238e9a2c8a7dac1650326052a7d9cdcd06793ec665289a29eb727f45098f5b14213ebe169868895132a2442a4fad89163eae1a18dd69f5328244dd8a0f184e277252dc36b14b60cda7d3ca05136e3ccc4ec4f8f9376257c4ee8f8f128519e633c8fa58e6a3e8e4d9895713aa3e3c49d46799322282450a89bb12f2277418583b50e9e18a4254865b0cf20e2a766c76313223b3450a4fa18af615327cfc51308ca125a7ceca1514f628327cdc6eb13153e664c68a1300fa25d27cbc76113223b365048a0f1d9a25e27caceab06793e4e4c78a1500fa25da7c8c98100fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd44ab4fef9e16347479a875f0c7a190461e82bd0d66009446989d513663fbc4f750119e163ffc798900f9852190243fc22710fd3f667ec8f08a01b12a458787430cbd10ee3ae8660868b00f401f834485ab2134420883b08762142124c24905a930a6614895ca0170dd4129462f8c5e1e92804c3bf17dd401e1378074a00b09e41d24afd828a03c457e851f0b2e39b45eccdcd17b23eca801c3cf1e5930de4ce869d133d2bf60a280f10a3e2bf457f8dcd073e052461b4123867a048c19b5001942a276c5038f3313713ffe78e875e9ffb27bc7fdcb4513a93fe66988a3e9fef1b847fac75f1d753fce6ec808d1ee31a24166870c986f192c2488dcd073e050478a4b91812630da25ac4bd130d05160a2864b096a172c57f86690cca17142e5846b0866171428f8f70896b147c0a2864b08d612d4332866715fe165c5c84ff19522268a5c8ce6d0b820a0468e8b911e7a05447c4886d116625f44c7898513021d445a28aa70bd21c047f7cd130aa12e467f78b911f893fbe4c78a1513b626944fa8fed8bd232925c8cb61067912d60a2864b01e211ac25a8aff0ce639b42e087711fda0bec5c88b6106e2111a7f6cb9116c231147e244b58a3e192c23584930cd23edc25a83f115223cf47f5c99516ae265a7f0c9af13a22bac4f74fc59f4a1d425c8c9db141a27d45c889b89f4b3f147d2896099bf28ac66f4fdf931225f437a862915d22602719ce671fbe3ce471989970afa26527efcfe11fd638cc4be8fdf13013fae4cb8fdf1325394e040862d1ca53fa612e8b930d153f9e6c4875e9fcb150c32f4fe380fa2e3c4b14fe1930a38cc4cd4fdf8bd22c3a7eec6f50c52077459d875f00720ae429981850f3620e440585f508162ba44a580fb12c93f6e4be840113253f663af86f513aa3f5e5ab89c49e971d7c7a587629fab021448483509fa7273432185909fa3262c03e89729f9f262403e8970817702ec01e4fcd941218a459f4fcb9e0a284a7e4cfcb0eea3f227e5c6e10e0e025c6a58b8f1d753f2676d868a9e573cac5c78fc79f5e26127dec2f10551393627c8e4c9f7326142f489809f6b25e41ac89a69f631bac00e4fad8e420a3438d4fab895219827d2c3bf12f529b6536886894c70dc45314f97952e281a7bdca3b13dd3dce037813f011609ea61cc0cd0b2124562ef890a8fa3111c225837d02bd1e5e3e881f8828b1e5c0a24611816e00f221bc2cf0ebd05163088144859b1a24166868e828b3dcc0a289151872023c21b4c39828a3dcc48a8c390bfa13e43444e17802223d40098e171d752a3e4ed89cb12ee2a4c4a04915828a245447c85971cda3dec5478f8f941a276c4fa8a151efb1bac5a24f7b841614b243fc1ff03cd072e43f812b06fa072a7bcc08f0e192a3e7bc8a8f16f6261a7bcc98b16fe25ca7b9c14508d62bea7b0c20b066d3d7625e89a09e5f0ce4127833c95f73c2c59149158cde05163cb8afb01e211ac0a2851f15fa165c7368611183e0bfc48a8eab1e5e1c941b584469e5f245466b8f7c89330ed41c8434586a60d4213ac2750d15051657d846b0a3e2bf42cb8e6d0c22126460f84d31eba3cbc0a285bb0d0e24541a28089020202f21a2c20503ce0d1419d41459ebe02240a285bf033202f27afc2710d1d3cbe3ba8f2e9ebb1dd479787071a2a1c1400988a9115a2a444194f2f96021cf2795c9a71e53265c5a2899a922b05444c3891514e53be675d8d4b194a025a77bc77b1ae5399e4ea89ef192e2a9a57dc79715f530be7d8898c95f7184477b80f11df219ac2f2846b15fa123c7948c2f15f6399c7bc4c2f9e163cac7974afb9ef2235457d8c2f06a207842cb833a9e5f3cbc3af8b9b06d63d2e37a8c969e5311ac7914ef98bca11ac24c8f230a023c2c68e87630ebe3c74320863d004a0a447bb8c3d11a626244ea89ef18f62e8c6394ef79dee3be433586111df223e42478f791d560dac2cb83389def184477b4f21930e10044ce4ef79df223e4269877508d63bdc7914ef98a3e126277bc5971cda3ed41cb8ebd931e10044d24e338dea2e3a66fc98d134610047924c97931210044cf4c2983ea25da3cbc5cb15f918462e08afc887707d477d43979f061d445d48bb0859f1bac37a8a02824f17e42a640f181e20b3c1cb889f0b8a0f7457c812703cb103c3bb412783ca03c421d8797059e192c1cb85d10b8a1234244801907f611ac3338a2b00a2072c7d685af01de049c7d28f08872f0794167864b01e210ec1cb848907f6103c7d68ef31f523e745858f8687371a5c4d04397859e192c07881e508761e5c23184650a3e325c2e380750c2216fc1cd839705521ccc6144c97859e147c07881e50876123400d85e300de05040b88c8b883238ca167c0f103ca10ec1678c8b090e19b221dc4650d1e3d3c50e839b0b7e066c21d4c8b859e11ac616cef916ae3bda26bc9c316ae274a1a5cf531dee18f47e042cf83ca119407882cf1cda0d341678e6d03ca121c33882fd08d603c423285cb07f63d8479185bf1e420e6c1cb8c96859f079423280f1059e227c1a5834d84e61a3a1a5c2cf01e2227c2e885c50a3e127433584d709aa3d640f2846308ca11ac51583dd0832006420d81cb002a0fec3ad872506860d342a6812d0bca03b419c87631ed90b3e07881e508ca0064235834b11f216fc2e3839b146a0b3a614c7290552) (q (ReplayFast.packedGroup 6 0x3c5a394cbbd1db5192e800827f086640047f786190eba1bd480b4619968a3f8226bc5bf0a2a3734267cc8b073d12767ee873489371edc03a44339e4a31641f88f67124622744718a0912be3f344dd8a1513ba25e432189a71d8639ec3148a69043e28946028b0f02f21e84735879487e33e1c3b08b9b0e6a2c2c50343418b86171c03a866701e20d0474e834b8ca6103c1088e1e868303c433385c30b8e0b5403a42ef85460e8216ac65304222304151839d07f624141fd8f270e6a09fe4bc82499616269a0a5c015028e16fa093c9bb13ee333c50740f185aa049c1f9851f09363e041a085bf0ba2006423580f1029602441248f711859092616a812707e6147c24d8f81068216fc00c85d101e2052c04785c5113e092451a8299206d092624e866b0936006c2358f0b04fe10cc0058c030e5207a432084d681e30b5409383f30a3e126c7c083410b7e227c7ac8bbf01e20f741a68147069619bc384854d002a0bbc124434b85aa049c1f9851f09363e041a085bf028e227c1ee8f59177e03c43ad8725183e0e721a0c51f05aa049c24d8f8111f2171c1f985bf0032127426a8f5908d60d040a580910312187c1a58c311ee10d2e785834b0ede133a1a0c51f05aa049c7c088f90b8e01d41f9846b069a3c2c591851f05aa049c1f98f8111f2171c03a834d093a03c4235866b06823a7417f876f088e0dac7db8f3709ad0d0616a851f024e127433583f309363e0447c85c700ea0d3400c80f108d60d046e6839d052e3c521a0c3411f6d0dfe4d183bf12e90d067f58f37028b2c2c4b74127824e051400c83f10ba211947c085bf0296023c04885c5113e122400d864b05aa147c30c837f1ee21ddc0058e3306810dfe16a83f10b8a049c0a284890b5e147c325801b08ca227c00c85d11f0216fc0a58091011e18640c4890d01e2199c028822b06a21d94077837e8ecb300c78a4619945628bc3398f7105f621ba269c7511f6d0fc6093814508ca3e042df801902ca052c04780910a3e01d416a84890036192c23584d30ce63dc413f8fb707e22a447f582fb1845134e093814508ca3e042df801902ca052c0c482d50a3e01d400d864b01e211ac2698765143a28d439382990896133a2bdcff11319134e2df816502960624047851f0bc601d4235827f099e1dbc17f844d05523aac1b98b61151d133e7db83f115223faa0c9c9c10aba26a2093c1270c960b547c0851f01e2186444f85d10b8a0f7457c87771f7a15ec26784d31e461c247d1848908d62d240c9457b9f3e125c2bd834d08c61c242df854d028e005230cc51f01e2186403a8afd8282353a30cc1271f0203c430c84cf09a63c8c3848afd1f4740ec2a64afd81e2049c30c84891e462bf403782d50c963e0428f846b16923edc1cd8fbd0327064c0a3902f0111064e00981931d6d186616a851f00de178c0938f8101e211ac7cf84970ce60d3400c87091b7a3e8c0a3861907363eda30cc46300de147c74e902b05f600542a686191faf186c225439b8ea21d347838f27077e0e6a093c64b05aa3e0428f86651f3e125c00c84630b7e05940a380751f46049c1ee8af90e5e1c9460f87289f47192c6e68f14824f0b543328f9f0a3e3e0424b85bf02ca01d41a681470c9603c42358fb71f46049c3708fd71fdf25a458589969faf3f5c5758b5713510bce54b8661095226ca093c2d50a3e3e042df81650bc601d40a3846305e6049c00a826b18472d8415441278ada049a179c73305e6308a7d1c51f0bc6180403a8665092e118c7cf866708d6107c3b782ff1d3a40ac22580150c3607142a68f090dc23e8c68e8fdd0ec11f46314865e85ab172c078846b05aa40cc3368487028a1f4457d4f23a0760d3260fc26b18450b562e590330b8239b42cb851f08d60b5460f84870ce23fbc7858f2320020e5c3a68f350d3a19044f789d5133e07a45a28b0b1f662e6a7f7c465143a28d41a686e1052e14b47e28f2b1429307e2e590330b82147c078846b028a2bf460f87d11e163c8c8088eff1e6e403a3e8ce6d04e640f216ac5cb206617047368f8101e211ac16a8465090e16fc33887d11e4640043a68f350d3a27bc4ea85e91fde2a9a3e8c2ff146a30c414c87d085ab40cc736851f01e211ac0a28afd183e3a7410b839f073a052413782d4842f3a741398bcf042e40e2819c5cb01e2124c2468145206640f4800903f96c20e7281ece6d0d1e40ee2dd8dbca0730bfc74e82a8a06712342e08e6d0a3e09bc1398d4f029222d442888a710aa40c62f48bd09fb33a741d0455193ea2614548899a82ef05dc2a84f819f0240cc2f2846b1fb13e0681985cb20621704243848d1f0140d66de8e6c9fdf3fbc7915033a06211ac50e86e1206640d281bcc310eb540d62f2875f1e1140ce2db8e4d1ee240c42db82cd1c9a00542e58a351cda0a5c14a829904e6121c2468597031e287437085e501e230c4338844b0a5a3f143af8a14a06316e428f80f11a9e0512817c26f074940b65ac895ca057192c2458fbd9d3a3ef403a502985f2112a813cb3b192d3e062358f230bca3e047f7d0011fde1d42812c643161d408e1808371088940864b381f51299407e5388222a03b1dc43e8501b87a23ef61358fbca03326c44e98b651385405e4d989c516ca2752124c26b04920aa280ac295073914f629e854b0e793fde7fb8eeca027) (ReplayFast.packedGroup 6 0x25844b88b9b02a20cc63008330893b2dfc7ef4331971e1272177c1e50d26192417783310d8a2ffc3638141038e10cc0a0817118460e7c1fd86dd0e9a283478986eb0ecd1b7650a89a70c2728944bc433185de079432483310a461b746e68dd705360d0c1ce454d87a20a6c1ce433185de0cc40f244f5859e1d82198c3310a461b72198c43d06620a6c153839c85df079432486bb0cce199436886cf1596050417784339d3a3afa177c1c71cda0bbc1fd843285df0504032839e85ab26e425489da83cb03c416a81e50ca620ec2ca8207113e184c79142078cce1c94460868a83cb081c17781e50cd23ea20f2c2d501e2194c41d82ef1182171444f82a315f207941ce420785aa03c432982070733083444f420785aa03c432982ef0ce6081c329883b11820b3c10982a315f239a42e2877707320234044808b114e1d7c1cdc5e91d6d0e664608213054639a446c839b0826104400a42ef85aa03c432982ef141218a410382d519fe199c0788653107625e433289bb13ee257c460821305462be473485cb0e5e1c9442a89cd19da13d4620839889eb0e6c20d84191d750e66228889d1246149427a854d093e197c4ee86430a8617ac58742ef81e20b5432982ef040f081c44f42ef8cce0b540788653107628ac4608cff0cca084c15185cb1cd20e643b28deb0b72310400a841905dd20ee108889e873303c416a865319fe28ac332866704260a8c57c85cb0e5e1c941cc876590a2213c4078805107622b4453884d1162077459d8735080a2bd43b2439984260a8c46083990736222c470c5bb0745222e20c814a8737084c1518e1e873313d42a6849f073a0fec3b181dd18290b5607882d507320e6c445886f10aa246447c439b9bb209e41cd84f309f21a2c10380750e1a05047a7900491170e6416a80f11116194c10782110412369448c886f11f223847f9808d0112022c6118e6d09e63bbc2f1488b87320b5444589199c9a16dc7b848e190de23e47f988a909e613e413c891903cd222e1cc82d501e2194c43788f911c222a47f98a0d04f2081c27986eb00ea1d841fd888a91c303c416a83990ca621bc47c8ff311c213cc27c82791233081c34580750e1a3d3c44548f98292344c2df86131e9e13cc27c807512320042470c0f110de2134046808b1fe6007438684f30dd61a2c3b0827311820fec03a8c23049e05c40b58b0b19e222b2437c4fb08d21a242a48f708737376413c81e709f21a2c168870c87330b5421e839901e2194c16a82111cda308c21b8f131e221d3447c8697133e27bc21189d487330b54167839b17e20e621cdc5e5086d0e66470866905aa03c46fb886f04060e641ce83a70ea23c3a1cccd13073216fc28a8d4e8733050403a827d0732022c16084ef08d2308c24f901d073639165038b73141937de47080f11a4f08343294d13829236f41cf85bf1cda308c0b88ca98a2a178a470c33110de0b5447088c1073a0e9c61182cf0ea22a26789875e91c3230415188e09447103c1ce48e186620e7246cca23011921be078865286630fec20783f085ab199416a8331137621bc2f289dd0952360458786e111b2190a437cc1f185a32a475d42ef91820bbc109433190de0b54616866701e223843298211041208ac544819b0332301c1988350951317946168c1f002a004454483fb1fee05041ec839e95630de439848e191c21a2c3708ab09233065c48c4c8b8022349a437c2d501e221bc32982110412322c654c1470b7e13cc20d8d4e991730b460f88f51d6e00546118eef1b5e17a47fb491982de02f2482c57d171121be16a8c2d183e199c078865311821a2c34786e10ec20fec27988c11232051c482886f1116178a48cc8c100262462616c7071bed308e2e18ecc923324641094c1f89f21c143444905828e0bbc65442d5920a19944dd866712be284c504889d12460b542f28bbd13ba3f342548bc3043603cc6c08d59161e1bdc2c2854302ea03dc0c08943177e269c7618363085a0dbc1d38dca977f103c76741779cda1d44303828102ed2ef62f2902513b92d262089028920b0b5433286670bca18663af876315a61bd4489888d136627544ab8d5909522f0c4828b0e86970f146b443418ec61d7c15e8e6d0ea2181c1408e4485ab199c07882d5068228541a58b4912f10d2e7368b0b0ea2269c1d3834a86830d0416a866501e218645a4ce6d0422194a591ca051223276481889f28c331864800490583021d0c2c28fe48c3339b43a68281120a244c469888d136627544f78aa70bd218646898c7b1ae6243638087a0920b1bd40ee8b3b0e6a1a8c30c875f0572240c43e896917f2366a437c3a1054639b21a0c5c105ab1994333834105aa21bc47cc3cf081e0dac7158a29073a1eac19c8cf10292084410480ed023609f4164c2c906a121be43789cd1f9a26ec4ee89790c86103c10d84a90b462c340798ecf128521be43789d513de17a480b486f8dea077459d8fe10c321d7c299890310fa253c4de89ab12d217bc3b2cced0946150a0f5c1eb0e530c34325c21d03bd0c56039891085ab0d0433286670702192c18b82d5113a238c4e68a0912be3f344dd89dd1e1218a410e84a9169a11b475680b306290b563338665068203c416a44d7838e3c5216ad0010ea20e9c325877505aa194c10484d702ca178c28d8729073a0fec20c87610dc2))) (q (ReplayFast.packedGroup 6 0x31606282eb17a9031610389a705d6283c4af82e514260d8c33984bb141218a437188e3113a248c09f897919121c745b98a3b0a16149c349869b03ca21bc4c88f89074e31a41858d530c02170422e832b07fe157c06289cc85d7081c09f86cd03ca199c2e28f890d9a191c39742078c8e04fc33d86c30ca60e64323813f0cf61b0c329820707be0bac20f80691076227c2e582811fa23cfc0a8886d12c2261479c89810b1e2c342f4823b019e1ed2175c2eb10dd19ee103813f0cf6246451b876d1f9610da48cc67b07be263410382cf123119ee09f867b17e231061b583e510760cda5f8c2070cf62f5609f886f1797173c6014bb992fe2e3c4ca467b827e19ec5dc8a370eae191c693889e977319ec1ef820709ea325c31486691fb63d2c167813f1772172c7194bb98c020614574865b0cba00e425382b90f0e31b448b467b840e0f7c09f8673097619ec51b876d1f9e3f440a8898519d6260233dc2cf18b221bc7e78fd10ebe0e9c63684f51fc6061481382b91166251c4bd86290cb60b9464485330e3a10c428587a10c0619ea437caf90b8a1dda1efc13f03ca2a341ef8141040e1b0c1678bf1073d081e09f86470d9a081c397c83b0ca510f67a582ef933617a44cb4207827e171436681e50cce191c10381511312261437a8fae840f1b34329820715f20bae151889e827f04fc50a82ef05d610f4397899110de0dac472ca91134d21be32388e510de194c10882091b0a2154279807501ba05c419c4a198dba264248ccb8f13451d9607a88228d8b16ac50c413f8eca0bac323813f06da1b1447cc20f1772194a362c20f188a0e9c3348647159e3c3a09fcbcb0eca0bbc175813e8c9303f401e43479206230c3c3413f8c8e246409f8a0d0dd61d843af8ebd17aa3c4a09fc647027e1b841a3886f0ca61a2c34482110412028c27980750c92022c6c780dd1f8519263ae88f91ea10d1e34986490d8a39dc79e8d88827f191c3b08b8f07f61d34349886f0ca608441048d8509e613e403a8bb1027e0d1a5eac36b11ca23e248cc2cf09ea10dc20384091232226448f895d140e359431481dd13b6166c5978822923310dc2048407059e2f54636874d1ae21024203869711a622344ea8c7b12312f561678917112225645018d6503ba275c2cd8823062631fa5e5c2ef131e1d94175898b0dd6191c4c08b45130a395c47cc6530422308a472c6490d8a36c2405c62b0cb51d9617782eb0eca23e43348f93101605442e08f3f00fa22bc43488ef1f263f447c888e50afa101c2048aa3179335c448cc7a11af5202e3348fd10c8e1bac3af8761030a3f4437589610ec223cc459886d1f2231ec72b8e270ca623045fc868b0d1e13e438682ab143e1e6c51e880b0d5a289420548f985de0bac3b28673179208b4472891911be247c4dc8a0d13b61bac63d88f891cb1d84472830b19dd246617782eb0ce62f2448c875f16fe33ba48cc22d0eba2dfc47788af12ca24644b44bc9845a25f44c586eb11e622cc3b0875f030a26042548ae90be2198431682b90f0524662f888f891cb1d846778cbb076a380434988e48ecb0bbc17587650cd224643348ef316fe3c3a48cc97d1316262461389808ecb3e4c7e78b071fa10bae17786470cca0bac35d87651376246432982110412361427984fb00ea2154736813f01ba273405e80f3120a277248cca151322199c35d864712f20c2c1da86531426257c4bc835d17911d96323876505d61aec329821105de08246c284f300ea39b427d86651232084435d82091b0a13cc03a84fb17961d84370868b01463dcc045834781ba05c405e834706712f2e1fd84010d7636142798075183e13ec5d880dd027e308c2bb80bd068e040419c83e31f912ec604488ad01160dac7ea491992fa20cc4bf8981027e0374254891901791d9617782eb0d76199c3b28bb114210bce3c6883105e52ec64ba898d06160ed44ad80fb11cb3fa41c5476585de0bac35d86650cce191c472876512ba2dfc4a248f989521d845748661080e102472947658eca23e248cc0f31d5923e63b083fb0812100407d88ef10d225944b1896909522ba463d8bd50cc218ac079821b0a860d4407a83731251239643688b311e6263c4be894712c226043b2835d18f612a45748bd50ec21d7c33087450c56060c10f8543010202ac406832b077e102a46cc35d06ce24a2445c21f1a651d9637088e486630d9c02180f70b4a05e408b42f3898e1324284856285d70cc417786650cce1c441798a1313222854504895f13763f344ee821f15d61bdc3a889dd09520e9c1db83af0772269c1b58337067207a410880bf05d61d944a18dcb139a190c7568183161d1d9607b8eb485d7269c471889d1246287c0408a3d0fd6140417587311892250a179c66520020cc4177866505e63e9a1c2c3b707720e1444d8c7285e7199433382f30c33255c4a586f515d6253a179c6650cce1c447ef876513aa31ec30c85f30ea226cc44688d312260e9c1db83af07722ec41b5833703d2084417987010102287c3f58a3d05d61404624873112750bce3b082f317aa0fec5e547658dea077439a875f0ea214cc01c86290dea0e0c1c28c7f0d0a226c2cd845d09ca240c3f88d468c8f191c078433185de199c33283310e5f264450a86dd96fe25e2198c6dd123e263c5038f470dea0cc236ec49d11de) (q (ReplayFast.packedGroup 6 0x394e16f8e749c9b270c467890f1112325c7e08e338a1a1d3270fc75d030a359432e865b043e14cc09a878719aa208c3a480af16a1081e4ff89c3119e243c444896f040e1d0c315862d17f21d3467687510b1a1e041e28e889b8331ec4e943f184e6308a103c9c3119e243c44484bb040e27b45fc85e90bda17bc6768751078a0fc438087a519a2305640e8bf087e3359432e821f19a1081e467890f11121804103876115561c044e98b4d061a0c3c1f883c50ea10fc62f98c9700be3342103c75d030a197432d821f07e214cc256878683cb0314338871103ca081c4fc8957182a37042e58a070ebe1c04569888d11a6244c25d8d110b8227bc5d18e291c03018c51e8df79062287c2b08e250c152db62358b6d01e137ae51e8561035a18226e0c95713f23c2c6e08a2b133e32944c48deb0ec5334e51e87dd19a6287a6f5c3db07f6379c54e814102923c5455bc297156d37064e28a071226234c4468ad30ec61d7c3808d111006330c4ea8db196b62d342be81810166167c6bdc08110462034188840a9aa71d345d18d411d161d42661ce7b112d305610380c513f23c2c66185c5182934ce73588bc9a4f0d8c2f785ed0eba100c6b28c510f4a22f40f9828d05261e4c12188c5008d330e50389571986170460a4cc39a62344444688d3122627144018cbb111a234c489875d0cb627542998c9699772aac4ea8c978be6287c6208a3c98a317bc64d4c419c121d425f8c007043a12c432f480388fa1ac431e452f835a18321ccc52f1c35081e0f280c50ce21bd410383990ebe200c51589490dea2e3c4a38cff174f253c2f48952964f1bd474381dd0e6a14cc201818501021e943ed881d044611740ec874890072ea44ae43998dea3c2c25d880306c62c9c515875f11ee0c5c1cc4b2786a62f445938e83123d2c9e18b8f0b09760e6653b8b3b07320772401c6f5062e3a1c3af8a7703ba2c9c3a58a2b07320154029809b00ae026404e88f71a1210c45c781e9074e0f344798e47066e200c05f836f023231421ccc735030a14cc10e821f006e1bd409a87a5174e1f7c40e8b8f08ba0e643a44b278e6a077453b86f51d0e087410f875f062e2c9c20f8bf1174f0614299821f006e02043d2880d103a102c22e8ba70e912c9e5938ba9123d2c9e0c28533006e04d43d287df103a11743a48b2707330e64030826519851176299859b08ba12c25f8c91f17ab0dac7414ba786260e1c2a1845b14952c9e1c08383164e3af21ccc7f10fbe0e62103c6f503ca0314785890f12aa081c5158fff03ba3b9c39a853307f604d479087f11bce0974589c6851136116c2724207818a255437a81e50ce2081c3af85c11dfd081e18b84bb040d28de3b787ed838a2b42103c9c313fe233c48788890dea3c2c3af81dd1dce359439a8533026a061466a87a50e92207410387ed07061d42103c9c3000a02bc5a884b083cb0314785871103ca1d2c103891311a622344fc897112ae33640fa86410b9614344e2847514620a0444f4a3186ba1adc41f88450f3a033c38f8b1306591cbe0fa835d0c8211d466c850d00da191c37f8919080a1cba48cc35d0f4220fc35b805d1d0a0c3c0ed472f9cd61adc41f88450f421e7471283bd0859191e0fa835d0c8211d403683f19aca196c32e875f0ec214cc0c281350a86335472d432f819e0ef4197420783ca28ac10342eb83ba14cc59d886716561cd40c282b91b3602046668ba6840f079406285cb16761cd415c86f50ebe0774299803718b23c2c1758a77040e23bc4a2896312ce04d46b2840116561f7c3f88cd50e920e663f6800509ca19f434286a11b75081e15c81850a6600dc433820711d625343d0808116561e543ed80cf0052088a103c867057214cc6d680fb19b207d410342eb9e160baa0f2c0c503ca107c1cc88df123e27fc503895d1eee25dc3af8e87043e0fc40ee439983ca107c0628f0b0ce212ec1cc85890c8e244c44689f912e2255c66c86b30d623cc44ea872f10df2fe40318a61102e11fa397c5e90b8227ba394c75f0cb61d8409a84530d33204c23f467b90623702323cf0b17521bd448788cf12aa25bc3af81dd1dce0fc639a8533030a03ec56b43999e160e6448988d3111a27e44b88957138a336435986b11e6211d44ea8b4d061a0c3c5fc8a3087bf2fe4676879d0f321f943c082690e510e667858ba905d71bd4444890f12aa25bc4e189d3169a15f43af830f154617cc59d81dd095a150a0f2c0c51e160fc40f2891f13fe281c75e89a512ba2f447bb89771676077461483810806219c66c8533040f04d4320869f0fbe1fc42298dbb09ca292a0f2cf2703ca031437a875f0b82081a0f2c0c51e4e079437a875f040f2ea477f41e5818a3c9c1f886010dea2cec0ee875f057214cc0c28347150a1d343a88ba90d46243c42d896e83432cec501413f9d4e3d5c622413386c60d9449341278dea2622062c207027e191c0628a370eda049c36181e50ca620ec1cc8f88824f04fc0628c41040e04fc0628a2b141e28243718a370eda27dc20f88e3113a248c4bc82eb13223e24185822d0cd226ec2ae8699024e3eb45b98a3b094e0ab417387e70fd21e8451e83b3026606841c681850c150bae09f80c503ca2a340a0885e818b081c509813f0c8e269c06286c303ca194c4c881e910762c644bc40c5840e031433482eb1f51) (ReplayFast.packedGroup 6 0x3e9a1f8c1f307e225744a6862109a623ac45588650ebe1bfc38087631b62253a269c94d11d622ac432894f0afa2a8c6e88d31040e1d8a1f8c1f307e224541f881f3018a19c425d871109a622fc4e58879138238a45d18d111d9a2b4c7004eeb95a631cc3b14e5b90561582269c1f30ebe1b840f284d300e23baa6f5c0b90679134e0628671097607cc1f884d31bd6188453b8ec30ebe1c0437f87631b6207944ed876307f618847618a771c52344472d8d5312da1cbc73ac9851c1f35dc6394deb8c4229dc761875f0e021bfc3b18db1134a266c7148e5b1aa5134e1f8862103e603140f2867109761c4453b8ec31d9a245426989cb138237447148ad30ec6101450f87a1105637aa269c41f0eea1c443af84d30dc201cc35f84f30ae2126e78b873d05821a321f8c62103e603140f286710b860fc41a9836306ba0d9c7db8e750bf617e4707849b11ed39d62e18fa31cea23ba7dbc99512ce24c43b78eab038a113c17f8c229c1f383c24dc76f0aea1d7c37085c70935383e45b8997012e15f455182ab16b61d243b181811c1d3e8e3108ec31d9a1d7c7d186e11d6a26527d1c75f15a61d8c3708eb5132e2d6c2be81810e92383e3d280b30f7203e224dca7f09351cbe7558fa31451134e20f86211d8629dc33a87630e5e344426943f1818a079433881f307e2383c7db899514923ad27dbcecd0c423b0c53b875f15a61d8c3708eb51b62265a7d7cdcd1f4f0e7c7d1c39d028231721f8c5c307e23a22707cca51d9a18847618a770b86383c4e5897f1c5234443af8ad30ec61b841fd8405143e28f40a78a7f00ea335c6de8273029228d44584e0f883e18847618a770b8619d43888e0f1a22134c6994e0f8b861c44397c41f1d9a18847618a770cea2b4c3b1820709a71c2c3978976840f38a466141f3818a0794338820709a617140f98ba685df1d843808a1f0f4228f43f382e91c1d07ce2e281f306c628ac17741f38b8a07cc7ac4f919456265274ac3fb08023d9c4bf4d27835e3a44306850917e530562f78ecd0c423b0c2f68a1f0fe6204c53b86b7147a2fcc52e81ad08fe114c32d865f0eba08bc21741f38b8a3c8c76686211d8629dc2e284bb182a017403088bd03e60a34539824308ea349c7c385ed0bde076c3d085810f1e011c061858e9a4f22f43108ec314ee39ac6938f80982b171425d8c151d2a3e1e515899a9d2b12ec60a8e9508fa2d5c4e84e95897630547c08aab1d293e061fd8401130a3d9e754889e9d2b12ec60a8ecd0c423b0c53b8e9513a1340e6818761055e0ae411e464783da18ec2c9858d02b62cb2269c207018a079433884bb0e22134c43288ab11d6257432389531c521d3469886b31e61191e4a6860111d6191c6988e290c0223ac45588651ba23a9c5558c97129d191e4a48eb518461b841408ea70ec1134e2698207018a191c3384f59998227027a7c82b02b23cde2b0860c8c8f1c447898f231a2238a476686211d8629dc25d864713823cc62f685ef143e1e8451e882b0ac21d44628c1590c19191e6888e291d9a18847618a770976191c60acecd0c423b0c53b85e90bda17bc6288c150f493c8e04f809b1e1f18344854ef38bda17bc50f89199cf628f2323cea71556325c4e844d3818a19c410385e503ca191c18b85c31cea134c7668ef3134a1c2c1b189189de71dbc7558eb50e4e1c1438388f51d9f06f459c4ecd843e1c04743470b87f63af46e6839d179e0e7c13982150e160cf248cc6211d8629dc69989db0be2272c4ed89191d2b17cc7058a3e9233272c23e8fb689a724642694e758aea0fc41b1836711ee39d447343f19a1207a41f88f3d11ed0fc604e809b07e210ba48cce291a6234443108ec314ee1804753876115561b8464b8e1f1c4a3ad474a8eb51232265a75ac5750ede308c36087b69b833aac2078e2b073a31761398074923334443108ec314ee12ec73d842d147a1e541d7881b17e2329c3a487a9015e163a1f8c09d01360fec200843111e60e9c1f8839c89a738a46988d1114ee180431084bb09a61d843708aab11fe3b0c2ba89bd0be6287c51e814f14fe39ec62e44d391fe18847618a770eba06146b2865b0a6604d43c38081102612b4411859b101a1d24189840b11fe344453b8d9b08fe0f0c26946478c423b0c53b86750e223a246e08977139630a41ae864719b201b432086ff0a1a11d448c85f313b537063108ec31d6a3702761c039006e197a75ac6011a223a9c5558621100634c453b84bb192e25a472dc6211006344453b81f517f2190451e87950f3211d440d8bf1194e396c3c04ea78c42200c6988a770eba0614743865b006e14cc70f4e8991de0d746d64e1f992e1e1a6e0cd310aea188425d8967204223fc66c8e290c821a4c39486e1161631764ca876f0f6e308a103c0c503ca19c44aa82071697171477f420793fe081c4e188cf121e222470f87431d4e2d2c4f685ed0bde1d343a8858d0b1e287c149850d18b92d2e753862d0c561d0c7448dc116953a9e15587010ec20fec2038403130e26741e78a291c560dac0a38a7f183e3f52744c5f313a52d2e2ba86011386233c48788890bca12ec3c387a50f36393440a87810f92017403084810b22030c49c81b30b5a2d2c4ce83631a45387e70f8efe9ceb16b45a54e1f9112243c46789c30c02387c3b087011556274c72682811845)))) (q (q (ReplayFast.packedGroup 6 0xb40f285cf061236c210bc5c51f95079601681e5042e2f445024217818a27f45088a050d3a256c10b89a30a7a2dc44ba453d97aa281210bca050dea2e3c4c680c5070227644fe8a050dea284468886211236236c2f885f31e4a100c50f87df042e359413242178d3a19fa0f2c02d12b607944ba821707e214f4524898d11c20542524c53d042e22962e4872e8a7b0314338802d03ca256c4fe8975042e268c466898d0b8222945c8853d0bfa066c524453d8eea13e4382856b0a7a1a3414a8f16914b0c2468988a50e0a1c1c6458a49828e40d2452cb031d8a2292184c41b0832322c27c870506121a3210bc02d03ca25d450880c513fa18844ad891b11b6225433884bb0e22272410b8a4913e6200c6888bf919872b4c3af8063147a1c046fb4a4983ca0314338802d042e29244ba895b11c31d8c47080fb131923862e18e9d11c21d8a524c02d09a528ce1878a32842f3f2c2f289751422170c269876f1d6a308c3828707042e322c4c681bd076a2b4469f42179492085a269c97514222c2c4d141f38806330a0f2c02d018a03c433881e50b921b142e081f3131a0fc4269470b80c628f4418870a969f1bfc257865a8e17287c2b08b4e89a732944d18eab0ec60fec1b58c4b19e20ce40e4818b1e92023c38543f18b823f2a0f9c5c91f5e134c38287070836322a0f2c02d142203144fe895b0ce227240f283f1131a07cc6888ad30c42200c48d88db112a383c3b141f3805a031433881e503e63f2a1f8c3cf1bb23ebc514839d09e60fc40a38277183e00526eccc1f149310442098c8a83e7170c755876f18463ad417f87050e0e3b3c64541e5934607cc0f2849b994a26320f2c1e5174e3ebc03984f30ae229243ba849a974f0fec3b14865883610646454609943e15840d3860883cb170c0f241f383e6170c7e543f19bb2052445241f394223f2c0f28a91131907966e68c2304e628d473483a3114a16ec6ec402d83ca07cc5d381f30b960314016886503ca07cc2e08151130e172476683f10dc21d841fd82171cd93b36062802d10ca3a264b789ff14e72c2c4ce4865805a03140f281f30b8227b44ff88cf121e22242e48eff17461d8c1fd8faf1a82261a394c2711ea900b60f985cb00591c2e1158350805b07940f98ba7018a1c4433881f30e521704016895d0e16254a397ce9d081e3e9a385c8eb1156219425d8ba31c5234c45698e01050239b2016c0c50e2219c40f281f30b921ca407885c10e16054438885c9005a12ec744876307f629cc7a78f471d9a18847618a770e5d3e4602382429e9f172452d4a73930a296e74e8fa68e1703c401684bb1d56188453b8ec31d9a1d8c1fd870b13ea0dac6788919833e181a385c76315a638a4688870b122a1cbe6888e2915a62e8c700470b87f61cbc485898518e6053c1b58a5b00ea235414b8205146a229a016c02d12ba254c4a48b5f124e1b14585894481a72fe451f402d8c42162425d870b02a231643af86ff0e0229dc7448ec3005a266c4b189a517f238a46d58e00805b1d8c1fd86210cea101450f87af0fe624644fa898f12ee30a466c8a731f4614341878fa70d6e0e9c02e82df005a231406949199c52344448c470b8d8a188453b8ec315a61d8c1fd870b1f5e38a46888f4f11ee383c4bd4f4f994a26145af892a97cf39b43a8827317cd1ca60f985c903ca07cc3948ba78d8239b2394c1f30b821ca45d34f31850201d25fece291ba234c477947298c42031433881e503e617043888a771d863b34394841f17fa3cc43ae865b1e2634447148f4f121617a44814f4f8a660614040880d1c1e102a798cecd0c423b0c53b8e6d05023c4c7918aab097638a43a88f310bde287c3d08f4f14793cc64c283b9147a287c2f989d097fb3a741f886e111c21d821f8ce9d07e11ca676686211d8629dc062867103e6170425d87110e5226944cd88f71a2238a4798472981e2031433881e503e61704388872917fa1d747954bfd86c634cc60a8bfd02a23d1c585896097fb162433a84bb0d8a2ff260ac09b013a10ba5fec3631d9a18847618a7717fa27d44a08d2718292ff67148a911de62612394c36303ca0314394809b013a3a242178dcd11c30fec7d347299d9a18847618a77018a19c40f281f30b82162425d88e107f61d747d38dcd1e26344471487291de629cc0fa896c91c307940f987610dc22ff473644d39b9a0fc6736827311c21a320f9c1f3018a079433883f10b9e134c7db4c8d8b1a18142848f9119193ede3b18a2b07f636c479044d389761c442e284d31f6e2532695c0111a553ede4a988eb115618843af8ad30e023bc2269c5c509a53e8e3108cd906c60ca41aa8a73077a143464e4f918dfe3e1e293865a991b227c2c786070c0a0a046464f818a4e1812269c5cf09a63e44652897f0ec60fec6d844d38976134c48a86210ebe1c047618f8089a718843af870114ee3b0c48a84d29f032b4c31087111f0e3bc630386051c4a1e84415856108fa142c31e44d38ec62b4c25d840509a63e026d8cfa71d523bc2269c7a10f1e0d8c44f860716be0a042138047193607b412143f183e603140f2867109761c441f88889121e233c4e189ff09a627b45d1874d0ea21d7c569860505261c042858e0089a7170c26988cf121e22243af8ad30ec61c044e9857d1b62195c2cf44d3994a261c3b183fb16c2) (q (ReplayFast.packedGroup 6 0x1e943f88a71163e075c11140d384a207340168e6d0cd6034c1408ba91226234c44689891c5234c42e08a490bda17bc6bb8a3e81a739b45d483350502244c469888d136625c47148d31071629242f685ef01a50e2e4b8888d11a6244c17e8281045a2c2c4cf83d10ede21fc49d835f13aa17c42f984a90f4a1e8455e8a710f2a0f1c7278222866b0f5c13ac20b188909460e680c51e1600b433582511112243c4678f1d136227e44ff8b3b03ba1cd415c8533094604d43ef87f10e9a1d4435286a3070a3942128c0c5039a3c2c016866b04ea094444c88df123e281c4dc89cb131e2cec0ee873514be11ec1cb42519e1609445d4838b1e1626cc52f81e9066909d60e680c51e1600b4335843f1132237c48f8a071372272c59d81dd0e6a297c23d8274887f09441c5880307020c5c21f8a4917521d3456f891311a626cc53e875094932ea44f7443f9752200c300891311a622344d98d3114be2c141488ea719750e5e0e785331c86351a1c5cba913890cd65d48b61072e26cc4e2837708f60cd213ac2b9039e390c09a426d84163bf2128cba90ea226cc4e2897114be11ec1938592839b03140e6869304a21d344ff4251839a1b04349802d0cd639b43a68576839b073413680c518463bfa0e6c26d04a219d4016866b045a1c4473681cd1372272c3108a5f0aee0a4413a8317108509d64e589b90c42297c2bb829108f6263c48f88df113209d44fa85ed0bde16340aac7470b02378c0e781d11d0e1d74380839307161e6c0aa8d1884eb272c4dc862114be0a443008a48839b094413681cd18461d443a68293087d093e60f827500250736016825104da2a0c2f281cd0ea20e9c5c884f300ea05bc12781c6972316fc05c8f2e849f093c19c4a8380363ae20e6c2510ea200b4335831704da308c3a68a8307721ac414983a7039a17b42f78b910402071c1008efc972300c440788051ff107364d788851382242c46588a708f61e540e68ca70b192a0e358897d12fe261443688b311e629f623d8bfd0b26056c74542758e0e09d218ac76f150509b612880c5005a09b44ff8987062a2dfc4b748ad86ee1dbc541887f067e29f4076426d84da17044568f1296ab13ec2348b5515ed22b6128826d0b820a040168315087f1d443a686b1115a17b42f7843f16fe0ee44778869115e3fe221fc86d087d22b64c28b7f12d910fe4b088b311e622b218ac20b04e32d84622426d84da0c520ffc1ff04e20aa2136c28104a219d4016866b045a1c44136843f1087226446f89b9139625dc310847b14be16340f785810afe1e0465388dd10861e3c2c986b7019a2e4233cc045099510fe17e85e51f8a1d443b783a70cf213ec21f8c1f059a112c0de80148cf33f1417e8ba1037a186c53e8f4d0cf21c14383801297430bf47e2876f0ea20e9c5d04a7d837a186c68a8f4c90ff0df40e2844e8cf320cc5bf884c84db00b4116866b04a20a0430083171492082c17e8b6110fe0aa41368c1f0cf20052524c89911be247c4dc89cb131e188423d8a5f16ae16343a38de3039e0744743875d0a6e1c041c9817f0f0d21fe105860105fa0a042f28b61055209c4136887f1bd616fc27c80110cf305cc33c876f037a2a0a33cca490cf225fa524ca490c423b0c6988a770e9a1ac423d8d1d1c3e3a9c5554a4992fa2a444c9487f90660224046803b007e2a441298377012d0946062802d0cd6094434986c11cda395c4ff857793722ebc4e54251818a094401685e50aee25bc77f89ff0b86308c343827316161d444ce83a7207239a40ff88408aef085c77f4251805a19ac12885c11cda09cc43f85e51cda079417e827300e60a043438a490292344c73485bf07a213e43ba85770e7a106c68a4a49914e21340188805101e22a42f685ef1c5222b65fc8ff884a300b43358a4904a218847618a770bca1a1c456827904ee29f42f184f30b7e052442688b1114e213c40788a90bda17bc52f8d311b5607bc64d4a7d82de05042df84f914fa22a40448eee94fb344c53e8010915b22b461985e2915b05040b883a284a31794128868789f6307c616814a84a300b452483150d0e1c9c1268251115a337e0388eec915b01d46e6816f067d1a1e310802d0cd6179452483150d0e0ddc12a83cf115a09e466f84f315b6213c01d803f1ec6297a66fc3cf19ca01d2456cbd5073a13cc1fd8b930d191a1e524831519be09dc13c8a490eea00b433586211d8629dc2f283150d0e13cc28d85bf0e7a1c14456468780ea1a1c0a085be8d0f031427c86870aee3e1266fcbd5186713cc34748ad8292051c6d788f5101e2ff44564bd5986601d2524c02d0cd6085c61186210b8609cc17e8a3517aa09cc51a8a4897ab3a74184825494932924140822d1132237c48f89b9139626944bb8a5f08f60c241ac81ef0b1a0e9c3a38ca711ba32d4584878f0f2a2e46022850b099529265248b71932a2c2c4b34a4996c20c261548e6903d207fc52f884e842f170c10b824d04a2375a0f2c3d705fa079210bcdcd18460796139820b055100b601681e50daa227a016c02d03ca395c50841e5805a079410b830919bd2386782875e861300b410b8a050dea0c243af453d913e0bfc76f449b9aae181451e8527105a1822184c02d03ca33fc7e5421783ca28ac01681e5042e268c24d802d03ca173c1848db10336106460f8c8a8613) (ReplayFast.packedGroup 6 0x23ec4d989af13521cd40ee8b3b0bd217b42f782b90f1a207c258845d08ea1632084c2ef01a6042444f85b70ebe1b84464410985de034c016866b018a172c80c866b0b96188453b8ec30212171448a889f050219d43a587110ebe1d8c569870114563f6c3d98ca51a8e266c4ca87af8f5e1fcc45947b3922a26144bd8c951aae225a2c3c7491c061902177c0c501a600b41778b4a8aa30ea41ac842a8613227c2e7830885df172c177446f930a0c2c4b64335935617a44d742ef8b8a1af4078866b05de0cd42f489c1072711ec5ab42ef866a179431081091d8629dc2e785d116aa0bbc3b0865b1d0e061415c8533072611ec52f8d1d0b1a073c717439387f63a542a8899485df227c17e86211d861af433a86e10eba14dc3808cd7072617bc687889f050218847618a770e961c443cd878d143e1ecc42388b312fe22c405482ef12ce0c2c3a4858708de128c31e84c50aae1ada177c89f0502173c11687111806082c5158337132a0d4c1bd82ef1a4e24c2459c6211d8629dc23d8a5f160a16342c986b70b02335402f85571d2207bc265811101a10e4e4c2890b13821e1c23d8a5f02fe16340f48747071a0e4c1d38b16866b179431081090cea26bc19a89a88aef1e3440f845c866b25f42e7889f066a1d841fd8fdb0aa328bc1b88e1c866b0a042f785ed11f618847618a770e961c44380878d143e207c423830912ca0c2c3a4845d19aa2af40e780c10c82143435b4309980609d2084c6bd0d0e227c1ee82fd04e607fc1848e691161034e062802d0cd6034c0849001066a3cd21a0c5850e910cd619a834109522f0c07981dd157a1d8c10d83fb06a2007c1b68f2686832f444ea433597a226ca10bc6b30c7e05de147874e821f0fec1a84109842e034c062802d0cd61c440bb8889121e233c4d889ff02120d044f641099362233c48788890c02274c2548bc301e636043b18ad3161e356438083fb03020bcc3a187470b0a1e6c3d2865f0f021eec10d81cf016a04240878351065a0db44b7417791660cd410b80d3005a15dc3af8763057a0fec3108a771d862b4c2a8817713b612a45e18abd120303cc10d801e82ef39b414089151c5205dc73a45518ec63af448a83410aa1236e68589609167085c06988b30c422db445d875f0ec61b841fd8b031152052481a48bb8b9a2d52459c21701a61d8c1fd8be68aef170410b43f1813e026448184a909910cd6069802d0cd626e419a83f112ca2dfc4be43f18cd625f447d88bb10ea1d8c1fd8fdb1166350c4d74335805a19ac4dc821701a61c4419a89650b8238a46d58bf910ea23ec4d788bb1985085e06980c5005a19ac116871107e2085c80c86750c4215dc48088db12fe2dfc4b348db8c422b4c23d8a5f004a38a45828d1d1d861d8c35988db1c1e2582480c875117623ec4be89651c52369c5fc8eea90872cdc3a18c04842f19ac80c86750cd608b43888621042e15de4dc89cb12ee297c0fb8842842f188433587110aee38a453b8d311d862b4c3b18915042e240412a89c112ce26545d18dab112d24063b18ad31c52188423d8a5f160a0a4410388db1aa625b210bc217135115de310866b0b8634c4569875f0ec615dc76186e1120209545b8490d96162652480c3fb14ee38a4310847b14be2c1468e82910d26081c46d896306023a743b78f4d073a112c2b682771241236e5fc81ef0f2a329c3a488ad864216422bbc96507f623ec45d88751b56081c52d899287e319d406980c5005a19ac38883f1115a237c48f89ff1372272c2bb898f0c422b4c52f82910ec60fec75e8d4711661fcc4fa8c950d6d22b61f880d3018a00b445683170cd6222448788cf1362261c3b18ca507f63c8445989ed192a354a459c5c3120122b61f8831701a6188446d8ad3115a38a453b8d311d861d8c48a88b312fe369c70748b38ec638a43108b050d66081c6a98e74915b236c1f880d3005a19ac2e188ad00ea053c569875f0ec61c041fd8901116632dc4bf48b38c4211ec52f80251c522c1468e8ec30d6631cc45948ad85022b4c3af87630e020fec45688b3194a22dc47b88711c52383a459c86d116623cc103897a915b0bf445648db8c420fc418b80d3005a19ac4be88db0b8632943b1899307f6240618083770ede3aac22348db935223ec45d8875135e2a444018d52915b0ddc1f0876f088d0fc601681e501a61d7c3b186e107f6337c7d742179de226ba069c0c501a627f410b8a051752284210bc0d307e2085a19ac1e51cd9085e0698a11042e0cd45ae438b96fe263219ac0d3042e26344e48a11005a19ac4db80c513fa246c46d8895071627cc48080d3005a031444a88db123627f433589b71422272410b898d071627cc19a8c22871718844018baf0d660e2a19ac0d3042e28447e5802d04160bf403783351319085e06989c9142200b433589b7018a27f448d88db112a085c456897492031b0461148ad8c42200c3108dab087f11ec48043978b2616340678b2c842f034c4e4802d0cd626dc06289fd042e1a4c5d74217805a034c10b41e58d8207921c5c5ed0bde35dc7078795121a1d8210bc2171f950cd65b08a91115a268a0e6c0ed067d034e062802d0cd608b40e68f0b01a6243c4678f1d136209444fc40d3839a0314785802d0cd608b406988df123e281c4dc8f7704a32cec0ee8735057214cc09a84a3030a))) (q (ReplayFast.packedGroup 6 0xe9c05f83271dd225e21efc02d142a269c1ef8a9113210f7e01680c514020d142f2802b0cd626ec1278a1313ee285431089a711c6227449183df12f23ed41df8dab13ba2cfc5878d591c9e161477b43df9402179433589bb142a188459b89a707be39b40f28a4887bf27dc50a889d124627346ab847b16162d7c6e887991e36164c3d880d18b020342127c02d068a031426b402b805a28541a280c50ce2257c127899107be00ac34389910a6a1d42015ca010bf217ec2ba8ebb0b7a1704471889d1246273432186210e92200c5f9831308ea1d4c1dc802a87bf00b4127899111ca2852127c0c50ce212ec016895f142a0d142f28a010c4222744918587049e16241ef897903ea336435886b30c8221bc4ee43df94020f3c392424f87020d14062802d1402188450989cd16da2ea4504824f12f20d741ef424f879e301c3238141029229fc5aa824f10a9191e1e78ebe8b7b0be43498c3f0e0e3d322c3c0c50ce212ec016895f142a0d142f28a010c421c444d38b6d1a22161c4fb85bd16be250c36286468b7b1794310889d124627344018d570c0a28f441685610a563e1a2c3c9a7142a17042fc85fb1d7627744af85e5139a190c5ad859f095a16f42e186471b9a161a323cb0b12f116f650086211006238c44e8923187e39ec3a480b30055161e2e1827707462f542de81410cf1135e2fc85fb1d7616dc2e38c230cf229221a2c4d7145600b450a834513221b74323858709ae1ca61bb8e6d07c23d82323c02d0c8e161c1a2899109ae1a1e062802d02a2285450086210b9a39b417f83e116da2ea43a68a090d262d54343872910a91a1e1b588d48c8f17042c3c02d068a264450a86dd005a27341a28991142a135c0628a010c421d441d385350cd60ddc3434535939a35dc50086211006227449183b70f2a20643a688e30ce2257c25d86471e3211d421f821d0622359455e8df30a6a15f4258443f994e2cbc3bd4345805a285426b80c5068a2734736892107a21b0444b4345805a28545b0802d0b0e0e0450a84d7018a28043108b6d175228241ef840f1d7e2f3c0b2814916aa0d121efca0117521884401897911c622744918dab087e26ec335895f16de07d423a806d07bd1c9631085cd1cda2db45d48a09117629fc1398a510745161e01684d7142a03145008ba90b0e2822343c9bb0e7e297a2c3c3cf081e370475f8bcf0a460524343885489af00b40628a010c42245426b85870aad18261ff8a1e8aaf284c2e585cf113e171460182810aad161e48a8de509af24542e28609093700b44c889f7134e031450086211426172c44f89cd0502155c26b8b2b0f66238c44e89230e2212ec335895f06c63b9c24d8587035a0eb430687250859161e3ca8a3d0f4220b40d38f368aaf27dc4e68991134e238c44e892312f23ed47c483a9061633b44668b19199a19ac584879f03de26ec2c38557072d135e509828113221d2c4d384d70f6709d433844d793ee2734500862111c622744918711097619ac4af836309ae11f46938f190b26250c0f48b3289af135c6ab81ad075a1834216852907fa1c961ff8a2c89af1e7442286b711ba18fc23a81e9005e02a426b4609922a00b4392826c865f28245008b2b12f2219c31088e3113a248c388832e84db00b450489a7018a28043108a1311c6227449187110b96173c44f85d10b8a273414089f7165609b44bc8fb5065f33b477089bb0cd6257c7b681f51dce11d424d832f0c421e5451e81db10321dec41686090bd62fc2136c02d139a03145008b2b05020e043a583170f6609b41cf83a307f60a5c6eb8353085a06bc1b7894284db00b40628a01070227341408a1316560c5c3d9862102620524541826d0ce12a0e18b82810702238c44e89230e2212ec335895f06c63b9c24d8a83035a057421680bf07f62f62541c795147a334c3d0882d030a182224dc6f70cb614cc24d47b38c42238c44e89230e221f746ab8e0902b606b42c785930c1a11ec2948561137620ac3358819194e2fc44af47258d7a227c3d987250eb524560168a1516c2245253ec751142929462dd81491ebe215248ac02d018a28043108a15134e28045248a91122a2642524ca15124330fc3a64915942a24543498a7f02de2c2c31f8a5112f1245648a86871492093c490885509f22b6a524c147149239b452dc273074529260a3839f0746065c13c8855017a16fc0b78ca89243093c75d885504ee39a248ac5c7184629fc44bc7b304e61c143838ebb028e0e8a3d9c2730d0e335c734885485970b2c1cf47af802a36ba33cca7f0e0e3152177ce9d0822112a0aaccad0e91042600b80ec81a70ddc1058252805b034c062802d0cd604240aa425188f634720aacf0b045a173c44f85c50b960a043d98f350e9608b43888ec302aa24545e8876315a626cc4f789c513121ebc6a341559d860bbc44b8ec308f6297c68e858d04a21d1c7618a7713de262433c85ed0bde0c5c0aa47b39e160e043d9890f1e3a26c44fc89ed0ec22a5c32d8bd10bda0ae4251813511931f7c3f888b39b762c7a3d9ca771d861ecc48a8bd1136627bc4e28c9508f6297c21f859303d225c405f8fb28f673b0c17787b3112f271447f82508f673b0c53b847b14be34742c9858d03d202fc3a38e470cf2094637a82508cf311ec2c989ef12e210fc06685870aaf155c3c8867885df) (q (ReplayFast.packedGroup 6 0x314015866f0cda034c01b85c506fa012c33c85ab15761ecc10d87bd0d2a27bc4ea85e904761d9c07983fb003d19e604a85bd018a00ac337866d01a600dc2e2804b0cf227bc34a86868cf31bac310841f045a173c44f828118da3b0c55d86790a9e15e439086050a4a0ab45e346c5938a3d645e840958b7a0314015866f0cda034c01b85c500960c2439485ab0d8a1bac55d821b14ee188404a47bd8dd62f7c52e47b393821e0e5a289bc8ea727444b68f510afa0fec6348db1130902561be841f020a227c14086cb05f607fc1298095146a1ecc3a98b4513811d4e3c187528f6722d47a883fb01fa0d423c1c5e904762d4430381570f691d4e45389d112da39a42be8c6913091ca62de80c5005619bc33680d3006e17141be804b0612173c44f86cb05f62aec33c821b11fa15e4129853f012a1a322dec02b018a19bc33680d30b7a00da362c5cf145d16f62e285bd0c8f3c443af45bd8b8a27c444889170c4212ec2de85ab138e3c447a18c8c8b7b1c0437f85c513e20df402588d7122e12ec2e589c70b7a03cc11d89d68b7b04ac09680bf033e164c303860d08fa17bc516403780561b1432380c50cde08b433684bb061216f47858499059e034c394899f0d2a00da394c22d059e12ec24c8b8f0b9e00dc74c869513111b16062802b0cda16b4323866f045a12ec2de8f0b09320b3c02580d30d8a1a544cf8679171e15bc74c89888c8f00ac062866f0cda034c18485bd1e16161c3bb875b0d2608b425d8499059e00de2e5889f05021d4c01b88b711ee21c44ca899f0e522e2a01bc4bb1d0e1c6c31f8037013e0094323475392da25c467589688e7f1d1c2c7472991ba221c4cb464787be27bc4ea85e910ae21746ab8767080631322dec0d3005616f450589a30c8e37942dbc6eb0b6d1c962e8888e8dbb0a8c14f82528cef26844b986770752262a362c0c5005619b42d6866f00961a1e375871b0a9e19e631086eb16da1f522dec30901a60314015866d0cde172c44f85bd0c8e0e9c1ee829f06ea012c129867704362aea33bc9171122235c4d08973138e262c310835908020c2c0aa874903de335471685508c8f00ac06985c50eee17445dd45bd8056034c2e28777113e17441518bba8b6f2e3c4c6430981a6031401583090cdd161e2e280d28aaf16b41bd80e30382304a24cc2cf122e235c4d08a03164e1d7a1efcb2717a109b61058074839b283c5bd8a1481a7034c50a80c5140200ac5bd8a0e81a700ac06280d3039a092e4fd82078dd63bfc3af41cd818a00ac33684bb01a6073425e8498839b245c44888d7141a27c478889d70c4238a45d18217169e34c4700410f897a27c2069c02b018a081c4fd86eb0ebe081c062802b0cde19b408789d301a625bc0e689390b822c544e141cd86fa16b402581c5025e04b405b85c10b8e03ba069c207018a00ac337866d021e274c4fd86eb01a617044fd86eb13fe274c3b083fb0be217940e6898718b635c472641cd86ee0f3c715826d1a260732069c3770b8207142d6804b138604bc096857d017e03cc2c88ead08d6127c3b084db01a60fec2b7824b1d561112103c10f00560314337820707be28343758abb0ece00b42ab8b5b1b15155e1fd890087bf17041ef4225844a3b221efc02b049e081c50686eb123e237c31080c50cde08b45618abb0a6600b42be85f3065d034e2d680d2865f1d843a482b903b21e0a069c377038a012c09784db01c6153c2b7872100ea0b5c06942078b82043c0158207083e34c43b18ad3049e12f446b8891122e18840168f4316b6167c3a48181016635ea103c02b049e12f448b86011c5234c410386210ec2085c7534207897a235c44889170c421bfc0168217192d043e01580c50cda0cbc08783df09ae12f44d089f1040e2c2c4b94207897a235c44889170c422ff45af8b6d0d8a24f2087c32f00560314337810f040e3a220a2c1451339081e015832f040e135e50684998dd62a22087c10f07bf222448788cf13f627fc4f6899d0dd61d3433b87610ebe1ab42018ef2821f081c50689f50dd62aec10d80831e2603cc3b3836d021d081e25e89171122235c4d089f117fa2b4c103432f8b820cba103ca770c421d7c3b18d890dd61c0448b8a0d042e081a197c02b018a0cbc1ef802b049e18846118281005a15f45ab802708fa11d45a88ec30c4212643a4891f12ee0c34519449b86b224a224cc4bd0ea226841df897287bf00ac062832f0056093c062866f005a0db41ef416782ce05a419c43df98462d441058b28868b24ac4968af312790cbe4fd89ff133a1bac4e989c30afa2a8c33b875f0ec2100c726426d8416308a127c9c7097a272a016c9d7097a276a015c02b0b9600b4127866b13762ef41a2424f805628ac01585cb00561714127802b018a00b450086210aae126a127c02d134e0314509802b0b8a27dc4af8363139a2804310874b11c622744918711049e25e45b781f519b2143423a826d0cea3d9c51883fb1a6509b6509895f06c60cba127c02b068a0f6c44f85b704da1b541a6402b868a1794062802d14021884471889d12462854015866b1376093c4fb83df09ae27342c3899117461ca44bc830b1b561d246b987bd13ba2cfc5e18d590b0a05ec3bd81d70931161e5008621137617944ee8b3f1786086c079853586e2103c1a844d788f6297c3a8859303d2) (ReplayFast.packedGroup 6 0x2f663678bcc97ab01bc1088892979715c426e4bc79b9a375c19c821101c601d2078c65301e2193a5decdbd04f9202e256880a884f182c3b384270e4114be2978a3c97630b7438e414b89f6052a5d7c57d0b3e12bc61a88df10ba1e846b3879497431d8c3af83fb0dc22c0a5c8c02d13a5093e12789cc96e73d744ce4b718cd219425b7c74916c221ba5b6c3751d952d7650086c314112d5658a8942909f004400a8013109d2d2e676832e967f0bec10688ec967b16b42ba8c16966b033c2c74b338d5607dc52e44998e8612620e5c04b039500ce3008032832b066c0ca46e38e221b8a1ecc3d91c552cbe3b48edd11052cb62ef8d40965306b46ff47a38a6e1e8a385c5df0e15072e2d581ca964f02746374b1d804a378a58bc0151c2d0656047819495f301cc72449018c5a240256dc08d17612abe0398bd8950718a47734a559d8204a2528c76f155d07ae31681ea949305047b94a478daa3da238fc35d0e3d0e662828398946b0dac54c4a33812632fa518c5051c350fa63b683e890f7119443d4065854e0192516ca3d0f2a287c480877a91db0df44764a2b8136027421849218d86193a48ac5eb034e181a480c6ef0442197247ec6ed143d237e20187010ecd2356361864d112f225c32748cd841e311245ec585166922ee1048dc6916f147c32648b5895a2ab2457c1e9067d229e1048a54912f3e7c166c2cd01461a3a443c49f0a9e1362087c9f513da043c4fb424f849e270a076c0b902c203b2437c747148e0ce242ac3e319c921365e58af8909327144ea823b13dd2066224844f082a0c123eaca0d0dd628523e7c9fb0dd628023dec0911ef11b8e16786e314111ed60098f6a8f6711ec4dd44b5896a2642069c01101a51d4e0f48b28896b12d44c546cb83c200fa34ccc75129d1a464ee86f513a91a1e5cd89788cf33c745004677938a1bd44e6466f853a0a8c22543df819e0f7a336c54509fd191e107852c8b6f26845c5899c8b0f0fac13a4577841a332a24cc62b0c5a1df44118d2d0b3d065e1bb88f8831b06340cb812c876b0ddc7bf439785f61112184cf01141907fe69c83b51a9507e61f888fa81a7004c00a8840818b1a8445e404991a20cec1028e6c806f26044be8f39161d00ae0158037018a034c337822d0092107c0ff8cc7141e28243718a010d2a238c44e8b8b06123d9438e8a3b08ea0a2417381cf0fce1fa43bd87cf19da07e20ffc0d30e4a07fa184c6ef1d0e0ab438e41ff81a6172c01b8309009200ac0628a011426034c337839712f2250c1af89cd019a00a4471889d1246173c44f8b0d0b2628bc14081ff194e11f44c88b1d0f290e5e18480490b0e031401b80d30056283c44f828113ee27344bc8ced020a107c500862111c6227449186430b1a163c23a80cf13ba29a40d28c61065e28f43ca85eb01921dec50f82211d0d06963da8b5a81931bbc3898d5b143d012601b858713ee031450086210056283c50980d30cda12ec337822d134e1ddc1cb8a090d2a1b8c06489791f6a2c9431f8e870e3607a40f7821b0ab61c745b982d705ba114c0d288e3113a12ec11680491286012c80540c9941e28243718a010d2a0c5c5c5871d14760b7417181cf03f203243e64397934e34f47da8725072d0f7e063879e872f331c5008a0f1a7a25e4471889d1246227c2de8ced050226446668b19068b1e7c19781ef04971aa41cb4037818a00ac06980370b8a092a01bc0370056282c375858711c10cbe3108a5d0f3e18f2154cb15139102562db89a2806f0314015866f0cda12ec0698309006e0aa404a42b397a22712154c6930b96227c2e282810d963c2c167822d065e0aa41ef82b3138224c445f88ff10f2271412a835f12fe2c9459e8a7b1a8e358458e8a3c865f0b3c4b988ef12da25c44b388dd1656119c38e8ac3086e1cd47028e1b1aea1fc409a42eb859e191a154c2cf0932271c20f82ea812b00ac19780c51e1600dc18480d30cda12ec33785cb0b9e227c2e282cf045a02541a282a90566270445f88ff138a25fc34a830b164a31fc53d871b167a115c6a385090d310aa647788af15860aa455d4095859e08b474c809507be107c12a82eb056729dc6368ec315862aec33b893b0d2a2c945298bd10e6a33b40608475056638c2175c9171122235c49e8a0306be0bac3af43df859e126453b8c6d1d862b0c2bb8677132a0f7c4e2467786be0334586802919aa2dd440d845c8aef24b41ef893a812b25cc4b88b8b0eb607a43bb82fb01290aa6154875e868b245c46b8973127a271c4c5835f019a0c2c3a48155065616041d9879f0b250cbe31080370612034c062802b0cda12ec337822d0b96173c44f85c5050229dc761832f145e0bec33c86eb15762b0c63687b303fe1d7c29982a9068a274449989810bde03341af8c5b199a33ca1a2cb150bd224da0ffc273146a07fa197c6210b8a3b0c2e785cb0eee16f433b83450dd62aec5618c6d065e0aa446d432f865e27044ca869112fd0cbe58a8753132e1a444c042a98a6625b44b085ef18b615dc19741ff85f607fc13982550d0e0aa4424884d03d20d7c586874716d519e64b989c719da19e2394c96106be24aa343c2731cd119e648b88d712e624f44e3835f019a2c343a381550b2607a43cf82a9163a09cc4c545bd8b9e3a643ad4199833217f204acbe5055100de04a85bd0dd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ec3034afb8aea19ac2704a6394c63aea577c3010cd62f4a531cb67002a004c008803b010a00ac53187b506022a2a531c6eb0ec20fec5314a8b86e20962527c57509b51d4e046808901161d4c00e86eb011202340458b45142f37b43d74753892619946648c830b4e214481887ae8d97227c5b346c98ed6306a354c3fb02c609cc3548eed00ea13cc3448bff0d922c5a354c3fb00e22bf22f0c4231d6d165e00a801300222b6c1fd8521954e3ada28ec0cb0b1d14663a3835f0655145e28f833d038e165c2f044df80ca05c4329851f08ca3eec03a44d580ca194a05bc8d1016e295a268c9d10afa2702266cc3f14290bd64f089e90d3a278a144c9b908f627fa126c349137d09167b08074844b1aa474041cb842201d2091c4a3094e2882090ca5d0e3a0304144822f0f2d046e3a9859081fb105c527408780ea2a345e6403f8a3a08942d580fd007e0f9404384d509a2046c13a807482370df454c810b01b2046c36d812107ca0df478a824d088a105c5458014810f00fc1f2851d044a16ac07e837d0096021c17d82f500ea072c06c811b0db60cfc0918245069f105c1a841cb86fa2a62043c03f146a1474476820b00ea0df40258259007e0f9411280d902421b2c0438519067d00fe07e837d007e02fc5ed819f0c8e08942d681cb0cd600ac0878c570c0d0cfe242801509660cfa0e5c03f017e072a01fc2250b5616b41be803f093e0d3c32384df0602145c474434f844a00fc26684d1093e16b41be804b01b204841a78a170a42080419980410966005428c825906021dc420b84488a33091428c45218b5616b41be804b04ae145e10d8abd192d00fe01f85118cd232fa01fc2250a42048406c851d0b5616b41be804b0a2e144412c88ed03c20ccc01f87711671148611285ab0a2e072a28ec0fd06fa038c0df8bda8a33105c5ce45118602137e1278b5107e50d3e07e804b06fa049417a8087066623b201fc37d0096334c03a837d00960c042b888e909ba121401f422581fa0df4025812b15de147405f80e70a2208941a7802b0972137c2bc851919a601d2112c0fd1842012c1be812b01b214440dc82250a420102288c04b0a3a2bec015851105f601d42b2851f09c5144607e804b06fa04ac01580d90a3a096447681e1007e082c259851100e92bee07e804b06fa04ac0738611817e0d3a112c201044a004a290c10b002914761be80e3023b06fc60940fd823a02fc28e80fd0a2f00ac1a7411d8a3a03f4015866b0cd20474079837d0096304c51a819f038a145a28ec11d01ce166428f83b48a2f26fc08789cf1d5a127c5ab8be30c19110e1278ead07e50d3e4df858f069315f44e7411b84020f9477e40fd81fe04741be804b0236110c1a48909096603f41a7434986fa012c28e411b823a0df402580d901c6046c28b86110692137c25989090a3b0bd45fe451780360d3a1a4c611090a3aac03a82fb06910cfe2b284dc823b0df408e86470b5616b4079851d0a2e0cfc1d383e5021e1d44041451d860219ac4768517841e07a42d5811d0b5a03cc290851d0a2d148608e8a348a3b19ac0e5451787e6093c087857d0b42020c11d8c071e210d2612c83490889021e049808f05ea0964043844488870df40258c1309c2137c0df851908833aac76a807487e72e444ee434f807a0c26100822704ad072e1be804b06720cec1da82010396096417a8441024a03fc48480fd007a12cc28841cb86fa012c0e5834f0249072e1be833b048a08040f4833907c60f841e783b51532194402581c50372110c1a781cb04520294042856507e613742a485170a3a3efc18443f388d60fcc2908d850e822bea29fc53f0a96187a6d8cbff0ca608441048d851b5f145403a47b3939a1ecc5004b018d822c0439c42a785420a9c2254dad8422193a3dac0150f6936862868b569b171f941324851802a004400988509af725241b3892c976f39cc5db871a8da31b4439d4b7986d62de26b9c29704f9359e107837b066d356e2578d5a8d370b8c34d871c9ab7179c6744d53807200d475688c29a9702fc7234a3f88ee28fa6a1c6bb170d3506449820d00e934fe01a87789a6715f45d18b5119d22d6c6d086050c0e149c6994169888e113474e8eab054e05a41fb4d3382ea041c29d41938326271a696c37500960bda68ec8ef1b5a23aa68cc04b097134560328db89a272b044ff4c2186fa3082685c2090ca533c6284860499cb281c31189fe99bf013426e4abf9372276c55f89fe99af08446654c1185f63042669c2fd0416096a661c2fd04b60a9439d4cbf86f619425cec1b9173932ee50289fd0d3a284265bce9d073932b67d983d7052e0e8a52bca5711a12ef65de83a49953283c5ac895e96ab27345aa89dc993709cc360868a991f269c647895e87130e244fb4c979386274c5008eff19d1325674e8448991b0b041ce4c75986a2502637cbed159531b613b816285e3261c4c8898b097a263a177c2f105dd31561398bff0d1d30d649e84bd127130ce712842c8297052c0a38d13200a02220a5c08f0122052a60bca0f0d4e280248ec97912ee24744b748d3911a234c4898a3e919f2224467890f147d301e5548a0085ef0bdc5fec22904b12fc668289fe85970b2c1d14be78d3a25c22bcc4e109be14642bc47258f9a07ea2dec7250b792f9650087cf16892f7e4d2902d1419) (q (ReplayFast.packedGroup 6 0xce2005c01d0d8629ac00581711b61034e069875a81bb037404448518db236b2427c1cb066d21061ba8ec681ab045c08c80ab01a91c1e3828707002120ce3888ca912be14ac5d248278d161514347480f8a3e1662404c4191c71201672089a682432ccc35581208f6b2f143ad47af92ca2d944b4454d873e15340b2807481bf037c04447658bde2f220e4c16703911d4e13c83a28e5f1c0420387608db7193c3268211092a01d2365c2a504291aa63a68a148117104c00840898112022a046c37718963aac122408b811a022c00846638f663c222f0ce9d0826112a2eec1c50b5a3082290c76d145e1122267ca1f1c5228f2263c2950609114e2d6804b15f50e6e3668aec84331df466a84530b2107fe3af82bd0ec5071e1be8a9e81f319a456440d38bb62a3204bc6c30c9a147c331403b8bb62eea018c3db1d3e379a00ec3db0eb629ac54686d902ca071c10484ce802b1a8c3a64013865a0ca40ad82931c41004610c8d2b002a004c008880f00623aec069809700761004202840310663adc07c882703fe0e6c2f887af0f1a20c426388a90d9600743868c8916b21aa4285885115d6157a263cebb01a6025c01d8403080a00540098011101e00c42008eb703fe17c450f87f10fbe086469580f91016359426388510c522c7c13282871b9d131e00a8011002600ec1fd80d3012e3aec200883303fe0e6c3d788270b863ebc58b41ff9fea03e65b380150022004c01d83fb01a6025c75d840110661bd442886e10dd61ed464d81631dda01c45248d4e808333c42c6403b802a00440098ebb008200ec53d87610a421ed43d780f91d6e209c01581ff0cae12a45a6884f0bc222c20ffc0110026005475d8a7b0ec61d84555852101f23adc413802b0e02203c01885f3143e1ebc3da8041007620140ff884f0aea178425c88b10b5a2d347568c430c5a18ac07a877c83ff3aec64582191a56034c04b87610e022aac00a8013002200c4407876314f6148475b85f30f361f2441387a10f5e20142cb81ff0b8222c20ffc3631c1636740d9879505be10ba07cceb70026005400885dd116208646958ebb0ec2131c32c85210f5e1c0453d87b515561d8c020880f007600c42f98ead104e1e6c059802b0f7603e42cb81ff109d177610c8d2b1d761d8426386590e8e005400880130a421ebc380876314f61ed45558041101e00ec0188eb70be6168c413879b016600ac3dd80f90bc2213c2cbc04305e5131e3a28ebb002a004400985210f5e29ec3da80410076197c26388b11d6e12a4413884f00561782263c7451d76197c00a8011002614843d78a7b0f6a010401d8eb70952209c427802b03ff15d407dc4dd08d62d5a069c0110026005441381ff01a622a407d88330b9e1cba0ffc0150022004c07d8833043234ac75d88510dea2a0c3af87530e6903ee64582191a56004400a801301a622a436d8d3906ba3aec019830b0f5e07fc42880fb0e6a3aea0ffc76d0bba0fa44588d911081034e20f8ebb04320054009801101a622c426381ff15b6165c1b583fb0f5e1d8439a86e10dd621443da88270ede00ac2e18b01156209ec52b86bb0d15131e75d84c70ec21cd437086eb10a21ed429087af19362f32263c013002a004406988b1191608646958ebb083e203c4028909010a0fec263875f0e022b6c5df8d39188623640668eb70e3e2d6c2be806b0eca33a2263cebb0eba131c3a9c1850702107c00a80130022203c018840b101a02042f88eb6898f08646958d6507f6131c00980150022034c458841f100a00c410f865d0c562b6c3c08ced1a71131e00980150022034c45882191a563aec20f8909010a131c69c81ff07021d4c452875f030a202410f865d0e862efc5868c429013202420548a59d76004c00a801101a622c43a9880f00621bfc380875d0f4a06045ad8eb683ff322c69c8bf9043234ac1ae8015002600444078031106607fc07d8de90ec1131e75d841f00260054008880f0062131c00a801300220fec56d47539d7600540098011101e00c4263c7610ec62aac38087a50be63ada20ecad30dfe14cc33040d3883a08646958ebb083e00540098011101e20140188909010a229475b8c7b142e103c5df8adb188634e45ca8a630e9218840698753109e12a40218827098e00ac6494a638e8a0c3418787810a861e94380865c942f3aec531841f002a004c0088597142d298e00a8011002620cc5bf8d38914b107400a801100263aec75b84ad0b3e17a450b441d914a10742c18eb6914b161475b441d9d76298c3b183fb043234ac20e8851083e3aec00a801300222b6c69c80fb104e22944194a63843234ac75d80150026004440788051d6e17cc3a18c7b0b363f922f0c5a71b85107675d8bd103ba166c75b42199d76298c04b8909010a2ce447a821907f62e4210cc013002a00443b08fb114c6025c59c88f516162e7420e8b67043221442f087af1a7207946114bcd98462d9a5cecb3911ea298c04b8909010a2e461a8836d162d086639a8b3911ea298c04b822d002a004c008880f100a00c4484808507f61014201835106a60dd41b68c431a723adc1df8a25201231ec35186a50f421e543f381a904311b2e20086ca967317843d785c516cd1b2e67f88328bc3298c1cd8ef90bc21d8c1fd8eb72062214475486ca8bc323d42f08096962f2c2c69c4afd95ea) (ReplayFast.packedGroup 6 0x2f16785874b17fa1332487c2d30e962a2426688c993f21a944878f0b10a6313c5fe8f1d167607745e887350572128c6cd81351aee23225cbc0db02550b4e3a584cd01720e1420f8f0b10a6313c7618af505a627e448786a517a22cec39a81dd0bde0ae46cd8a8b9aee2b5a169c0b9070a1d2c2668af50976214c6278c2b0e221a74359891305a6389453081590ea10b4e6988af505a617bc3d0882b1e6d0b4e5d18b970c15053e3b78301151502e6615876f0d261d2c05c814f151215d416982ff19190b4e61580b9029e2a242ba874b1e1613346038435178a2c843b7869305a61e1c6498c1b0ebd324e34981850ec2306e17a86e100561cda5a3c6a517a21cd46cd81dc8f0f3c2c7618853189e23d461f8a8313f10b4e6e48abf0a3a15f45f8414f8e96012478584cd180e3b0c21a8bc5164230ac3b78601189e1a4c25d80430ce20b4c16b82ff05f23124120821f029e1cdc370875f0ec22ba40c288f500a61e1a0a7c2910a9e15cc2b68c9f00ea004431d814f02e6233a169cf0b0e9613346038c2b0ede313c34987410e7230842b986e105560b4c3af8761030a23d45fc8be706d61bb2545c575168d02e660d81bd18562f143b78c930aea15b402780110e9630ac11883010d2602e45454c9398560c043a5876f0d2632361188740983730ac180876f1836322e1b8844c98370fec615874b099a1dbc34987610dc208c46f74bc598561dbc3498c1b0056322c17f8c210e720b4c5e24c8b9846306a63ec2e9085d31d64c4869d130d313e35886a313f1308639c8c190e1d306e3a582f4870b0e144f648f591ea27e435988d291eb1a9434e88ce870b1a744f7404980922fc478588f5062e308420f84cd18362afc5428d530afa0a5458d87511c122d5c61f850d13f2243c33c8e8b070a1cd260dc04906a6306c47a8c4396c2372a61fc69d0d66244c5304b1b8be62c6a5f8c9d50d3a274a47ac049086a23d45f34abf938a1a744e14a8993661a744d8404992ba01244bb88f586ba32ea024ca0718423d4c024876f099a27d481889da80933d4c1a98c1b1842281c2668049157e03fc47a88a91eee07145444abf882a0d4410d8b3a882b105420b80108093012460d8c21099a3d4c5038abf13b6152c3f6903113e92afe7a9856b0d261cdc118c02b05e901261a98c1b12ba08c44e580e700920bd2118c9b9157e08c45f84c21987e257461089a4987f10d461f8c21133930fe21a869d133e30861b18cba983730845908c1b08692f9e5f3896e984325744a08c1b86ce32ea590c93b0d3a24e2376c76f1d56112422381c301770bfc03a40178176064400b40bb8176064400c452f8c0a181c2858b2081931bb4389852f0191301e56986ff1c6d011623d87430c822c140fa81f703de329c3c787950a16164c26580cd00892ff637f8a7497c70dcc50b41c7838a1dbc0e34bd996a216346768dd497a706043b14bcd834610ba5e4c1ef02aa368a5e2c1c506e611325e0c53705621e825d2ce3316ad2e7673d80150f2a07cc37d876094c338a47fc46ab8d560eec0fb8db4945b10145e047a38de6100c3b046818bde389430341558e861d1c0aa462f8d021a0c37486e70c5d04e65308480807b00f409c80bc829b3b0c5164121999a1e8a070c061024102260708088827b04f40444139827202220a1c1430111035e06b808881b7036c04440d981b202220a4c149011102a60548088803300640a64017802e0532081c01702052e564a3897b1da2262a5c8c6c3117627a250dc04b14352d9e3af8d8f1f352ce605f80f3025522ee45d86c30d76395c7c7476596ea17b462d876495333df44ec48bb8d8e308a150c8bb01ba0ce214ac57d154505ae65c89c702d625cc54c80bf0e7d05ae185898b07aa103c70c816b0eda27c41508295088a067c78886068543227c4f2416b881e0f543ad85230892111c0b582a100e92c5e3008f1091af07fc6994779936a3c343008105122e235c5078f110c022c3c2d2858515a63d440ff81810ef12bee0738b3095b7039c6ee445f88be27da54fc9a713ee31f44af4a3f95aa1b6467a42db85b628fc64f4a5796e626923facc7512850b463578dde858727b44f7869513e105864cc8401130502f605e8088820326441858978807b040401e40b985a20b0c39c403187b6391c1d180b902c200c21ccc2650fca1fd41cc4a17838a1dbc22748ab8cca2f6203ec07d12a114f6015864c886b255c34e895480fb01f462c8151128e10d429e895d16c2316403e894502a2251c21a853d12ba253c4af89531156285c2e4882f1299285e62c807d02a2251c2078ebf028210d44a9895f06a6253c2f4807505fe246422248b1891a194a2a6c52300ca153229ec76b0a7910d603e895312be253c2f48c4e80fb25141af892718b20d4c0e284350ede285c4af807d128e29241e888b09493111480a8c8d060910d649381c5128a10d450b844d08920b5c14f83051c26257c50b895900fa251c1ea895d18da1bac7a28956942f103c4af807d128d10d649381c5086a113c17f88b0886b249c0e288a9149200442b68065142e0fec21a895f17263d3250bc927038a285a524c927038a105c2248a17889a0a7c458cc2312a103be0b680ef002e08aa454c2f91dc52136316874903b2197a3dac77710990fb61f687b4914f038c69b48a58036229a00ec0e306de))) (q (ReplayFast.packedGroup 6 0x248441d88510d86193416680a315aa3e7a374c3a7013a027c51588f707ca0fb448f44c98132027c26446e78be2273a322cd7505cd18be50a8f771a25184e72586068c1306f430d85bd8e0e3d322c5c379142d05d608a81750231032645d80c885f70bec03a453d8c522822284cdbf139914167a187488253049409485ad00a1132e50b847380ca306222ac62113a5096e333830106e2096a206c02b120d0fb6353872287bf026c04f8903077b17a430543a58926169c2cc434588ae33da16ec36f01d90afe2e38c2318aa09cc2dd84f9157e0e9214dc04f1821073618f873e82bb03c4004863f03d20a6c0e6815d184a277214dca0f0c7e07a431e8009083e27dc49188e3053601842808509198a33c430687231ce605e415880810fd60b9c66c8f3d12f10a6e31e863f01e2248c44e88e3053607bc0fb87951a9227341ef8ca70b1d0a6e31f81e901e200240e6c97902b30f9479d40f1839a280435480f105361aa4500869305b903c64fb89bb141e157400486a9142a0afc23584cb14021abc3568693083e248c44e8a7d16d218340bc81590f161f240d880430222257c2c989cd13d62be407842bf94021a4c29e89ea819300ac564400980121aa40648009141e28543538a010d2626ec15f82dd93d600ac326846b1e110afe50a86a714020a6e3498ac9005627aa064c009134e283c14d8a01057e1a4c16e8979152a285435786ad13ee269c491889d11c6083c4af80c910090b765858a14857f002450a89a70c260a6c5008a0f09762a7c4f5802b197e0a6c50089f7141e12ec54f820f13d600ac5a082d7009e0db412d429b839a002600489ea82fb189c098c3110e910026098800913221ddc50787b51a7a172c5008a09139a3d940be873f0c862ae2125c5550dce19120bec4750d2a188c31f81e9134e248c44e88e3017e162c55c831106260cf419d877d074e0d4c1b68c8f02fa20cc304413180121ddc4bc8f8914263ed4080815d045a26444d383a91426283c44e88e30b122c6419581e9018e04c4500829b012e28243718ea10d36329c392409794d6025c63184df04950a6e50081e90c5a073c51d865d14122d74370809718c62874125c66915fd05f616e87e107fa1ba413082be8263269c4c88a13199a2c645078923113a238c35583448063092c46e40098eee002450485bd13d500264fb877714260024500859513d5002633a89a7141e18cc004897907b60fb43ad852300ea0a9468a829b1bae00c46f383a306a6172c1fd8b2501da05f41bd8c8e8013188c34a8923113a238c1ac8b250c7e04c4004417d8f3e331a004c6230702248c44e88e30e9200242c0815d998e27aa004c359164a188c3a484570d2a18fc0f781f719b21e2400487e50fd6205c0ae8455077a32d40d6847f08620b74594415d9ac214145f3413183de07dc311869507020c3c190831d026211546b084730a0a1ba43c48d8b0d0504c63118695070206b4216843102ba0fec16e813102fa0e94206825d101a18bc33f853101011156311879d0f321f943c0845508ce2f9e34186e904c92f160ac815b02312d1e00d84fc96431a8c5a34af9841a39b2578c56f15b71244271488796ae11ac302888719d1028e49086c3059a193443d84910912024c05184fc957f202420d80108eaf039c3ab4a9581e227aa545c1bd0bc113f6345868f0a8a13f2544c39d083610640084a2181ee03d45104a3f947e279208dc11b0c8128fe37289e2921f11d4320479f921e1e7c4bc490f8e22107c2e2889f0eee2be447ec0bf11eb2d444ee479f8d2a188c49188e3077a18fc676879e90a70f146b68db28ef3275c4f287790b8227c23c3c41500220e5c11486dc8dfb100c37e87608eaf0cec1088a9506711c4e2f489a68daf12a44c946798b923eba28bca3f15aa172c3ab82110a2e194a033c0730dae019a253c6ef11f911c623d84a9171a1314389863c886b24d406689be870b1d2c1c28cba81d703ac2cc43858e9608c426642f586f62b6a118c74b04620bd45448c2b0cf20e142ba80b9186e3c2c349874b094e10d40248853180e1e1c2028e250ec210bc370847090a702e473d8c36894f19e41c280b9186e214c1b284a7164119e605c8c3708b2313c57a8679119310145fb4853845a3c2c60388c9017230dc22c8853189e30ac3888c151cf639ac51e88f50fd2389463e48c9817230dc7858c0708b2313c20286799cf623d2253c2f5151202e461b8c2b06a60d645f3830980960c242ba85ad167a138c23180d90c9204aa15dc65f0576196a1f8c40518650bd63a580b9186e3c2c4298bf107e23b0c57484cd0cf22ff451686b31cf62982169c36f1b9502e63a58cbb121e129c29b82f516420b4c3a580b9070a2a2462784cd0cf234c42f788f517f235dc3a88be718ea056c8018b9f157d129e4878f0b05a61d2c05c838515123b0c20f8c4f0cb6129c26688c91a6217bc3b0869d11ea244c545490f85a61d2c5448f0b099a2ff4169874b01720e145448ba3099a23247858ec310a630fc1698a8915e21d8a17acf0b05a61d2c05c838515123b0c429890f178a133417a8ba30ec630fc578c18117862fc217ac2d30e9602e41c28a89121e1334698869d178a244c7858ec3083e214c61586930bde0bd461f802b035635dc3a8860d02b6153c60d86e10e760c0421a804915e1306e7618ad70ec1) (q (ReplayFast.packedGroup 6 0x16541ef48e388f6297c31e82910f2d234e2a183de80a73a74223403580a6311a018c053006a00c2022c03500a60112465c03500a62882463c0531641230e01a80531be914be01a80530a5d22fe029803517b1129e01a8053094d1d9601a80530ec90b6e029803505b522f60298035178122ee01a805315ad2286029803514c1224e01a80531739038602980e0843300d410c422580a6089242dc03500a62d2a42cc053006a346a091c03500a6048a267c03500a6133a428c053006a298a41dc03500a6374a009c0530025165e01a80530b2d1e5e0298796906700d40298d44905f014c6be482380a634fa402c03511790536029814c8fdf00d463547ed80a632723eec03500a62eba38cc03500a61c6221fc035087d0cbe0298035065d0f2602983c88933014c01a84988f9b00d458e470b806a1c2a0f9c03500a607ca3dac053006a3bca179c053006a0bca1c7c053006a0e3a37dc03500a61bea3d2c0531d151e8602987dc8f3f00d4417479d80a6216a3cdc053006a34ea3ccc035164d00be01a8053005d076e029803503b5054e01a8152826b014c09a479580a6208a3c6c03519a91e2e01a8ca68243014c01a81208f1300d40298cdc8f03014c01a8cf28efb00d40298d468ef700d402987ee8e27014c01a8c728dd300d40298d208a7700d429d46d3806a014c66846b5806a313233cc0351659177e01a877c8b7b00d43c04595806a1dea2abc03500a6287a2a6c03500a61e922a1c053006a1e82278c03500a61e32264c03500a61e6a040c03500a60202263c0530f151216029879c80c7014c031440d80a61e621f6c05314790f7e0298794874b014c2a1425192aa12f44ac424193361c4c4cb42318b5a337a0aeca010c4205720fcc98119d225fa095c0d90671046616084c6819300d40ff8ba315f902763af89ea8137276c5a889ca806b00d44614099841e3114333820f07c6224a01cc6cf181500d646380350072238c04c88cb0bd2169204cc0350072170475688be80f709e41398143027613c403a405380a6246a03cc30106fa23a203bc3d50a9a1d6a02bc13d00e9014e3da805311ee04ac477809d14560ea44798833123e33fc79140539206014c128890a80a7014c09588ef013a026404d805711ce07e408c80bf019a0e9447f40579206014c06488eb00aa23ec25484c880ab07141b885ad0cd2012c6098b3f15e205bc03a40539246343c4858053025623bc20788f316fe247c3b683fb019223ac1b88a7b122e0c0402a86d3149a28bc60e4055819223ac0a781f880a7015402b807700f201ec02988cf019223ac1b8812b11de090448f83ed04621dbc48b4241825623bc04e879f019223ac04c809b038e239c08c80cd148223fa118c05500ae01dc03c807b00a6233c06488eb07da2dfc48b88f30602111c22683a71d3a06f43a785730d2616f4118412b819223ac1b6824102563c8a120c2411e4509462ef85e91245090603d807900ee015c029805504a20904467425191ce0324475809d0132026c32380bf0231090647380c911d60db404e80990136046405f8339013a0324475836d074e1ba448b840d0f11027e1b68b70813b248c04e83df121502761a9809d013e0944473835f06ca23bc47b8241081a1c8448b440d84820324475840d1246247c24280b98ede0c043b083fb15c61bb422381bd074e1c1c3a780b90997199c56344858ede03244758923081a247c18082410ec20fec37684470ae60e9c566873c848303244758241122e1b8457781f8881b05641dec20b110509463da8353025623bc1ac88f7019223ac180876f038e105420684ca825703244758117025602fc4818b5111fd09063758922825723fc06488eb120601ec03c807700ae014c02a8647119e09040958b30848323fc12888fa8257082c10085ad0096155c095807501e619242b7848509b6127c756411798e2082c6e440c99206248c04d809f01920ef448540c980ee01e402a807b00a6015c4918903022e234c79988fb123603241b388e706c623dc491824117a2245c2f28a36822f246c064836711ce0d8c47b8069123e071412089170ede0d4c08b83fb16c21122120ccfb1245045e491879f123603241b388e706c623dc491876f03f21d8c2f287ec8193240c06488f70f6a165448f892314560ebc479883311de045c04d809d085e1d741fd86f512260264120865919d223fc33c890681931ad4473891b1a1207a440280bf1cb2248c48d81170d6a239c483880503f21bd4489822d11de347406680c911fd1ad648189230f6a1ad43b185e50136027421788f70bd21f3448546b5813a026449187b50b2a247c12081170cb2086c68481e907f61d7435a88f712060dcc5c08350822f248c3da8595123e34240f4875f0bca240c5a2890b022e239c35a88f70f9b1dbc3f681f88d6b28ac41983a71d1a23ba08bc05500ae246c49187b50b2a247c481880b0ebe027404c8241043a342438888a1013621644028117015616743bd865b03ba1f3441f86210d6a07f4193874e8f6b248c3cfccfb122d16562ca88ef0f3e026468481e901360cdc19e836f017e1ed22cac22d0136027c18b8d1d0b2a1da47874595924608b441d890b006623cc2ca8906907717144834833877e28aa402c09901360d9c08c47b58232239a3cfc3a707ca1e2651588f687db027404f83ec8e4b) (ReplayFast.packedGroup 6 0x16444f2846b184e23e44f144c781ca0624173835313ce131c49a836513320f3c2078b7b13ca1dbc54344c781ca06241738353139e131c4cc83939002279418483931359131e072818905ce00fc0e283cf135a0c5423d8b8313c90b9e4f3895106ce0d8c49a8ae1133106265b080e513ce06244a88367126a0d4c138c33905a618420c4c0e503122784107827083131d3435386b10d66277c0c489bf01ca0d4c4408751074e0b9c31a847b13d634c460386811456314445042e78b1a164c05f88af195506263bf89ad01ca08b44ef89e7110206244f284c7126a0d9431b8999130602346bb8d710a0212143f582e713c2245c5da89e285cf15743538cbd16820ac417344c781ca0d4c4898dcb13c20e9c3aa418981ca279c1a9818913320d9462189348313062420f80e506da27843bf89ad06a6188459b822d062e220408290031b960da44c183a70ff635dc3a786b3098d06261a980e506da27844f58b2913060f3c2079023145206240e4477f81ca279c3bf893506ca266404f89e1158e27944f58b2913060f3c207839f02be408a594c9df11022c9e6bb8da71643384458ec621180e2282563c0e5013e2c823bfc03f05eb16ac17a463781ca0d4c4f38365133229e43d589e103d22aa2072c9e712d60d641ae835f12a224d43bf8637133225ac58e85ab01ca159456389e50a3619a4590cb7b13c1146e2d580e50aca146a563c5ab0cd62b1a2b2c1b90ac92c764ef89ad16fe273c4f58c57154e2bd45e181ff023918de4f3835f126a0d744a883591332273c5bf8983081e071c4f28637135a12a44f58aa10dd62dd43b08ae90cc217cc31682b9123518de4f3835913320d744a8835f126a1dfc5bf8983081e071c4f285a900aa18dc4f08aff8d4e0c8e31f83230e9d2bf615c8660942f2dfc4c148398602285a3bfc9bf139e1d441928b508d3b0c5c585821313320c043b78b490bc2306400846378c422784318c6691991140e0678da882af05844f540ad87520c2c1c089e706b2107c4f58161171e3294555842d0856389445e82b10f5a132441c80ad0bea0cac0908f8b035a06bc69440ad8a06279c1ac898306160ea4195841f13d605842f9842b085a3e2c0ab8799015a1dfa281c983194a27aa0fec74f052222041ef88210afa07f457e869d0c6e16443a481d3015e140c2ca41fd852212143e9803503fa074c3188b4c95fb22043a782910c76121401a87d303fa074c6ae431f97f222044e783491db22e945a8840d063e1d241a2862d0b7920064e78801069231844408dd107be27ac3d18a2d052a150a400ce090ea9061e0c38bb68797131c01a88010e9a0f2a57ccaa3174a234a439c37d01ae049242cc90d13951f26347868b0f7a1514439467f8d022bd445d40c98d02032233cc0811da519563108abd0576246a298cba30c0a1d343a886790a161e92099c1331af5000600280010a8d146632380bf0f9112fe37589ea82eb22044df89e7019a2e7c4f0835f0e861d1c2bf85810a322fd419683c502ea279457c8477097e21643338950897f07a4440846b08ee195420680630d261aec2de882913c6074433f86830a6228c20bac9bf019a279c1af8747065a14641e28bf50b0215fc3a188811af22be41f6840d0b7a073c32f865d097e05d42534af9937e03343e4c24d0b2110c672982df0782100c3e4843095c70d9c63b4ae1838a0dbc1e7840f08921dbc5244ad79b4e1d7c37f87130ec52b465bf896a959b02043f54ac7833234b40084abf86d615cc2b684150dd9291e523888290ff0c0443f472b888a1cac2244a9f9cd638f452e4a958ede199c1808c6f1bdd2a2e5e8895694fb083468f4a6392e2033449d42e38b7a2092168c2e305a129860dd80ff0259151e2a38480947b0ee4389414382860e7a3e4c7c9036528ae55985431cb51f2626487c89443157c031883084570784115446588ca193245bc6cf116d180e301843091cf1f7c2ab48a7818e033c473468d924a1a3208ec18111750396072837d02390bd6025837b114e0bd250fc4850fd5187e3dc854c832306240c8812c8a37012c1ba8199002208a412b8075091e146c271456581fe286a0ccc04b06ea066403a80a1090e095c1138649172d095e12b829d04b10666247856509c5063e62981990bfa063c09645a186ea304a08fc9bf139e093407985750b5a047c4f085a30cca127c26c823388d6163208fc24d139e03cc4df88811d5a127c11985a10bca28dc4cc811f0ed227ac4f48dd1145a39ec450411f8aea16b430f811f149e11ac76c43098cd60c221c1c9e913d626fc1c189ad08f63b621c1c999038a26fc56889cf049a179414a8b1b1be61d8c0ff8751070622ea50ecf4d0ada15cc5458010924701cc17f8273168e3dba378c6f10aad247e62d891ba03e153248bc197092a0232422c81d0a99151e03188168337066c2a346b9890a211435c452d8d2a2672100c2010a59244e073837b041e0cea47fc49511fd0db6333836d0ca1072e0e58f3c8dbb089c36e48db91b625e2485c96b1bce260a483c6eb1aea1c72481c09306e210545704039841e0db401c8dd691ff1b3c32a48fb870a1d321fcc1471b7a0e7c0b883f891ef3a1c50046ef8dde2ec2095c2a3040a0dbc09548f38d4a1a8c1ef48ef8412365a407d00301ce203c71a48eb956e1a2a474c5bd0a99135628f84d491cf)))) (q (q (ReplayFast.packedGroup 6 0x1a9c08a82a70d5a1abc01d80b912d618545b081751b9209cc1a683a10a8a21ec0754019817225ac01d807b13ca05544f4874d0d2e278c35389e1022a0a9c35686af013a0abc5b081751b92175c2e98273069a0e8427e854510f600642bb8ccb011e06f475885e082eb24d444089bf086a163c2bf81750b262fe42a342af817200ec03d89e502aa27a43a6869713c61a9c4f08115054e02740e28b6108961124163837d1c263ac41a6854510f6332a153c3fb14f505563b6809d11060f9c3ad409d8d261d344f4807b13ca00ec37080b912d6107c04e81c3111e2a344f189e1056e2d4c6cf88670e3a39cc0c282af159a191204ec6930e9a27a43b6807b13ca176c441888f054e278c1fd8d9e80f701ec0aa809d13d105562ed8a4c813b395c03dc15513d201ec4d6814f0aea1dbc05c896b16fe260c04e83151b920bfc1e8874d0e8219944918384813b01ec4d6803b0dc228dc2f2809c862b26fc49a824d1619055603d89ad029e25442ba876f0baa220c4df83e705fe1d0433289e1017225ac0fa89e706ba05545868be3126901ee03d89e10c4200ec3708ae9139d0bee18084ca80f701ec4f1803b0dc22bac4e742ad830a03f615c834680f718cc3b78711007602e44b5841f110219d41f4870713d206f45bf898308261d441d383c7078a0f2c2258bcf0a021c9c17f869d0c9d00ee05c896b007603f44f282fb13d20c54156851913c61aec5bf8983179e0e7403d86888a4315d433287368a3300ec07e89e5062a0ab454a895105f627a405c896b083e2dfc4f584ed950618a4603873517a2061445d42ad85f627a447d80b912d60bec4f4803b01fa27944f084ed16fe260c18a876f0a320e74290827704e615b42b982ac8a431cdc39e83010ce1146617d8e5713d113b618a80fd13ca0bec4f4803b017225ac577895116fe336c4c189e31cae2f3c1ce8ebf07c3015c3444315874e0bec3a889e885f700ec07e89e51a4a1dbc52382fb149a1cb45f642fb8ede29443998fd681fb0c544f182fb13d202e44b580fd12a222e415b89e081fb0dc417d89e90076176407e431585f601a44f442fb87c200ec05c8ad113062c0c3a686930d121a2c3a883a700f70e7c02bc27704e601ec00884ed1466015a156c075002204ec75f40fd8eda28bc290844703860bea01dc03b13d202e456880fc80770ab401d8a4713c900ee4f583fb1a4a1db401d42ad93d60fec15684148117104404542ad8eda15b42b389e5145e00ee6cf803b13c50456568898281fb103c4c140b993d603f44f2876f055a2afc08a830101723d3428c8611062a0fec0e1873514fe278a328c043095218de2cb870111161d8208ac115055918461808377088d02e61bb80b88a330e9c755874f0ae61a4c7a644c78d620fb207ec2ad13d6220425e8a7b0dd627843af818501fa260c373839287c32c1c4f140fd855a0f3c53c8e2315c203f416bc0ed1d7d0ab64f4815913d222e43b6806914ce0a9436f41c98a660d1a0c5c8810a62277a08ac0fd049a2d8407e89bf16f2163a07ec0fd126a2d8479640fd86d6312c4a8818b135a07240f480fd1d56072c03a8e2313c22adc1528205017e045404440fd93ce039407e89df12a2062c4d68043039207a411f838313d631241568105110214043a882d7062e107c1d3828b03120f241f685251c22155a1c1cbc50ea107261b58b61066d062e07e836b03160cdc79e83a7091e1d3c349836b0f56260c6bb8f3d0a0222044f58c570ca62b5c4f0418b83162d84711418b83d203f44ef833303163d24104850113c227ac72f89e303920fec173caa7139d07264f58881179e260c6bb8c5715ad062e199810501fa0dac62580890316072c10888ab039210540c48eb11d5e023c6508350839312cc552418b890e07a407e810513c2085472f829d13c606242598bd683130dac20a84450392062c047822b06a103f61b58c4b12a2047c6e58e23066e24d402680bf03d2174c7a481cb00ea022436589e1156e0a740c48115135a121c5bd89e5157e3d3452780fd0dd904564f3836b01ca010c7598e5f043604544f1418993ce0dac07285a71cbe26b44f180431d66086c08ac11501e60d4420a84f70d1d047e1f08dc881cb1d2c4f3835301ca062408f89bf032e2664173895106ce24d42d4880e85cf1d3417389e501ca062408f89bf032e2664353869713c2245c4f142e781ca062408f89bf032e26641a989e70ede27ac173893506ce254455f830106da02344f080b91d061cf435f89e28677174c04642e78ba63aac796419793ce0d8c1b28951022e24d208fc58901ca0d4c4f3833b0706278408f836712a2083c19b8099074e27945f7851913c611ac0cb411f926a162412689cf023e26b41738983110227ac14a8c0518822c6c397854307be0edc3a8411f83120cec1c189e105ce260c2c48353110201544e7824d13d60a5458d811f13ca0e4e62d8543105d047e0e28589023e2d8c09443838676062407289e707060d9c5bd89e5157e27ac4a8830103121dbc07283530172395c39e40b98dc202e21c1c33b0e9616240c4893507062dec4f24383883e1dbc1c1433b8e960b9c2c4818901ca0d4c4f3899906c60d944a88935139e093419d839313c10cee1078647027e02fc658865285cf16240c480e506a60b9c26389e1041e0cec05f809f139e09344d686510cce) (q (ReplayFast.packedGroup 6 0x2cec0ee87350e5e3844116877d1236075c25187f1163d03ae01789e9000a27ac62b8b7514822792017c03b12d6285c002803b12d6277c440807b13d62fe457a802f13c238a46d588a107da17bc712882d0ec6060430585611786273a072c2b91175018634489250e7500be002807b13ca03944df8061135a27ac4ef8af50702107c4e7802f18ae2d145e182bd023901864f580050cca124c641806113c5039609c803b12d603942c488810ea20f1407541398e9a143476c40eb849a1d242c7862d0c56229a072c1cd0ea102b62ad8d4c80f700144ef84bf139e2d144f5403b807627a418b841f000a27ac62b818a807727ac03d89e3007627940028c5716e902ae05585de80f727ac002806193be40c44e7403b87ca1b22017c00505ce277a00ccda71141005e65a80cf0e7d0016056896b007627a400280e513c1001600b80051d26273a00bc07b000a273c00c899900c203ac4f080ad007627a400b86011102382c4418b5716a20a0423a83ed081a1f1c3d8813912a20b9421785ff018604440178242827300ec4f480ad12d6161c441407b80322664030807b13062bcc4f540eb815a25ac01d89e901cb27ac00b8005139e01846cf89e311062d5c2358cd6815b00ec4f480e513c2176405640e5803226644f38359000a01844e7834911021aac6d188be81ab11f45f940ad8032266403080ad130600ec4f48e99002e27ac6cf89e30d86176c441817504e6315427b8a888077018400b80e50032266400289cf170a27ac51687a302a9005e00c806100761c4400b877281a706040c28b5a802f001400c899900c2273c01d83fb0e22162444089eb080610140b080d312d6176c441861d0c2a2d4467682811b7a3aa405f8503086a005c51f8a5514360a544a88d650da5034e00c89eb02c200144e783fb11062d4405f8aae8077006401d807b02ad00ee00c899901aa27a4069888307ba0fac01d40d381aa27a444183fb00c21c4400c89eb02c20e7475480d304ba278c51f8a5313c1035600c8999139e1d441d383c307820ebc1df8421130625ac002806107f62d5c5838b5113c602fc5e7839f073a015c3a6846b00c2220434986a70d5a27841f6840d102a193432986891e5e07a43708951047a1c8412182b902a6130c09c406180c227aa04ec405068d018604e89e300c2006400289991102273c14a8a2d11260f046b4409d8032279404e89e10d7601844cc80d515da2c2c4b540d593ca018400c8999000a39ec04e89e10d760394300888112a211644e7834916162e9414a8a2d15f210c41e082df1a4619440fe89ad048619940888cb10c9902760308019000a26644408e7b139e27ac6e88295145a2282030c9e913ca006404e8998800b26fc030800513d5018600c899913ce0d64075400581aa1bac3af876101aa1bac1418005135a359400c8999080a100c388822d0ce626fc03089e10c0222046448b590aa615640a98693068e204c57484a910161d0c3a285df0906193c5c480ab194607a449a832d032e25aa141c0d50032266453d8405003226643d18005135a273c117c6eb154212a457486610c5a246a0d9c4a902f3150c72e82f281ab00644cc89e500c227840bc895106da03544b54179803226644df85d513d239ec0bc41978b520dbc3ab4179800a26b44f2817912d6018400c8999137e180444087510e9a0e9c1e082d3126a010c0cb840d00c62054418886b17f5065e2858d8c82f300644cc80d5815a260c67f8b0b13d101860308b6100c200144d6801913321d4425e80e51a6218845fe8e291ba226fc44083c3077e2284206848512d6101471287b10fd60b4c217893505d2010c06a406180c2260c4f48005135a33fc4f28ac5139d018600289ad003226644df8601110202b44b58197045e01841d785d513d101862008aab194a2e3c216842b02f21e64158854311861fc43e287e703660a9c03083df1c7a39ac1418ea30c7d0186158806108f20ba459287170e2a2df428784a109d10a9e55582e50ca108be00c8999015a25ac4df8197080200141d6842d033e06a449a85a906de045c0288b76813b33fc4c180ad013900164df8005045e27944f08cfd097a27aa117c9bf045e1a4c15386d90e9a27a2153cdc9137d08be6e48493003226644f3822f12a20d8c32985a7003226640f4821112d617546a889e9017e2a6a117c66914f900164df800513c219942498c8313c615d42d384d9093e07744f54005937e17544f48751003226fc2ea89e90c420a9c25d899911020e9c1d783c307820efc4c1896b0e9a1a4c35883df00c6205c117864108fe001400387a9068908be16989350baa27a400c80e50c42169c4cc888103d2311419e8951009a03a41578a4f093e27ac32f82bb180e08bc267840517990abe243848f02e90a9e31988fa82ab273c44083491cf62be208acb0b133103ae0cb896a81730dbc54e80ed1c8d0276597896a80f700644cc89e706a603941b1835913d225444b583db077a0cda01dc96b015a260a00cc9eb017201ec0aa89e913ca1d3435389e1022a0a9c04e801901d61ab41578e9d00f6279401d86e114f61d7c3a8807b017225ac0c281c500761b84440837314921e744e780550572320433042af82aa27a43a6807b13ca1abc15789bf017225ac3a88ced063d0abe0398dc882eb317427e40eb817201ec4f2869713c6) (ReplayFast.packedGroup 6 0xd7c4968085132e08a42d6804b06a63ed4015835101e63ab44ca8631011f175452b402b858a00ac12c408582960d644cb808f02960d6404289931b06024437f89a68123023c0a58359010a264c1af84a917862c3c3a1858505763ed45e98822811f052c1ac8240810b0214015c02b0009021662c814b06b20d7c4968353031a08a404280f301fe2424120818f032102160a5835904820644042814b18b215ac1ac835f125a265c025824106a6024468385ab132a33a424f80fa810b063462c8229010a052c1ac8241011e06467f389a6811f052c1ac8997011e0f0c5bf8191083625ea0c8c3c316fe25ec1fc8004831b052c1ac8c5906be24b44cb8353031a34b40c88351036e0044047841b07862dfc4bd41b782960d641af892d06a631640c8804b0122341c2d5899504ae265c4cd8fb50f3e26940cfc89f000906460c68d2d01e603fc484818f8ad609044cb8b5b063e16ac4ca418d8096095c12c8241132e0c1c6ca809316da03cc5ad85a5132a127c2d585788297258c1b289291abe06340a58964831b25a40c6896d06a6357c5e180f306a20fec5538978831b357c10d818d201a25920c6c96306ca24a46af814b829625cc5ba8fb481af16fc002408f86b20d7c4968241133605cc0478c5906a63ed405a8993031a16ac4ca857d01ae2674310800518d225ec81883dd133d02d62548d81016a1bfc380861e81af1624333899b2062267c45b86671242080c64180ff1a8206dc06b85af02de295206bc48901ae2f6a0c6c66b1a5a012c1e5899b132e063c120831f0a9e15ac3058011033e03fc0c6819103390c7e025866b063e1384048849f1702341a1e5c66b1a5a012c5308575167a1da41f08010829731643358d2d00960d4c0a583cd079629842ba8b3d0ed234e41f0c5490e6e324466186bd0dbd0f2e1a98c5902960f347da804b0cd625b46aa8969079640c44b886bd110e259c1f0831f09c6024438284871a0e097c32443e18a9e215a1e6c9790b5a357c1e68bd112e10f3662c866b1a5a0f3400283dd8d7a307c008841b1ecd0f362d683cb9abe236a0a5cfb512c60f0c0a5896d078f108c4b4414b98b219ac02583530aea052c66182bf984600120a5c6e112c60f1c7da87610ebe2e3c1fd85e512c200140a58707057e24721e3c00507863c1c4b8896306ca24a462c83531f6a1a1c4b483c707962bac4b243cb8056012c59e85750b5a12e42a48cc318450f1e4b4903112d90f166b584930b562f8456543c392ee28441ac89a4876b01d406e8f95076a08521dfcfa700090ef64f98a11142622544ec8fcb1aae2a444c680050ea20f041de850107be31ec46481ff0a850ef620f837f174e3eba1a4c02715ba21e21a0c02f17310c7e3358d18862b19ac02585ad09710b9e1f0868a858f1c0c278884a856f0d944a142af93b63c4c2cf42a78b1a163c065883a851716ac664428392f62584585898e84e30f6c28b41e38b9600120efcd3d000905860f18d7282af239c13241498b9a001208ac149000903ae0d384050859015e1ac8dfa805f0fb43c2400581d625ac00289e9005e045201dc6bb0d1635ac34489251db500164f3802f133203ac4b5835902c227ac00289df11922bd422c85570fbe015c310803b0cea055c138830d03de077c742826884e327ac017899901d625ac0ab8881000a277c464845900ae188455e89cf047b1e54187834082af00ec33a89e700ae00144ef802f133227ac075896b1192116457a854d0f721d2c44081570ebe2dd432c823d1236273c126c79b016908f63108359061a07bc0608e851aae19040fec50d0fd900ee02b800513be00bc4cc89eb01d625ac464845915ea155c3ef816113c62f444338b3b1b7600ea02bc00513c2315c02b40678446075c0038b1e80af03ac0b0898313d61d8c3af8bd116ea0fec37089e313ca2e8435e868b1bb6015c1cf8e990a263024333806681d700bc4cc800513be07f449a81af13ce0d944f58881047a100c07589e91a460916122860681d727ac11e83fb062e05844c1890b153a055c3af86e117a21bac4f189e5174203aa11ec00513be00bc4cc89eb119207f449a81610ec61d84555824d047a27a2126c02f133200144ef81af13ce0d944f588810ea20f0421782b1048b1ed4748874c847b00bc4cc800513be06bc4f38365062e1d2c217842d056222f414587e70ffe20ac1e6805f02b6183438b8e7d0ac107f60fe89e9005e26644f5800513be108c4e741fd86de05844c183db04e105864f58005005e05844cc418b98060074122417586de300c00e884e82c3315c6524157800a315a0aac7430c71054e41d858c8273069c069842c823b341430980470852090a03dc30f0b7901de1d386890d1609e402b8ebe8077278c31489eb000a277c2f689e30dea1d8444d868503ba2a5c15c845b09ca1fc409a402f807600bc4f4807b0ed601dc207803a81d7015c6ed40a38cba198431584b0806311ec3108a5f03ee07bc018403b81462784310803b12d6260c18580eb049a1d2203dc07b13c9028e01789e9007625ac4c1830b000a277c4f58151023a26b433480a313c61bd431487490cb62f443978e1115ea211422e411d807600144c18151045a27ac075802f13d2107c4ef84bb023a278c46a86670e5e384457a89e501021bac2ae87eb19f1047600289df0c5227ac0a88bfd0dea))) (q (ReplayFast.packedGroup 6 0x155c2a183ed044a0352273c85d0f462a84230c5570fe21534310857d1b461d2411e807b08ea118431e850709cd1b9e2be87611636039236fc80b10ba15f414a87a30aae153403d87490c5a33b42ef46d983b2088a36bc3a90ec604845c746d188ea23a2364cbc902ad12fe25f89d68d8f2e2c55c81d302ad1b063a488ad14bd11c63108470815715f46ac8b5b0fc605f405546ad8a861c64112871c8d57288439046a38c02230a34ec2111a95055e5a98d9f0dca39cc0c2815680f70c3403d469783de1902343c49f0ca919c615c88f68ca319444cd45d98bb2051c383449b80560d9424d419d88360672336c3590055055e0ab8a528cb30c4c2ef465193ee10044c2464b83a60092322c99f0c73266c81889968c3f100430ecfb91e9506860d08a0e8c3726141c48b8e8c2b3294670875e8c2339c44c0460d84821d8c4d3460986c6254c4a78fed128d17fe4d3836312bd17ee0c28b108bf32674265863c8037006c04984eb04f917861f482bf1d560bfc3608609089d176e1e6868e8bb305042ea8bad022917561ee86888ba30f347b845cf904e0d36139834d011610d47ec45cd9ac2164a2e5c1c50b92022c15f83d1072d17261f08479057d171e03f85f48b8b1bcc37845c38d12326c1e6807485c70b8c51845c1959606fc1e9872a82df16b40b78c128b0317bc2f6875d0e423eb46ba8acd00b912c6375865b0e922dd42bf857d0b0214cc2f784b08b7f0c5c1ae807c8b7725cc6af8b748b7316941af8943127a3df449b45a593b20d7c49945798cd20a2a2b8c6e3141d1386045839e889712b42ca42dd9912088a08fc11f09721484508411f89c20fac502811f08960b72292c36f178d112e50886a30d4a284c29289a3112a143a098c131087d0b7622585710a42284408f89a309c20fa415f8b0b0ea22a444ba83a7131a08444328fb3066e0b746de457189c20fac65d452187d61382225c3e709c1047e27083eb023e13843498521136e281431489d9089615c43708ae88ae31dbc3db82be88971dbc2b9856d0c36105422582ff0ac30fe403a4521997613843b786930aea1994290874105f21c3c34983f90ac1159e0a7804f05ee30822b0c76f18320bfc1f480748ab32ba44db411f940a18a44ec811f0afa156208fc4e11392047c4e48567131a13844ba85d50ac1159e27085d31d3915865bf8a108ab313842ac897507d23aaa2acc4e118d226342a9c3e91d39151e210841300210bee3b782fa81770fa41fc80bb0ede30643a0808b1fad15164558bd50e611506131864a8a73110403a452d8912021c28cc1bf10e513fe3338baa88cb199c23281410c9a147c17744658cce035c220842908ca13fc33680750a720bf436844639a9e193c3298147022a10d433484631f42004228bc14100e9055e15a81568a27123432645038a02140c44d450f83e61cd2138c27107b60ce419b80ed0595140e12e8e99073913f63ad84291d3113ee2b88ada89f310a403a42cb87460b2c0b044f791922aac2ab44f38852062a22dc5570fe2188c5258b1f08b60772277c75b085228ba274d031140913865918a1289b3030c013420182120802267c75910dd132e4d0852d133d130e4eb89d50d2e276a25fc9d50d2a274a25cca050d2e282a258c4b11036207c2ef890109e1128e31487e11dc9128631486f714e9123e2eb8acb1ad5120e18b835f01f62dfc4a042338a5238341a3408f8e3a142c390402b932e021462c896306be24b40158233132619ac02585ad0aea12e44d3892d08a615042a483e7132a15f449685ad011e07742d1899f01e6286c0e08af6846702144b18d0d06be00ac62c892d011e1c4430089a704661d0c60382bb02f20c6e2f98bd3178508ce5878b89094a060c73181788007197c15d891b0006208a047c49f08a61b5c4cb402b8056264c04784a9132d023e4b18d0d0056264c4d0899704662c3c5c4808f0be2269a047c183011e2ba4330862d12360ae43b089a684671d0c32d808f8dd6269a015c96306be24b462c808506a6023c01589970b5a012c5308011063611ac2418233092626547568b390b21120e3a1874705da124c119431b8ad2138c3348233934e267456189a0811f02144b1835f125a16b462c89a1093e265c11984830636319404744838b362dd44d3431b8466124c4ce846b0c42258c32083190e9108ce62c808512c60d7c496849f132e16b44ca857d063618844ce823318c90c6e1768963132e26542be831a811f023c4d342ed932e2d344ca42db85c20b6a070c5e901c1017632282ec80b7017402d43778bd2235a173c40f06ed097e12f82e688f301bc62a40058b920012220c5d1000910d62dd8004886316e40024141828200120a3c147000910ae27780048853173c00244218bf60012209c5f900090fe62e3800487d7171400243e98b8600121f3c5c100090f8627c800487bb13ec00243cd89e60012070c6eb0fb9016e02d80e087972e544c6437786e6292218fc3b7147906662d5819886130dc43c3430786b21aaa177c6671a810b161bc880e8047008c45340398cca00e2118c23109b1016602c88ca84af0dbc1844027804e20ea012c0250f2d08a60398cac8407009c3f7418b86de062a0dbc669167d06461bb8440831f19ac696418d80e60bba0a5c6c71b5903ee394898c81233a94502407d80fa256a015cc5912c6) (q (ReplayFast.packedGroup 6 0x312083c1ad075a10b2062c0250fda297205cc6210f161f3441f8a5d0c8211f435b40978c422bd45e487490f1a155a007c52107d6003c5048e6707020fac00789ef03c627144cf8a09111a00cc04b89d50bd202e44b88ce91aae12bc25684a91366237c48a81230aae15344ab87df00f60d5413481eb0f1102e62148b5f0a4a24ea007c6290172031404b803303c6190c4ee81071322003c1cd8224801f0fac4fb89a7113a257c5a6831306222a0c00789150f2a33a2007c5eb0bce092c2d188230a3a1b4c1d5800e820f02e406289dd07d627dc4d3889d0066025c083808512f2005c6ad813919d22d9425689bb0246257c54189150aae153403d835507da33c45ab41238cca1b345d58123032a17f421c856b0e760bf40cf41399ab6005c1c0889d0bca17ac091895f150619e45a6830d061e08f43c48ead077621dc4114107888210a45a8869d00e902e6062809700660fac05c80850c7204e45e88adf0bca357c09186f50e6a11641fd81850a06054c4e8894f0bda005c2ab854d07da07746b28793020d054e5a6830d047a077205cc3eb017210f405c83eb0273187c39a40b9812e0fac0f184410852149403a8271042202e41fd873482471b34232410787760d540f882df061e090c4628123008d03160f189cd07d61b1204bc0970a41030650283eb1221025e0f180c107d627dc5008a09134e041c04b80c512f103ae07588670c462f2414240c5939a22746ab8b2b10ce1034311864313ba33a4256807b0e91025e08380c114022824311809703c6273450089a700660d4c2ff83651286062c32189dd023633a423587b3093e19ac0258bca812f03040838a0903c6273450089a707d627dc6ab8623113a190c4ee874916b602cc04b899104c205f40d3823b02a5025e1f581e3139a33a42568b5b016627dc6ad8a0116560c5c4d38d57113a1d2c1c08097128609b44af80c50272076a04bc0f7012d0a163c58749061e009c2c883211df5041e0608107141109b61ed837b1eea0cdc071842904d908ee35087d914b9041e0f189cd14020fac4fb8623113a190c4ee87490bd6098404b80851abe2f2443388be812f078c4e683eb13ee356c4d380330e960c5c04b823b0bfe0d94083894284c3188c6ad874906260c441258ead0576195441180c5054d092e25687950b7a098437c8825163d08ee5008b2b113a17ec54f8e0b0f420f7c2518542820f0dec26740c18182041c5e8899e820f03047ff83eb0182078c01987111e160acc0838bd111be2754424857d1ab62d94630821882731e8409c421991921d2451580b30c1606bc411410797a227ba055c1ff0afa2c6c11d8ce90e9231842ab88bb06260c440558823043228ac083860a83b328ac305417188b603146dd40eb96561aaa060c0c10bde17b42f483eb048227544e986170dea196c54b873508b22e3c070c1350102116c3ef87f10fb636ec062806681830fac4f789ed0c46078c4cd84d113a217c42f9845f0cb61d2454b8735171e11640ec813508b6246c3ef80c504c9025e76e819e80670fac3bb80e109fa03041f5877701c229ac0b8800b0066078c7cc809707dd038601989fd03c6272450583eb13e6268c44a800913b23f2c070409d880a100c06a403381820fac3bb800903c602740058a6b02e203ac4cd896309fa25ec1f78033012f0a8c04b40eb87d61ddc060809d050a1b840f1800b010a1b0c5358171074e002412580eb171e13f45dc898b10da25841f7801705020a641518827012e1c341e582ab0d6a381a142c6c314d605c43458689053236ba125c885138227c4659896d0dbe274204ec0c107d61ddc00481e3013a21c44ca899b134226746c481df12c61d7c0188abb0c42055e2f785ed0ec212c415c830b11750276060867507d600240f18157010a2b6404e8387050a1e0c125896f0ebe17bc2f680170ec211641cc855b1c0d0e6646787191f5a0eec301424b83c60fac00480c10cea055c04e8387050a092c3c14285813a2b644fd89730c42271c78889d711be2d3c142438787d60024375815707d6002467781e31a6a0304042809d15b21ddc4fd83871b1e262c22084291d322eea1c3c7010dfe17bc3ae8bc91c762a7c3c4428593ae2324230409d95b227044f88cb313da25b43d1862114f6301c3af86df0139098e361868b0d1223047cf8c62849703041f587770012077c042824b198a2b7c13187671aae101420186ac84c72b7c1838d54849717b42aa842682af03041f5877703bd03061f586f101820fac3bb84fd0c21030678583eb00120b3c0f180c1132a267c4d0899d099617e4125843714a6119c2db89070cba0e040eb8285073103060f183eb00120bac56c82cf0ce2098c06089d513f217a4070cd5701c103061678b8f1e161d7c34d8ceb1dfe12fc32e80c102ad098e5c789ef13da1344161869b0d8d092e438899b19c2267c4d0899d12f6092c5298e1118b61d841c382630aae1e3455c46118012186c733861519d6184230acf110c2a262a183c3070f4623247028bc90aae1e243c68b3489fb13f42208a8c8de300246708f288ce30fac00481e3138a27044e38ceb137917ee2fd8679057a19c2133c30b0752099c58c46ed830605e2355c86707bd04861d481208a53383451040e5830a0392293c42f1d1e10b2283c5270a5233a2112c1011699023e04786aa81ab) (ReplayFast.packedGroup 6 0x51c0cf843504d609bc008811509663032018c3eb03c6003c034802102a203f4009801f1f9e3cfc4b089851256251c4be86e516a6381451c855d0bde06ac16d8720803f002c42f81ad028223045468c98801f03f41f581e30026002c20f822d059e00c425d801f0246003c434896712e225843148b75096217bc2f68311123e2a5a007c13b0616003c043835f161213d41d883b30812101c5b58a6f1c0a1e240ea84b0810f2184043893a801f0c2c4e284f5001e2dd420484070bd217b42648a971a2e246a09dc98910da25fc3148157152d048e4f789c108de26143148b7514f62d3420484070392196a018c0fd059e08b41f581e30016107c018818b09ea2dd4081c5810aba321c0c9887512ca25f418580878c5212c200fc66900160dc41ea840f10be06b40af8903072e09f404382270276040c00f40fd87d6078c0098633017203ac0a88f3f12c226144958947019a1c7c07e84bb0dd617342c98ced161a115c10140fd928e2584066886d0cea18cc3a5826312fa1b8451c855d168617340d58fad0d7103ae05c80eb0cd22484106819e81d71b0c05bc19f088210a42bb8f9f092e1a247b887bd0a9616cc06b403193de26bc53d8c270ebe06147bd84a101f900761a683e108f1004e005803113f6004c1b9816b016e0f9400e82d31406188c28240b7801600c400983eb13e202dc7e883d505ce2c5c48c40138062004c005836b02d627ec31081230e91004e1f58031127a27ec448800b083e1d2c4b9835f016e25647e8815103ea02e45018f030d3e004c3a38d9306be147407540b787d600c44f8822d016e280c4fd82cf034213d421b8af50572061422d81d7123502de018897313f6188405b812383c63d0a05bcc690172262a018c0b707d6048c005803102b202dc0f483eb171627bc7be89d4816f00c405b801d8016056451a83e5003a223c2798ab703d608143478515156107ae55b80d907ba1a3a05bc00b00620dac0ac8a3507d607ac7a883fb03c602dc2208108816f2adc36580b70f920d420f5c03100160f9413a819e835b002c2078e1880630fac0188123035a00c41f581eb02a208b41678f0b18b6384470284370a9a13c42f48a71105227540338aba83d700c41f582cf1f8e00c416781ad0016103c70c825d14a63fea0d6c03107d627b44f78389058625b40d6898508de22144e88b8b157207bc2c185850bbe2a843be8760835b002c2078e6f1c3100c61f5820707d6002c0d681e303d60544116841f15b207c45ba85e908aa35541858031096107c64b38e0518b638442a6881d0a861f9c69a8beb0ebe2b0c680845d18d107ae0f181ad0172002c20f896112fe21b401886211576055e37581570ebd077e7dc8b74835b0fac4b680b9130a27443108ac316ea166c634419586be24ea0c5c00b06e20f54207885f02be05041cb84f8827324c41af8966824727e477f8b52824317bc45d40c78aba1602062c69510ce1b2205cc00b088210a4447807504e6173a034c8d900f9017e15c8ae28067259c2be8968802f01a4005400f98fe2712005c00f00660fac0f1805f018a002c05c8151002e263205cc0c50cce2354455844105dd005e0f18033001e017c062800b07d602144c8897b130a25847dc8981122a237c4bf801710da3ce44c081f9006e01046ad84ad0cca155c2a6807b12420fb40f48df88017002c392866518620f347cf8cd70a71017e02f83eb1f96017c5098033001e0314617405f80be267401989a707d6266c0f18621180e2654438871101720904055899681730fac306405f8066003c06286750e220fac0f1874b024222744e68a011322017c042810112f2015c65a83a90656031c19787ed0c86318202fc3eb024227dc0f189cd001e280401980c513220c5c09c80b907fe0ff402f8d57032a048c302852b1581017e062899107fa0ffc18b8a010c4219d4388874b088210a403a828103162b0429981350a86048c3f9882b00be06b435b8b050c25062e29b82c6827304842ff836509e6250a05cc1df139a02e43ac8b5f12860dbc083c8fd067102e65008a9f018a26440838317113a1af433a87110e9604e447b8ac10a66358c091821f044202e209cc1df0dc2175422084290eb201d409c82b1085e06bc4a1836f02560cda09cc537062e358c0c541218066003c06283eb03c6048420086511e42100c202886d12fe04e40428961034f005c3108c071792025c2a6878900f607dc4874139818a10044bf8401018a10142018fb91aae04e20cacd571f02048a09cc621062e301c091c44108523cc40c541218066003c062867507d6048c0908139010a0654708872f020e2aac27b87df04ce25bc54f818a832b261c4b0886d153e38ec5e48aab119211643c4413982460484019800f07d604e41b18365032a0d4c00781df00661af45c786e10baa1104214875900ea0cdc105812b02650656062894709e624aa09cc317018a04e470881070e5e2aac5538441085201d414089d30317150c3d68a770f020f7c6308d2701a104e67dc87628243048c1f589ed07d6078c019800f018a26143b18b8f02720214090896c8273077c22084290eb201d409c835306c60cdc10589528273188454f813902a713443a4413986260c443a38885099e0a9c1b7893682470fac0f189c119821d8a062c6bd0bb210a474c83a304e614e205cc0b918c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2dfc3b181ff02450536005809709a5040e00587511421025e0058001012e259c4e58b7f12fe040c0a680848207002c04b89671396270c00089c1139a243400589cb12ce36ac5fc88791c522dfc4bf8255129a408468186810dd1025e00081550002025c022800b12ee21a44b6897912ca11ec34088dd0b261d443598af502b6228204bc00b0002025c042810312ce272c2df825502af2dfc4bf41038002040c0aac96f1402002c4e989ed0f3e27fa081c001012e0214081815502ae398431086430e91055e04b80010206055c1a48bf90d02216c3598af51141055e442862109a2005c4e841558016107c50a86211e261f044ed82950ec631a46988123963622ea081c085083e055c4b640978016025c4e580011382270c4b384bb0e222734486800b1396259c5fc8e2910f236ac1f687e9081a1e4c5bf897f083e09544a690211a0636640238af5114217bc3854097801600040ac809713fe2dfc4c38b0b133a1d4447d81230e99025e000809702b2038c0058899142a27d44d284591192069a04bc00102b21c4404b80e39b56038c53681550205038e3a2874701c5025e0058899142a27d4698815d0d02025a0aec41f02b905563a186270c4a31840118155065905760058adf0e8e1d140718a151e2627d44ed8763052a02aa0acc00b12ee25b44bc83c702af002c4bb897902a70ddc4b4413b86321902000c001139225d44fe813b02a6319c62f415380160c64187830d0c422724508864102a6009c359832e82a7002c5fc8a10827700044e4897513fa002c4ec857d0c42038c508410183ba2cec39a82b90f29038e5e487491b562fe407140018002270c5f58101027627320a6c2550b7d04ee005887912ce272c4d489bd025f301c6d5831b17f22282080c00112ce2fac4e181011399048e34983a70bb23afa080c00b139612ec43c8e291b5604045fc89bd0183160c2c280c08203002c4e58879002e26f2060c06307be205c2ca847f0d2d005e6988c071b561d246d18b1b061e1e5445085a30caa208c0fa835d10c5000600b80c1140200040804121828229fc2ec4101801627fc4d889d31e6a19d4539800b111227fc2be8c7b0952213407e893916fe261c3b781010aa621fa080c00b111227fc2be8c7b0952213407e8b1b01d630145fc87110b7e214c01a874c81d70aec07540fd8afa301448284a917f20d7c61c80f508da165402c83df10a60aea000c0c11402005c4e9800b097627fc444857d17f203f4315862d000224e40908ba510a6018c011881709021642000cbf90afa0d7c61c8ba510a6000207ec00b0afa27fc58d8b7f18f6222458a80eb08b21c04373865c81d715f43a4830f061a08f44118eac8183005c060804581fa18845fc8ad901d6368c2be8045135503f600587c113720a2431086c08183005c060812101fa0402090c66d0b7e28dc22980790336071a081cbc901d503f65e48ad901f9040600580c1002e04041a983c30b7e20e4032814e8203002c31089db0f822854060801717921d245a78b1b020208b434384528203002c310889912ba30a448788508183005c00580c1142a22744a1835f020103060608bf915b236ac08085a50afa31ec58d88a082032f2407ec62101d736ac5fc880307be1e2c3a480e3861e009c45686408183002c4a08b1513b5005e4b7801712f102e63208bf30522192a00bc00b12ee21a44b4803318f6310458d88a10d6605dc52e401396362be2007ca0b0dd62382005c00f0026002a007c00f1426003c060800f14161bac00b88e0816f06544b84031837a105c22640138ed613bc36a819e801f002c0098031001d00060008202810f0de40df80e3025d003e005801307d6003c5078a01146a02fc04388f51399021e005815903d228d41f282d301d22e2c504888f15aa161c14b801f853a209c0c44013801e0fac0098087003e3e22043c013001e002c0f180b70242003c1f5801312f2283c4fb81e3139a02dc0438101132222744a180eb06be03345b58b09141215c46668c7f0b9a0a3c51d83df039e1e2a05bc0b71f51004e0078a0f14020fac4fb81e3139a002c009810512f2227420f89dd0c86356c599862118c23094676858d034a11d42f5814c8027003c50083eb141e03f41f5800f12f2250c0f189cd06be280405c81010026057207eca090d2a0572009c0cd1be1003e009800f01fa10a40ba40fd801e004c1f581e302060bac361813b1fa203f405b410380260fac0818087024605440ef41238026040c007800b024306dc0cf41038246078c00983eb0016107c0818151003e25f44a3855d18f2055c4c48b531b3e3814090410383c60fac09180130016107c11680b7059e054c3af81030ec1054e005840f10be05040d68709151a067c2148431041a406c1378462816f1b0c09d80b682470fac0f18013024627bc0af808708de18a40a9415f87d6048c1c48fe082470fac00780130d8604ec0918985045a03f462d8cb3135e1d84204822f13a1055e09d867311a904ee361800b033e10a400e412387d6054405c898481fb002c0db866900962eac326852d09121922007c013001600c4007801301fa3f4400fc087003d03f600781e307d6004c07582ea801f004c005800f00630564108819e801f0fac0f180130016107c07e800f02a200c425d80871f9e25844c286e50275021e005885f035a) (q (ReplayFast.packedGroup 6 0x25e44b68969168a1b8401d8b9a829b04f40a682490355053609e81eb05aa0ba40a680df05e10536174813d05aa07ac06f8b0b0c89037e33386bb1906193c0a68bab0a261254106870700ea037c01e42f79e561874370803a85d304f416a86670926320c17482f184422f440f842e98cce124c6418645144a1a4c6b5413d85aa199c180813d12f225b44b48b450dc22e6c35d8d6b00c104f618082d50cce04f40d5822117a21d7c0f886e10d76320c39d8d6b08d6153c0d3829d0989096e1a583de827b0b5433382e9027a078656488ab15960504219413d817a0bac20783710602199c02785b504b20bdc12d81e102c20bc424a848d1d3a0bbc09e83a085e3199c5f08acb0c9902f620783710cce17045d585130c92036c05e864d027a125417742eb8cce1aec6418bab0a261254177813d08650ba6180841f0cce2dfc4c2899115ea03944c486bb19062eac289849515920bbc06f803d0e0e0182072c73517a2039459d42dd881e07142e9837319290b6e5bf81e285ab055416a42d9800a04846a742d5858a005c0f189a3142627cc4ba89fd112a3f2c4648af511be155c6d58e29058f2fe41f642c5802e081c00b800103c603543a681a1023d002e00584828587002c26142c18016361a159c00b05e10ac600583bc8507002c14142af80162162153c00b05890a7600582d481e3002c0784299801618ba04dc00b013501260058048852f002c6fe428980161fd2142c00b1f3909c60058a5684df002c354426d80161f02135c00b07e509a600584cc84cf002c722426380163e5a0b4c00b02d109860058ce4849f002c689424b80162f7a11ec00b123908ee00587d4844b002c127410f8016043a016c00b005904fe005813e8443002c789421180163d1a105c00b1eed081e0058f5a8407002c54741fd80163af20fcc00b1ead07de0058f928107002c04141f5801622620f8c00b140d07be005877083d7002c3ba41e3801628420efc00b1349075e005897683ab002c4a041c98016272a0dfc00b141906b600589f48357002c50a41a7801626e20d2c00b13b5067e00585e282eb002c1fb416b80160fd20afc00b13fd0516005895c81c7002c4c740d5801625d41c58a10805f1acc2634017802e25bc017800113f628043e780d507ce27b206ac00b14f627fc3af81851c4e222457a8b4517f202b446780c1881a35d415c881d01a9015e3b78056805f0554005801713fe0514005801713da27fc500896f00023bfc4e98b451e3a2dfc4c3876307f600a600281211d3a0e7a00bc00b02aa005c07880010b12247426b800b02be03c200bc00b018205540008ad9002e09fc50a40178016188400b897712da258c10b88c9025d005e0058d310c42301c388801713ea2694464855713b605ac81885830b0a00a42ef40178c42301c3888589042e38a45fc8b1d1c4a005c2f788c90c16265c18d802e8183002c00080c10c422b6410b819f16fe05d44c88bf91c520f7c4ee81a1099a18fc3a781ef01c506860908005086505d65bf8621042e2b640aa80011a6206845fc8b1d0bde05d43b141a18b12005e00b89d0833f03040aa8ad90e22064c4bc419b82423afa0cac5e501ad064e3108c071c5225b410b8d5f12d22e8c58e818b80c6389418d867a82ef0f8406b40c1801605544bb800b142a34c44fa871113b640c4553816b0b0616140608175883e19fa060c00b1a62188460388991c221df42ef81ef14ba190428680c082d718843a48da3061e002c50a889913b60abc58d879482bf2b641f9801797f238a46d5801682b734c47148621042e04bc71284051cf6287c293412f9cf62c7202bcf4d143a15cc13b8cb68053002c3108899061a07bc014805706522974320815b03f90306005889909e21534423807b1d0a1ada00bc621025e030400b40458ede1c1c39b87390ada01120aec74706262c6c3ca84f10aae20a416c85de82ab0f9c000414d8e6e24943444143801626944c78ebd06160ea45c78ca50aa20fc415888bd0fce38fc174413b8d162c0439c82c10605038e18e88050e91025e0a18010808b0be40084001801600047ad800b0002093c022809702a9035666780a2812f0004022809701aa038c0058359021e03c41bb83f281ab002c0008045012e28343108b3301aa0fcc3e08c251b461d2418780270275035600589f5141a2264078830701a9038e0718097801625dc5bd8972808b002c000824f0016011404b8e88824707cc1f68c07156610743eb862d05b9025e00080450c02002c48e8097018a289c52b89a6818b2c2c4d04097801624743368ad90faa283450a80d5171e1d7c3b080c50c421164603840509ce0d1a022c00b083e180400080970246011444489ff136227ec50087cf16ea2fe45bf8e271af21d840318485030a20f4406840b00ff1d840c2807f0572198425485f4808b048c02280968247002c0008097083e180425d814d024622244ff89fb14022dfc5fc8e271af21f3c53d83ed0ebe0614403840b02b301fc6ba808e829b002c00080970b7e0d7c3fa85ad038a15942ee804b0b420fcc07980bf0afa110c2c8849f08d6136c2b4856f00220c2403a816d1205048e20f80e301ab002c56c87d5141a28543b08d130ebe2ccc69881850a66035466688ba812f002c48e8001829a025c0008a13083e27244ba800b14223f2c4ec857d18f6) (ReplayFast.packedGroup 6 0x77c0e481a503e218a45a6830d061e28b40804125921a2c2c4388997133e2e9431486f518f62d34186830f17f20d2c37383df08962ab207ec127133d016603682d50d7603542e48c2d002205cc0668121027a180438880fd03be07240d2826d18f611642788831024a069c14e8905109a36742b184c508da01640c681d4824b01b416a86bb0b920484332818d170e080a07ec5c902422434092818d16162b7c4c98997125a12a42be8295109a03f2092c5c9121a04843328125031b20240088421037603fc0ce41259616265c4968d43152503be2ba8314819b0b5403680d5003a02ec09e80cd036a01441c0841f02522b7c30c84ed136627542be84a9120a0a5442680f301de03f449d40ef881e1dbc0e28373177e22a409280ef0891033616a806d01aa007405d8143027a12ec1c0841f025218cc066818d09da2d444ea418d82522a2c809894f0d32255c2f985f10ec2164431488bb14b20ad434241438ede28dc0e2841308420afc0c680108253253427689c4803b1aec1f4801d057d049e31480eb980e039205dc2fb0cce3a741fc8acb0175035606a8a190355037e5bf899081ab037c06a40458ede199c18080310089037e09e806d0c021c4409380df0506050c0eb40df85aa037c0eb81c9034e069413680e3053a367466681b516ca12942f980e303ea1cbc1088557028a32bc1f640df8c020b5438880df10d2259c4b0896900662594620872f174a12a463d8b1b171213242ab84f1002621343e18831076e05ec2b1874f098a0a1c23686590721037e3008711093a2dfc0ab8a6f0d763ce401b897d130207342528b890be612a433380f3109a037c1b980fd038a04a407580bf0e8a0cb46718590824f04f403681270506075c0ef81c901c607f436b42839f4a0a0c434896712c625844b48033080239ec3a7872f1cd6004a141cb7f0505049e16a812703ae09b407181bd1d4207c2093c2d5024e21a44b3896112d200cc13fcc4116361cbc11ccaf904330a0415f412796fe1dbc20f81bd024e08643b082fb0602053c1b883fb02d106f63b786650d76011432781bd082e19bc15f421996fe251c27689888427199c0e642118d761dbc33383011bde011437081bd0ec20fec64541cd8d76225c64141b5834e06941058aeb03e1050e0ef81a7034a038c0fe8143053a1cbc516855118f62c6411c82f2827b0f9c03640df96fe25f44c08947125631ec254831b008618da022c6bb008903464e2837713a901b6036824d00da0c2406f80d100db04f406f82d50c661c4420f806d139a06ac4fb889d12f2257c7c48bf90e9a1d4414983a7039a0864504801518fe2a0c47983ed0f161dec3f481b480db107c09e815105aa01b44c282d905f101b609e8151083e0b54036821115ea0b64109406d81be04f40a8827f083e0b5431987110e9a0ddc03689690ea20e9c1498adf0c661c445fc821917f21d441498af5083e0ddc56f82af0b1a1a6427689d4855f18cc28680e5006903360668a6309da249a036c7510e9a0a4c57a868115be05444a3896109da2fe401a850d1d2216342c98743019a0c9c036853a84ff107c16a897f129a13b416c89c4827b037c16a8633027a27340d589f7113a25e45bf8b0b1322269c5fc826f0ea20a4c1d381cd043228243218c7e84331c4433a80350a1618142f2827e827b04f418480df027a034615780d101071c440ef845900832bd40d2822104da020c6748b650ebe010432b821881a30b5431987110e9a2b7c340875115ea0a4c17489631cf611644498543006a1eb42868e910b1a164c0d780d085d32c2c1bb8996855f0abc4b3415782ae072209ec0df05aa107c09e838104aa2b7c174896d035a27442688bf9174a0a5416c845f13de0d2c63f86e7081a22d403d4097881e025a174c0df027a09541c0841f05aa0b64178837715ea03944ea42d9881e1aec04bc09702421b84219875f079a065204bc121200a1a2c34485c30baa09dc1f083d3012d09fe09080d707c2138209ec41f01be04f40a6827f02a7259c0a981d684ff0c2c5bf81a5044232140e4414d92fe038c1bb8980827b25b40d68b7f1309037e16a813d12ea284c4f980df02a226340a681eb13b213a401d870510ca0b620a6c13d05aa25d406f8151131a27cc50989d91f9613a407cc6bb0ebe05343b140df93e6284c0f081eb13b213a435d80f901bd07864f98a1303c2276417584e884b72fe400a825a83c30e2c0f1413d83c204f4126c27f035504f60f081eb027a054416a82e9049a0c264b681ad06072c2c4cd424d8606191417888c9060e2bd422c84c90f760c2418c888d1366275425485e904990c26249866506120c668188b0b12d10c264b88a8114490c0e0f5803b0dc21d8417bc3fb05b10ba617b82d483c304f416a82e9035627dc44e897913ba257c7c48bf90342282400a8a8303c226ec25484a10fa2086c181854304b50c0e25485eb06622f0c4a180f3177d0ba616a813d02a2107c12f82e90606068417c430385aa107c12f8303060e13b444689b313aa12a418d85e90f3602d2183c9572062253a181c6bb000a007417ec14900e90be64f784ed12a50ba616a813d02a2107c12f81e18cca078212fcfb913021d7c3b181ff15a6049c35d8d6b12fa0c6c45d421381ca07c20a6cba107f61b8464d825f04262ecc1e9839e827b0b5409e81eb029a))) (q (ReplayFast.packedGroup 6 0x76015803d070200cc00e800101e208b420f805900ae3d4415e867e80b3107c25d857904aa3984000837713ae21f43a884b1064a228a01ec033000203c4082841f007a15e40b9403d96fe06ea019c00101e2041420f810f005609ac2f480c8803b0004078801d059e0bc421b8f11160e3ff200ec2c5000203c4116841f0056007401e80570dc200ca02bcf510ebe06147888335018e2744117805389522bf2025c40f02c609cc00280458a2e10ca01ec001003a3d441c0841f097619a428d825517f22b7c01e83770066275c33f86e11c4e35e415c83ed10362bd4051403d80022b7c5fc8cb313a227c42688e2702b2004a019c74d0d2601dc3a8402b800200a6078823b04421d7a00ec22d0002107c00e8b7f131626144be8a7b018e2dd200ec41f0cd2146c0b9400180b20d4c014802b12ea000449f835b06ae256c4d183010ede015c02282fb0cce159c3b78acb02d2070c20a8473089d0006015897503c600a402c80011a1a268c4ad8057024a0f9c09e8667024e0732000c02b13b200a40008033136e12a4509801d03ba281200ec97503c62dfc00e898c806700a4000802b13b225d424789c90afa00cc4c681bd1d422812019c14300510006014876f005625d40f1800105ba0e2a015c02900b20d4c0258979005601a424d83010ede015c02282fb0cce02dc029873507f611342238169038605d40a7829a8057012c4bc89690052180402c8711020a00cc0158c5906c600f4092896509520c6c05a85f108b205e201ec059006600ac1b18c59020a012c4bc896900521804388800112de00f44b284a9063602d42f88d3102f100f6077866b0bae0662019c105009625e40eb896910d200a430080590e2200f403e805707ce00cc4b38c7b1882033458d89610e5e155c3df80610bca28dc4b284a9180a241417983ed104605ec11a83b7062610ec1c64061809625e4014875f0f5e06f45cd405782aa00a2025c02900b216fc336803d0ede0c041a9804b05f6002c029c40f00a5012e02c835f0b7e19b401e89390c420d7c0ea83530ede16fc180803100162ea4191840f12761a4c3838056807b1dbc18081c710fe071420a84730ada199c00085a90a7e01947a6402980b200a44ba8a1313e6276401e893f06b60d5c4ad89a300960784154404b92ea016400083571346078c5bf898d034213a201ec02903c600f41bf8102807b012c0148fcb13b227cc509897500c226dc01e815109d2263407c8b65139100f64f984e9083e04144f9803d13922d4416c8aa718f6033c4c68409080e14ec3034061809600a4509897500c205444c68b230cca02ea030ca1303c601e410d8b3b140a0b641c5404b805200047e589d913e6284c4ba81e316fe263427482f70ec500a602c83530e220214014886912f225b46aa8969009625bc030806912520c043338097009e259412c84a906362f0c10d876301ea197c0ff8498812f016401480610e2225e4025896f12d225b405e805900d2199c2498c83012d02f64b4896d03ae021420f8377027101864b4896d1aaa25e40828061016a2592030c71112f2012c4b7896d00b2021420f86650516054a025c1d710d2064a014c059010a0d7c014804b126624dc4a1805900c2025e81880b680c301641af81d50d76025c5bf80fa809700a402c85bf06be021405e804b00c2055c2df835f01b6103c12a819d025a06de11081a5034e09b4587419d93a226bc4f7845f15d504b681f8adf0ea209741928b510b1e164c4ea89ab0d221d0c2bf847704b61a1457a8c0e80c301641a980850b7e00a4025835f017a16bc0ce86bb0cce0c0420780610e0e03fc0dc8841025a091c327419d8052012c02c808506be16fc05e821280970164042835f0b7e00a405e819d0096055e4e6864303822822025c059010a00a40ce82f100b216fc0c7808500f2089c01481b7033a09f4025835f017a199c0ab840f073a2ef474e8147067e04520abc05902ae2dfc4c48f390383398463f419d8b7e199c0ce80bb8176320a0cec6bb0b7e01e41138667060223b402581b7014a176c166807507ba192428c417396fe042e0a68984817b02f41e2803d01b6037c0d540db893a080a01ec3c5017a199c18086bb1906144c32784ff092a192406d820d05de042c13d803d0e0e1a340b9402980b216fc1af8085000207040ce8933126e250c0ea89390bd218843b1832307f6002c01483848383070450081ab0c422dfc1918991034209a20e0c35f0406070479a83851e160c8a101c221034a02d40d341c196fe06840ddc9811f7225f405ac31b01690676335851a82e71aec383873a82df35dc590415782ae259a092c6650aea16b4077845300960dd42a48af1198601d40e0816e81ab165c021821f1ade1982036c74d0ea20ee439788c680b301b416a80d500b2078c4ba81251346049c09ec11f1449049e09085c910ca36f415f4125827a0164509897501aa01b416a801d140a3c7c31489d90ab227244ec8143162a24fa05dc49109123a742198a230282401c08a405981aa04f403682d500b206ac4bc8249139a180400e8a09017618a44af89dd0c862a0c534812513762d944198183171104960a18b5480b3035409e806d05aa0164434896703ae25a40198c41163603344b18459047103361c0841f003a25c405d84ed1289016606a8381027a033402c812503ea) (q (ReplayFast.packedGroup 6 0x30f4255401f80a60f9c000836b1d06282462580f114fe0014755808d1e7a01d41698ab7003d014e310821715b2017c25e8d3100c2014c112826b1e8635dc00940538002188410b8d3102de014c3a6838506d61dbc2f0405393a22704268805280c32b64310821702de0f9c3108c0713a2012c6bb88a080bf107c159886d1302264438886211c52085c6988b4f00be0f9c79c805312fd017e4c0886d130a3ee45538ba3031622ea02ec001157e1dbc1b580310d260e14383873c80b31d344c2897b0f6a14ba02ac8e5132100ae438899d12f6269c593899a802f0c5c000400b9cf6339c009400180160934000800b0056005c0fa81d703be06fc11d81c90dbe069200bc02b00b2015400b8601161629ec5bf800b10e2265c4ca8c4100f90166000800b10d2258c4b98cef05a229ec2018d791cf6048a015c3e7002d008e17280231b6e023a00bc02b000203c42dd800101e2005c0058303001600045a28b0b1b11015600580010189005e00089d70016389c4e8887d132e2fe43d188c9002d011654c8a12801f0f44600400b801625d40008a0b14260b6c4ec841f001e281455080e4801f002c4ba82db131a003c019c3e91d3a01141398a22801f002c5098001001d008e019804307062a840218d7900460fb42e285570ec235d402f40238be6008a029cc41002500ce35782e10e9e0a3c62440239a5e1d8a00ec6e11689005e70285571af20fb2005c023001600040df81d7006607541af8017003a08ec0d5875f0ec206140d28aa100a5008e0058023000207da011c00b006607540d28023000206fc0eb835f002e007411d81ab050a1d7c550818500a706ac1c081bf083e0162011c00b03ae00cc0ea835f000206fc071822d002e0074300841f047606ac3af87610e5e06140d28aa100a6150c0d387e7105601a401181c90466157a019c0550702000400581bf03ae00cc2df8017003a107c11d81ab0ebe1d840c281a515420166072805880ab000400581f70067002c0d281ab00ee00cc00081bf003a01540d38c2706360a14550805980b207c2019c00b0356002c0718033034a00040df801d045a015402981a68067002c0d2815f0c42075c1858001047606ac3a4824f0b361d7a005c00b003a00cc000823d12f22c1c4b8805d12d233bc5ba85f30be201643b0405d801600cc4bc896112d221a463d8b750be60e4a029c31b0e5e08ba011cfad00ba1c82005c02306be16fc00e80010016014c4a1806500c201547d4406580a6008c0198a010c422bfa029c023001616fc019807f0039002e06f80230066007400086eb00ca01e45ba85f30be216fc20f8b7f001601543b0897d00a622ea03ccb7f130101965bf84b48047008c019801d12f229ec0008cef0ebe0614583897100f2005c4b485f100b30fec1c0841f00b222ec48386930b923dc400883cd028e10ca011c085113a2774011895f0066389c03c801d081e01944e68bf91af2103404b8d65101633b42de40978dc21b8c0b18273057d02160198079003a29ec1c08601083e0f9c1a48bf900fb389c042807b8dd61d7c0c2880700fa102c15c8fab02b1008e00e8033002e01e403f889d13ba08b4713863300ca27346bc809710163104242840d0fa601ec5a6862d004607ec19640978dc601845aa407f94f61bac3af8185045a389c1c08601083e0f9c12a8adf010a1fa4403883700fa017420585f100fe310404740859c4e35e4163407d830a201c41b85c7081501e6019800100f221a44bc896119de29ec3af840912d217c41c9407980660074300841f16fe389c537898113222a843758a7b0ebe17cc45d8d75057219842548bf9011d00ce0008033127a00044eb897300ca2c544e3405987020aac63688bb172500ce000897300b200cc00e81c50aa60b9a02cc00112e6007420f805906be24f403b8b7f1316283c4eb8c7b01ca0184501407782aa007202cc00112e62dfc4c58059127a019412a8b1513ad01a62d3863080cb0f9c00e405980020164507406186fa172a02cc059020a00044b98b7f1316005c116801d0c0201544eb8f43136a31ec786831b0b4605e4079870115ce14d202cc001002e00742d486310ef1012e2f984090ec50076015800101e216ec00080f1003a107c02c806902a2012c7138f51004201846598953126e27443af85f10be622ec5fc806480c3007420f86eb168a0182032cd7505722b8c0ac406180d21bac53d875f0bde17b47138bf9015a008406088ba80970004078841f13e23f444eb804b06ee271a02cc001003a16e4116800101e2007420f806116fe389c7a8802100ca32cc4e8875f00ae17c42f984bb00b1019600e800100423d44713841f16fe2fe470286eb16ea02b45a285ef018e0fb445d881b0572028a030c001083e27c45bf8f111ea207fc33f401d80020074014403396fe262a00ec01d000203c401985bf0b7500ce00080f1003a054420f806112da221465989f112a61d7c53d89d10be617c445d8c79043e222c7138661098200ca030c00101e216ec00e8105083e2fe403080011e220322030ce271c0a1bac5ba8b45015a17bc43e894f0dd2018c63c821f103e1574051404b80023c4421b875f0dc2012a01eca7b037d007600080f10b7600ac00080f1045a107c01e8381003a221465989d113e22dd402b85f30be212ec7138f5100b322ec019cbf902b1) (ReplayFast.packedGroup 6 0xd4c03b801912be0d9c4a18027012e028c32189cd00a216bc056853d16dd009e4c8895f1aee002c1b38943140201243108d110c86273478480270e9100660008077083e1c440058353003218cc04b805f018e39540a6807b01a200540428367060d01ee0008855016d017e00080770032025c03d85af00a218cc20f8711020a021c05681cb0a02017c0ce8085869235dc70880c90bda021200cc077083e002c56c80a5018e037c0a6801906ce2c9c4aa40df801601dc0528353000a00046258eab1e7a01d455b82ff054a062441388fa814b01dc56c8049014a13444f6898513a22c6c6bb80dd9b4e2c72052c07700922b64005835311f6037403880730d7e0f3457b85db0e0e029407f834e81bb000475580dd07ba0cdc0958ab08093000400582d315f60e9c7558ab70e9e1a4c2ed804880ef000404c80df13da27dc4c2888513a2369c03b40df8002026400580df140226444ee86211aee085c07280cf1286190c4e68f0902fa13645a840e58002005c44e822d083e041401f836913761fe459b83ec81bf000404c830100160d4c06d80cf11f6037c03880730d7e0f341008d8481bf000475580df07ba0f8420a8339088a09d40b381090769037e1a480dd883e005c0cf8165032a14c206dc017045a107c005810506d21fdc3fe87cb019e05347088d7703622ad43978542819f0004002808c810b1d340428750803338446bb886112722bd400c40c792a60d9c49b40b384421d8a050cc4100d315f4009403d81da0642013c17d0626009a00fced70001002e034800b035607f401e800b035601a40fe80e3003e028400081c90e22077c0d580b3028a1cd43978ca5171e2aac0f886e11722175434481a504420f342f4804b01be069c14e8497120a165c68580a9104502ce00081df15ca082c5c740a1801606ac03481fd03be038c00f80010e2206ac1b681450e6a1cbc6528aab03e22e446b581a50442069c14e85e90096065c2cb81d4806f0b7c1488242801701a402a803700d202841a480b100162a446bb89a1132e29ec6bc8d7115421c4a005c97b13023ce44c58459001502c669a8bb8814301a401b8b6707ce3c443758f2a806f01a402a8001019e02843888069003e0d2406d8ae501be031c082803715221cbc4cb8993132a31ec02584a9120a367462088230102150c1ef80b301621f941db82ed014f0e44053874e806f1804034897b006e260479c897f145a116473d85f115f2132474d8d2281b7033c30080a100d2037406d8f4b18f61bd43148b3b0e6a17cc5dc880b057213c400a8c411052231c272867c81bf0004332814b057d03760348f4b01b618a459d8735180e0ab206dc9891522267a067c06900aa01a400f81eb00021d3479586930dc21bd47338ae5019b1a2c344813b1db6199449240a187ce0282063c601018e1cbc5488997129224b44c98c7b009612a42cb40c78c0225ec4a3892b12fa26045168459008612a4060cc7b05e502860348055003e01a40f58f2b0dc21bd401d8e6680d301a40d5801f014208ec3af80bd04410286000801f00d2025c0608001013201ec0db4069800202840348a0f132235c40788601113a007c05d89cd1aee35e441783ed106a277406384bb09522d94482818307d2129c2fb8eab0a0e23343398e78818f01a400f80a1017603c450789911aee22746b88d79081a20541f480010c663aac0e58f3d1c46082405f80dd1fa6114424040bb87ce03c2050c00100d2007c04c895f0e2226443198097000227341b5889d0ea21d341d383b9076e388c19b886f017e07a42c9858f0a1a0d143a183df006a150421f406980d20fe4000801f017601a2036c0010db6194c107867280d3000403681ef00d2007c03f81cb000a0d240628bff0141031621b8f11160e1d944f740bd87f202f2036c001003e01b4060c3f9017502f600080bb87d2072a036c00106d6007c04c8069083e025c03d80510b5e01b435d80ad1caa02dc03783e31b0a388c1ee80dc816f000403e81ca815b000404380ac80db1b1456f806c815b00040e58acb014301f428f8d0a80db067403680d080f7199405185b1009a13ec00080a3009a19941b58eab03963cf4150848909c6028403d864c814700041b586650a89025e000836b011f312c00281ca810b0edc1ef8035063e1bec3b0407f80020dac03783e302ce233440c407d80e62ffc1e68d8480f71cb40c44069803e2604034897f18822e9420f814d10da017c4c58a7b00f301941f6807a80bf25fc4c08c41083e05344c2821900bd01a61f3841f1f722dd412f898a80cb1bac478405f802e0004436841f07921d3c3198711013200d42768946803f007c02f81f501c606ac0af81a503be1884652822107ce019202fc01f00aa007c7c1801f0c4234c410b8ad900be05bc0348077809635dc58e4069932e27441d7840107e21a8a02fc01f0c42085c56c898112f628b4097401f803e057c31081a50356038c0fa805f00cb072413680618e9205f43108b4f06262c6c630872f02021b440ae405f803e0f9c029c00103560dac625822105e20b043af8a7f0dc20004002808d11d63cf200fc41f003e28044c389d31112014c4e183770afa09fc4f64053803e107c1f38017111228044f68eff0a61007e02f862115b2085c02989dd003e190c4e6817d0e92200c6bb831307be009c53488210262)))) (q (q (ReplayFast.packedGroup 6 0x6e0018121073e0fec20d8763002217940bb4019932a21e44e689c3138226f42f4815b0ec638a4212840508060762005c01900020de4001800b178e0fa40008003079e002c6b380248033002c00180a3000223bc1bc83cf06722f1c03980d9091610ac2348a23003612da005c0010006002c5708018804b07bc0008379079e103c22381191445002e012800b000206ac01f81a702be08ec5c6802c804b23ec001803300330004001841f2006015c005c00b00320092014c00100060f3c0cd40258002000c80181c90356107c1c08ae1034a088463d8b5b0ebe1d8c0c0870111750066000800300160de41e7840f11f6003c5e78215066d002e0008003007e0f3c1bc8839010e3afc09088fa8007002c00c80250052000c01580590bfe1bac74b8b75150a17cc2f883931af201943b081f312f500ae4d0836312b100a600c8031004b000400c800b06a6009402a802b0052083c32388cd03f205b40b58de1053e0124027849704a623e410d8b3b01210126000809f005100ae000800b003200941a98029041e191c04f88cd027e22c4074804f01121b740b54029801600640128003004f015413883650511009600080190006009c012820f0c8e04fc05f865308d63f4c2c980b0804b009c1168003004a0aca013c0530033006405e804a803300040058353000600ac024804b005239540f7807f0032009c20f810b016e0d24062402980060174025806107d200a202ec04b00c20fa402e40618002072c0378ab080bb00040258049083e000c07881ef00fe072c039834900ba042c0628bff0ba10176015800301260c1400181ef01e2002c1a98f5107f62d84223404b80ee1804024802b0006002c159826b044a2a142be804b0356257c5008a0f1aee11c455486211a221a9c11b8a690a521c8a025c57d00c235dc025405781e2043c13582250bd20ddc1604049800201240058353011d0126015800b0092000c0138019186a0d9c12840498056000c005835300ba014402b80290002000c015800b06a601740288057009207bc33982d300fe183c36d40578002071473f4049800600a4024802b8002015c4668eab07d200aa02bc22d00060acc02b8025844a2b64135857d004a06ac030c15f0c420182012c0170afa31040258a01141e2aa43108c61042e05f4012404b95b20a54025839301ba27ea01ec00107c20fe41f4803d01ad015e000808d0ba600ae000802b000607bc078822d083e002c1a980850132233403f8eab00da395402b807d059d01b624a852300d9026600b8085000603c4116841f021e2b6413580570bd214c411d40858002027c03bc017000603c420f810f15b209ac2f48531058100ae0008003007e0414078802b119a0e9c3a8820280570004001803f020a03c408780db040500660a2836703a9000e00c800b0056000c09985ff1d2e001c02c800b026601dc082871118f602641b18459015a02144a54099801631ec542813300ee0414300871112f626544a4872f009615f462080810992155c3f287c3010a264c2548905180a0bcc411817b07da08d418983b7014e197a042c0010cca22ac5ea856080ef2a140058c7b00ee0d8c5168459128e25344aa85571cee3104017407798f625ec4ce89951b4e1cbc0258e291882234a003c00105a62bec1518dc880070004015801900160d4c11680070356077c1b281d5022e095c00f81c9034e069414e815f18f60c6c75686210005001e00c800b00ee001c02a800b06a6007c1a4800b01320d944bd899d132e26546d3804b010902661a4892b126624b449c89311b4e0262042cc411639001e0008077045a00ac00c871100160d4c0828257003e180400389dd140226ec32189cd095224143108b0f14d20aec37640078692001c22c80851386274c4d882950159021600b845900160d4c3108e29180e021420083af194a02ac05689bd0d4639ec23d817f01720e32056c601145a06ca055cdd1069226a44d58099988228b458e4085800225fc79c897d08f6046a003c993002e25ec4ce89950c42297c4218da71aee2ff458e88e30e26001c0e8876302fe0e3a03bc3e70055015615b89a680570064005802b00aa01660ef8363028901560058019005617fc018800b1d2e18244cd8377132900c6000800b006204ca015c019005606ac0fe80b2805700ac000801900aa3cac02c86f51f062b9473340598e9a0d2431086b30d6234c4603805902de27444e084d100c100ae000801900160db4029802b06ca250c49589371fda24ca029c00100630b4c14b8afa8033002c1a98019035602140ea8367028a01dc029800106021dbc0188abf07f206d43838a7f0e7901de0008019001602140ea8367028a02640af83010356038c0fa835300a61dbc018814f15de1a4c370870703e201dc0e481a504da1884052c0ab0be2291405240ab8c42167c25784ad014b1d2431e867d06260c44171407786760002029c0010032002c04281d506ce051404c815f0c4206ac0fa841f0e2206b457a805300ee0722029c0010032002c04281d506ce051404c8052810b017c00c8085010f041410181aa810b1c44051805f02be18840d581f5083e06b402e81c915ea01de0d2822101562a9a02ec0010b560a9a00cc019017a017417f82be80bf00041f482bf1d560bfc2c5405d80ba1d32013c95f06ce250a00cc0010016) (q (ReplayFast.packedGroup 6 0x7c437e8bd10e6a061404087db053204d43f88b3b0416019a005c00f000207540af800b039200a40ef8365007a06fc0ef81ab03ea0b0411d862115862aec603828500b602740d480cb022616740d2403d800600f4013c2bf0096009a01ec711001e06ac00581c90052077c0d6815f1a620102014c41f001e00f401481f1001e057c31081ab00060e04075403d801e057c31081ab00060e04160823b050a196c0c285331a6222ea013c12114b60afa005c00f0016006e0d5823b0ebe0f9c110400b801e002c13081f102be000c1c081ab04161d7c7438d310532301c39a818501c1002e001800b00790066001838102522732007c8fb00aa006c02a800f0002000c00c8ad902660f9c01380010512043c0048057835e348c22c824480ab000c090805500ae0afa02ac029001e00040998ad900aa00b44e6895f1402250c4fb89a713ba3c245a88e7b0c42356c48a8d27169a11d405781da80af012c52d40558006003c01e4049851a0a441b0403d800a048403f83a3073e2adc1a180548033011c5118ab70125003e47d8019001e006e00d826a804f09c44d3401b844a31042be8ad900060e043a68751182e36840418293145a2a8c0f980691afe006a007c22d0032003c0008ad90e22009c0018049005a190c500894313ba269c4fb8f090b1e14746e88c61148613643138a690681009e0008931132a273401389c2801f23ec001802b0002006420f802900ae151c15f803d0116003a028c047033500ae2088277014500663a680190d4e274c353871117ca0f9c087402786ca056a00cc385045a000400589fb182e033c013889102b62682005c0030112001417e40018002002c00c80510056092c0008019047500ae0288001005600640df800b03be02ac0d386ef045a06ac0d2831b045d00ae000815f00a200640df800b03be06ac0d2802b04da2a8c3d18a2d0a9a29c402c823b0495016611680510002006411d8e8714ba073c111405180a2000c05980010356006416083e9044101460008019005607240af81bf0016077c08281ab00a201640a282e50f4606941368295145a15343c9858d08f618ec7c84051800206ac00c802b0392057c0df800b03be08b40d2826d052a28b43d1854d14e2163431a874904761b6474340079cf6234a000c74d0006001c05983e90001001e000800b0032001c1358225182e2a142be8b73052a39ec516801b0d5e1e8c57c401b93f61acc450400180020064005800900563d441a4899b13e232cc4e089d1080623c405040018e9a002c00c802b0036000c05c80b3015a0004038848b092201442d786731bba023c04840018032002c00180091ea20fec05c80ad01661a4c00080c50de2108c16140c5803636942e8835109d6192205cc01900160024087826b08462dca015c02b000502b65b080ac8003342c00040b78bc2000205ac8cd000102ce292800081632b9400040ad9ace0002055c5110001005e00b8530814f072c00040a39c2a000204fce230001026e09b8000807300e40004099813e0002049cf3b0001024606c8000811f2294000408d8c8e0002044c1e50001021e7d98000810b39540004083802e1e9203fcdcd000101f61ec800080ef375c000407394f20002037c7ab000101b6576800080c70dac000405d81d2000202ac3370001014e19e8000809f0ce4000404b87ae0002023c3cf000100fe1048000805f083c000401b86de000200cc0010036000c01f80188037000c00c801b005e021a00dc01b00060064023800106de27343a883a7020d006e00c801b0002000c01fc3e90a4900c64d5869113aa1d7c2508346804b26a44de86771e822ba200fc003070203f200dc0010062000c00c801f00a2002c1b7852500e21404367803f008e16bc6ee80bf0096048440485db004a0e5400d404b86921b140ce874d0846163c4ea86a50e86014a012c001004a048406c839f0666137a023c001000a149201fc00b020a265c12080b5132500ce35d80cc803f00041bd801e80630064001802f800222ac2924019805e00c400c81a702be07241368a42803300bc018800b02be006402c8145035612ec00581df020a000c1c0826d034a11643108aa31636150c2a687490f1e011c00b81a5039207d404d8b57015e11d41d287a703a608fa018c007005e021c0258002805f0064017803f006500be001804b005e00640058ad9006228044af89a7139a190c4ee8e7b18c218846888063090a29a441487e5009e04840c6841302ed013e5008d110c42000c1c08385141230ec31f8a83146207b4027405393aa301c287402f8e220064029803100160414500895f134e17fc0174053803200fe00080e700060dbc16988d1074e009401f402f93ee38a444e89cd04de37443a88e7b005e0f7c3c8882d023a18ec0f6878b0b19013e13286828097000407385ab0b320524002848700ea3ecc10281150451006600c81ab0096013c00180490369013e12b80008097021c00081ad00160bd40e4808303550066001801911f6012600081e5057d00960008121004900fe1c2874e80330064001802b0067198c018c8fb005b000c090880916c2006a015c00105a600146e6402584f21d4c6e686bf0bb50066000800b05ea12ec1168711031e006400b810515b200944ee8a010c8609bc62086b31be62d44630840d015e3992012cb6111f6) (ReplayFast.packedGroup 5 0x1c56f80091cf6116400a8d7900ca1bac0918a7a802b116473d800315be275c00e806907d20a041e0807f00ea1d3c0a08dc51cd5002656f8003070236244cb89a10ec22d146208ba500f100160038009002a02ec0038009002a002c001800507ce00f2002c07d000a029a004c007001600a400c85090011006600580290006001c0008019138e21e4498899514f6015c1fd89c100470fa4010c07f077d0066003800b005200641f38001004211640058f51080a007403286eb16ea009402b89d1154200b40118952805b08b404c822f066900960008933168a24da00ec001127a015c4f840199b121d7c1f38240802b2fa44e34013933e2c1c4d04007803a001c56f85890032002c0098a0913ba190c4d38e7b14ca00b40128014805b2a0c251895f074e02d2012c0030002250c00581a301ee034c035842d16b63ab448280bf074e17ac24f89bb011a026c02989f70cca15d4165823109120452009cadf00060e0407e8013003f1bf473d86290e6a301c2028014802739ec0008adf001618cc49d89d508b231ec2be8ba51636004c2a183c11a4620443a7869300da255c0248037022204342c88ead095a120200ec02d0cea001c56f858900321c4400189a71cf6009c0008943001618cc4fb8f09035e1d342868d23006900562a188f30e99001e00c800b0002000c00e8007139a21e44ca89bd0cee3d044e2802508b22cec0ee8c7b0d8a28b440586650072086c24f857509e201344a684dd10520e942448b1f0152097401f81e6800f007c001800b0066007400c8711000222744a1895f141227744d38a65000e27dc24789bb09520cc406a400794ca2a0c0d780151a46001c02184a907060cc44694007806217ac003403197461c2a00fc003001600cc00e80190e22000401e8601091e007c02580030702116430c805517a218a459d81dd0e6a1bd4603821d080a04d43a680310fbe1fc435284ad04ca2c7a02ac9b313aa010c254831b0181012e49d89331e6624ba01ec645007a000401080030702116402b89d113de117c5168c7b0c522cec405874d010213c435287e5105222ca01ec001127624cc8188936806700bc333806d11fe2b2c02e8086803b0064005803d0162000c4e689bd004e07ac4e0801d006500f60058019000600ee0908027000a07ac01d8d4f08361c1a00cc0190b1200ae001804700020b5c04f4019883e002c00180730056025c00c402b801600a60018073001f000c01580470002024c031840f1d7e08ac00683508017003c0d5802903be002c0f886fd02be098400183810532082c59d8c0717a21cd409a81850fbe05c4007802903be002c13081ab180e))) (q (q (ReplayFast.packedGroup 4 0x1e04b8005800200144d180070012002e00080270561001e00080030af60016003800b000a011c0318ebf00be03b40274005800a00044c6800b1392001c4fe862114260034502811f1e3e27642be80a4801b018c3b780b680170f9c003400991f6000a003c001000a000c4f9841f14263f2c00b400580022252001c1e30003001400381ab00060e0401581df08b200040df823b05820a141fd800903e2099c13186290d3614cc09a87df0fe236ec58940098006008c1104001800a06ac00580070056077c0e4800103aa00240f88735080a11643148c0701021f6c5e881dd026a1fc424f8b3b041607d403381a504da06d4178822d1aca19942ba81010462030c65840098e2206ac01581df08b2000c01381c9035601040d64007800a006c001800b000e00140d5803b036a123c1784007812e002a002c007000a002c000802b0266000c05a8353005e135403b4007800a002c0038353001600040018133005e02d403b83a7092a2b3a003c00306a60004023807300de103c75f8a23001e00341648160800b001c0028adf00123bd4620857d00263ea47c680f1141e15c425d871b030e1804478852880272b7c2c484f5052a2e940158013003e07cc6738a028013001c00480f10016000c008c3e90042106420d85c9002100260058029000a) (ReplayFast.packedGroup 2 0x1c0008a1300120252005c0050002081a004c0050002081c05e8001000e01144f94007800a000450540058002001400489a30016001a004c001000e0144002c003000226347f88001000a001e08f8008800b000400286e11426003400088e0800b001c00286bb0d120f34031807b00c20212004c74d0005)) (q (ReplayFast.packedGroup 1 0xc005800d0972001c4ad8bdd0169001e00180050002001c00684b914261bac0048b5913450036000800f13e60034008800a801f001c0008044801b) (ReplayFast.packedGroup 0 0x50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464015 : (runProg 6 (evenMask 217) (s2464015,get4 s2464015 0) p2464015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h44 h45 h51 h52 h58 h59 h61 h64 h91 h110 h122 h123 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u142 := (R Z3452 u207 207)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2464015 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3602,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,(R Z4152 u127 127),Z873,Z873⟩,Z1538,Z2435⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3921 u45 45),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1057,Z1716,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u91 Z512 91),Z3994,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1207,Z1905,(R u51 Z2824 51)⟩,⟨⟨(R u7 Z703 7),(R Z4080 u107 107),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,(R u57 Z2074 57),Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3661,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u51 Z911 51),Z1589,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3939,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1099 70),Z1748,Z2760⟩,⟨⟨Z566,Z4012,Z566,Z566⟩,Z1277,(R u70 Z1950 70),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z743,Z4098,Z743,Z743⟩,(R Z1478 u125 125),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3811,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z976 u52 52) u148 148),Z1627,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z424,Z3958,Z424,Z424⟩,(R u71 Z1139 71),Z1806,Z2783⟩,⟨⟨Z616,Z4030,Z616,Z616⟩,(R u91 Z1354 91),(R u71 Z1997 71),Z2911⟩,⟨⟨Z778,Z4115,Z778,Z778⟩,Z1496,(R u110 Z2356 110),Z3445⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3903,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1019,(R Z1661 u161 161),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z457,Z3976,Z457,Z457⟩,Z1176,Z1850,Z2806⟩,⟨⟨(R u70 Z664 70),Z4049,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1392,Z2034,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z821 65),(R Z4133 u45 45),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1518,(R u110 Z2377 110),Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3609,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,(R Z4161 u127 127),Z880,Z880⟩,Z1550,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨(R u71 Z308 71),Z3925,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1069 6),Z1722,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z529,(R Z3998 u45 45),Z529,Z529⟩,Z1214,(R u6 Z1918 6),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨(R u71 Z714 71),Z4085,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1442,Z2117,Z3325⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3670,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u91 Z929 91),Z1601,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z368,Z3944,Z368,Z368⟩,Z1105,(R u51 Z1754 51),Z2765⟩,⟨⟨Z576,Z4016,Z576,Z576⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1967 7),Z2896⟩,⟨⟨Z751,Z4102,Z751,Z751⟩,Z1482,Z2262,Z3388⟩⟩,⟨⟨⟨Z164,Z3823,Z164,Z164⟩,Z981,Z1636,Z2580⟩,⟨⟨Z433,(R Z3962 u45 45),Z433,Z433⟩,(R u71 Z1148 71),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2787⟩,⟨⟨Z625,Z4035,Z625,Z625⟩,(R u91 Z1365 91),(R u71 Z2003 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z787,(R Z4120 u124 124),Z787,Z787⟩,Z1502,(R u110 Z2360 110),Z3472⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3907,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1028 u5 5),(R (R Z1687 u105 105) u113 113),Z2689⟩,⟨⟨Z466,Z3980,Z466,Z466⟩,Z1186,(R (R Z1878 u5 5) u45 45),Z2810⟩,⟨⟨(R u70 Z673 70),(R Z4053 u107 107),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1396 u27 27),Z2042,Z3304⟩,⟨⟨Z845,(R Z4138 u45 45),Z845,Z845⟩,Z1523,Z2388,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,(R Z4165 u124 124),Z889,Z889⟩,Z1562,(R u110 Z2463 110)⟩,⟨⟨(R u71 Z312 71),Z3931,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1076 6),Z1731,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z538,Z4002,Z538,Z538⟩,(R u57 Z1234 57),(R u70 Z1935 70),Z2859⟩,⟨⟨(R u71 Z723 71),(R Z4089 u127 127),(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3352⟩⟩,⟨⟨⟨Z88,Z3696,Z88,Z88⟩,Z953,(R (R Z1613 u64 64) u160 160),(R u57 Z2506 57)⟩,⟨⟨(R u1 Z379 1),Z3948,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1120 7),Z1768,Z2770⟩,⟨⟨Z580,Z4021,Z580,Z580⟩,Z1306,(R u7 Z1974 7),Z2903⟩,⟨⟨Z760,Z4106,Z760,Z760⟩,Z1486,(R (R Z2272 u107 107) u124 124),Z3415⟩⟩,⟨⟨⟨Z190,Z3868,Z190,Z190⟩,Z995,Z1640,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z442,Z3966,Z442,Z442⟩,(R u71 Z1155 71),Z1833,Z2792⟩,⟨⟨(R u6 Z635 6),(R Z4039 u45 45),(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 (R Z1369 u89 89) 91),Z2016,(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u1 Z798 1),(R Z4124 u107 107),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1509,(R u110 Z2365 110),Z3491⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3913,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1037,Z1698,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z473,Z3984,Z473,Z473⟩,Z1191,Z1884,Z2814⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4058,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R u91 Z1406 91),Z2049,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z856,Z4143,Z856,Z856⟩,Z1529,Z2399,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,Z896,(R u91 Z1571 91),(R u110 Z2475 110)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3935,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1091 70),Z1742,Z2756⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4008,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1271,(R u70 Z1944 70),Z2875⟩,⟨⟨(R u71 Z730 71),(R Z4093 u45 45),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,(R (R Z2167 u105 105) u122 122),Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z963,Z1617,Z2551⟩,⟨⟨(R u65 Z399 65),Z3954,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1127 7),(R (R Z1798 u107 107) u115 115),Z2778⟩,⟨⟨Z607,Z4025,Z607,Z607⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1988 71),Z2907⟩,⟨⟨Z771,Z4111,Z771,Z771⟩,Z1491,(R u110 Z2306 110),Z3425⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3899,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1002,(R u1 Z1650 1),(R u51 Z2613 51)⟩,⟨⟨Z450,Z3972,Z450,Z450⟩,Z1168,Z1846,Z2797⟩,⟨⟨(R u6 Z647 6),Z4044,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1388,Z2023,(R u110 Z3200 110)⟩,⟨⟨(R u1 Z806 1),(R (R Z4129 u107 107) u124 124),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1513,(R u110 Z2369 110),Z3501⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3917,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1048,Z1705,Z2704⟩,⟨⟨(R Z495 u27 27),Z3990,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1198,Z1892,(R u51 Z2819 51)⟩,⟨⟨(R u7 Z695 7),(R Z4062 u127 127),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1413,Z2061,Z3317⟩,⟨⟨Z866,Z4148,Z866,Z866⟩,Z1533,Z2410,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3603,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,Z4158,Z875,Z875⟩,Z1543,Z2444⟩,⟨⟨(R u71 Z301 71),(R Z3922 u45 45),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1060 6),Z1718,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R Z522 u107 107),(R Z3995 u107 107),(R Z522 u107 107),(R Z522 u107 107)⟩,Z1210,(R u6 Z1909 6),Z2830⟩,⟨⟨(R u7 Z704 7),(R Z4081 u45 45),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1429,(R u57 Z2078 57),Z3322⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3663,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z919 u27 27),Z1590,(R u57 Z2493 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3940,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1100 70),(R u51 Z1749 51),Z2761⟩,⟨⟨Z569,(R Z4013 u127 127),Z569,Z569⟩,Z1280,(R u110 (R u70 Z1951 70) 110),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z745,(R Z4099 u124 124),Z745,Z745⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3384⟩⟩,⟨⟨⟨Z161,Z3813,Z161,Z161⟩,(R (R Z977 u52 52) u148 148),Z1629,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z425,(R Z3959 u107 107),Z425,Z425⟩,(R u71 Z1142 71),Z1812,Z2784⟩,⟨⟨Z618,(R Z4031 u127 127),Z618,Z618⟩,(R u123 (R u91 Z1355 91) 123),(R u71 Z1999 71),(R u57 Z2926 57)⟩,⟨⟨Z781,Z4116,Z781,Z781⟩,Z1497,(R u110 Z2357 110),Z3446⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3904,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1022,(R u65 Z1670 65),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨Z459,(R Z3977 u127 127),Z459,Z459⟩,Z1178,Z1851,(R u51 Z2807 51)⟩,⟨⟨(R u70 Z667 70),Z4050,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1393,Z2035,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z824 65),(R Z4135 u45 45),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1519,(R u110 Z2381 110),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3610,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,(R Z4162 u124 124),Z882,Z882⟩,(R Z1555 u27 27),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z309 71),Z3926,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1071 6),Z1725,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z530,Z3999,Z530,Z530⟩,(R u57 Z1223 57),(R u6 Z1921 6),(R (R Z2854 u115 115) u127 127)⟩,⟨⟨(R u71 Z717 71),Z4086,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1450 u61 61) u157 157),Z2126,Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3689,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z947 u115 115),(R (R Z1609 u64 64) u160 160),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u1 Z370 1),Z3945,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1110,Z1757,Z2766⟩,⟨⟨Z577,Z4018,Z577,Z577⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1968 7),Z2900⟩,⟨⟨Z752,(R Z4103 u107 107),Z752,Z752⟩,Z1483,Z2264,Z3390⟩⟩,⟨⟨⟨Z187,Z3825,Z187,Z187⟩,Z984,Z1637,Z2583⟩,⟨⟨Z434,Z3963,Z434,Z434⟩,(R u71 Z1150 71),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2788⟩,⟨⟨(R Z627 u69 69),Z4036,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u123 (R u91 Z1366 91) 123),(R u71 Z2004 71),Z3158⟩,⟨⟨Z789,Z4121,Z789,Z789⟩,Z1505,(R u110 Z2361 110),Z3473⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3908,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1032,Z1693,Z2692⟩,⟨⟨Z468,Z3981,Z468,Z468⟩,Z1187,Z1879,(R u51 Z2811 51)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),(R Z4054 u45 45),(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R u91 Z1402 91),Z2043,Z3305⟩,⟨⟨Z847,(R (R Z4139 u45 45) u127 127),Z847,Z847⟩,Z1525,Z2389,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,(R (R Z4166 u124 124) u127 127),Z892,Z892⟩,Z1563,(R u110 Z2464 110)⟩,⟨⟨(R u71 Z313 71),Z3932,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1077 6),Z1733,Z2753⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4005,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 Z1235 57),(R u70 Z1938 70),Z2862⟩,⟨⟨(R u71 Z726 71),Z4090,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3703,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z957,Z1614,Z2541⟩,⟨⟨(R u1 Z382 1),Z3951,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1122 7),Z1773,Z2771⟩,⟨⟨Z583,(R Z4022 u107 107),Z583,Z583⟩,Z1312,(R u7 Z1976 7),Z2904⟩,⟨⟨Z761,Z4108,Z761,Z761⟩,Z1487,(R (R Z2273 u107 107) u124 124),Z3417⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3895,(R u6 Z255 6),(R u6 Z255 6)⟩,Z998,(R u1 Z1644 1),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z443,Z3969,Z443,Z443⟩,(R u71 Z1156 71),Z1837,Z2793⟩,⟨⟨(R u6 Z638 6),Z4040,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1375,Z2017,(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190)⟩,⟨⟨(R u1 Z800 1),(R Z4125 u107 107),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1510,(R u110 Z2366 110),Z3495⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3914,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1039,Z1699,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z474,Z3987,Z474,Z474⟩,Z1193,Z1886,Z2815⟩,⟨⟨Z686,Z4059,Z686,Z686⟩,(R u91 Z1407 91),Z2051,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z858,(R Z4144 u124 124),Z858,Z858⟩,Z1530,Z2401,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3644,(R u65 Z33 65),(R u65 Z33 65)⟩,Z898,(R u91 Z1572 91),(R u110 Z2476 110)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3936,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1093 70),Z1744,Z2757⟩,⟨⟨Z554,(R Z4009 u124 124),Z554,Z554⟩,Z1272,(R u110 (R u70 Z1946 70) 110),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u71 Z732 71),Z4094,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1468,Z2181,Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z972 u148 148),Z1618,Z2560⟩,⟨⟨(R u65 Z405 65),Z3955,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1129 7),Z1799,Z2780⟩,⟨⟨Z609,Z4027,Z609,Z609⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1991 71),Z2908⟩,⟨⟨Z772,(R Z4112 u127 127),Z772,Z772⟩,Z1492,(R u110 Z2311 110),Z3427⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3900,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1003,(R u1 Z1653 1),(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z451,(R Z3973 u124 124),Z451,Z451⟩,Z1170,Z1847,Z2802⟩,⟨⟨(R u6 Z650 6),(R Z4045 u124 124),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1389,Z2025,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u1 Z808 1),(R Z4130 u107 107),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1514,(R u110 Z2371 110),Z3505⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3918,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1051 u69 69),Z1707,Z2707⟩,⟨⟨(R Z500 u27 27),Z3991,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1200,Z1895,Z2820⟩,⟨⟨(R u7 Z697 7),Z4077,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1415,Z2063,Z3318⟩,⟨⟨Z868,Z4149,Z868,Z868⟩,Z1534,Z2412,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3606,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z876,(R Z4159 u124 124),Z876,Z876⟩,Z1544,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u71 Z302 71),Z3923,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1063 6),Z1720,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z527,(R Z3996 u107 107),Z527,Z527⟩,Z1212,(R u6 Z1912 6),Z2835⟩,⟨⟨(R u7 Z706 7),Z4082,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1430,(R u57 Z2080 57),Z3323⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3665,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z925,Z1593,(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3941,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1102 70),Z1751,Z2762⟩,⟨⟨Z574,(R Z4014 u127 127),Z574,Z574⟩,Z1281,Z1958,Z2890⟩,⟨⟨Z746,Z4100,Z746,Z746⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3385⟩⟩,⟨⟨⟨Z162,Z3816,Z162,Z162⟩,Z978,Z1634,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z428,(R Z3960 u107 107),Z428,Z428⟩,(R u71 Z1144 71),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2785⟩,⟨⟨Z619,Z4032,Z619,Z619⟩,(R u123 (R u91 Z1357 91) 123),(R u71 Z2000 71),(R u57 Z2927 57)⟩,⟨⟨Z784,Z4118,Z784,Z784⟩,Z1499,(R u110 Z2358 110),Z3469⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3905,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1025 u5 5),(R u65 Z1673 65),Z2685⟩,⟨⟨Z460,(R Z3978 u127 127),Z460,Z460⟩,Z1181,(R (R Z1874 u5 5) u45 45),Z2808⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4051,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1394,Z2038,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z830 65),(R Z4136 u45 45),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1520,Z2382,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3611,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z4163,Z884,Z884⟩,(R Z1560 u27 27),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u71 Z310 71),Z3929,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1073 6),Z1727,(R Z2750 u125 125)⟩,⟨⟨Z532,Z4000,Z532,Z532⟩,(R u57 Z1225 57),(R u6 Z1924 6),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R u71 Z720 71),(R Z4087 u124 124),(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3690,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z951,(R (R Z1610 u64 64) u160 160),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u1 Z373 1),Z3946,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1116 7),(R u51 Z1760 51),Z2767⟩,⟨⟨Z578,Z4019,Z578,Z578⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1971 7),Z2901⟩,⟨⟨Z755,(R Z4104 u45 45),Z755,Z755⟩,Z1484,Z2267,Z3412⟩⟩,⟨⟨⟨Z188,Z3854,Z188,Z188⟩,Z990,Z1638,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z437,Z3964,Z437,Z437⟩,(R u71 Z1152 71),Z1827,Z2790⟩,⟨⟨(R Z628 u69 69),Z4037,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u123 (R u91 Z1367 91) 123),Z2005,(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z792,(R Z4122 u127 127),Z792,Z792⟩,Z1506,(R u110 Z2362 110),Z3488⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3911,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1034,Z1695,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨Z469,Z3982,Z469,Z469⟩,Z1189,Z1881,(R u51 Z2812 51)⟩,⟨⟨(R u70 Z676 70),Z4055,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1403 91),Z2045,Z3306⟩,⟨⟨Z849,Z4140,Z849,Z849⟩,Z1526,Z2390,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,(R Z4167 u127 127),Z894,Z894⟩,(R u91 Z1565 91),(R u110 Z2473 110)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3933 u124 124),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1086 70),Z1736,Z2754⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4006,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R Z1237 u27 27),(R u110 (R u70 Z1940 70) 110),Z2863⟩,⟨⟨(R u71 Z727 71),Z4091,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1456,(R u110 Z2154 110),Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3750,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z959,Z1615,Z2547⟩,⟨⟨(R u1 Z383 1),Z3952,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1124 7),(R (R Z1796 u107 107) u115 115),Z2776⟩,⟨⟨(R (R Z602 u5 5) u45 45),(R Z4023 u45 45),(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R Z1316 u89 89),(R u7 Z1977 7),Z2905⟩,⟨⟨Z763,Z4109,Z763,Z763⟩,Z1488,(R (R Z2274 u107 107) u124 124),Z3422⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3896,(R u6 Z256 6),(R u6 Z256 6)⟩,Z999,(R u1 Z1647 1),(R Z2593 u122 122)⟩,⟨⟨Z446,Z3970,Z446,Z446⟩,Z1158,Z1839,Z2794⟩,⟨⟨(R u6 Z641 6),Z4041,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1386,Z2019,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨(R u1 Z802 1),(R Z4127 u107 107),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1511,(R u110 Z2367 110),Z3498⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3915,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1043,Z1701,Z2700⟩,⟨⟨Z478,Z3988,Z478,Z478⟩,Z1194,Z1889,(R u51 Z2817 51)⟩,⟨⟨(R u7 Z691 7),(R Z4060 u124 124),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1409 91),Z2054,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z860,Z4145,Z860,Z860⟩,Z1531,(R Z2404 u45 45),Z3560⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3645,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u51 Z902 51),(R Z1584 u127 127),(R u110 Z2477 110)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3937 u127 127),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1095 70),Z1745,Z2758⟩,⟨⟨Z557,(R Z4010 u124 124),Z557,Z557⟩,Z1274,(R u70 Z1947 70),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z735,Z4095,Z735,Z735⟩,(R (R Z1476 u89 89) u125 125),Z2188,Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z973 u52 52) u148 148),Z1620,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3956,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1130 7),Z1800,Z2781⟩,⟨⟨Z612,Z4028,Z612,Z612⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1993 71),Z2909⟩,⟨⟨Z775,(R Z4113 u107 107),Z775,Z775⟩,Z1493,Z2317,Z3441⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3901,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1004,(R u1 Z1655 1),(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z453,(R Z3974 u124 124),Z453,Z453⟩,Z1172,Z1848,Z2803⟩,⟨⟨(R (R Z656 u46 46) u142 142),Z4046,(R (R Z656 u46 46) u142 142),(R (R Z656 u46 46) u142 142)⟩,Z1390,Z2028,Z3231⟩,⟨⟨(R u1 Z811 1),(R (R Z4131 u107 107) u127 127),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1516,(R u110 Z2372 110),Z3517⟩⟩,⟨⟨⟨(R u7 Z293 7),(R Z3919 u107 107),(R u7 Z293 7),(R u7 Z293 7)⟩,(R Z1053 u69 69),Z1710,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u91 Z503 91),Z3992,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1202,(R Z1900 u69 69),Z2821⟩,⟨⟨(R u7 Z700 7),Z4078,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1418,(R u57 Z2067 57),Z3319⟩,⟨⟨Z870,(R Z4150 u124 124),Z870,Z870⟩,Z1536,(R (R Z2433 u107 107) u127 127),Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3608,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z4160,Z878,Z878⟩,Z1549,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u71 Z303 71),Z3924,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1067 6),Z1721,Z2742⟩,⟨⟨Z528,(R Z3997 u45 45),Z528,Z528⟩,Z1213,(R u6 Z1915 6),Z2836⟩,⟨⟨(R Z709 u143 143),Z4083,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1439,(R Z2086 u45 45),Z3324⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3668,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u91 Z926 91),Z1595,(R u57 Z2497 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3942,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1103 70),(R u51 Z1752 51),Z2764⟩,⟨⟨Z575,Z4015,Z575,Z575⟩,Z1286,(R u7 Z1965 7),Z2892⟩,⟨⟨Z749,(R Z4101 u127 127),Z749,Z749⟩,Z1481,Z2260,Z3386⟩⟩,⟨⟨⟨Z163,Z3817,Z163,Z163⟩,Z980,Z1635,Z2579⟩,⟨⟨Z431,(R Z3961 u45 45),Z431,Z431⟩,(R u71 Z1146 71),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2786⟩,⟨⟨Z622,Z4034,Z622,Z622⟩,(R u123 (R u91 Z1358 91) 123),(R u71 Z2002 71),(R u57 Z2928 57)⟩,⟨⟨Z786,Z4119,Z786,Z786⟩,Z1500,(R u110 Z2359 110),Z3470⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3906,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1027 u5 5),(R u65 Z1679 65),Z2686⟩,⟨⟨Z463,Z3979,Z463,Z463⟩,Z1184,(R (R Z1876 u5 5) u45 45),Z2809⟩,⟨⟨(R u70 Z670 70),Z4052,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1395,Z2039,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R (R Z4137 u45 45) u124 124),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1522,Z2387,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,(R Z4164 u127 127),Z886,Z886⟩,(R u91 Z1561 91),(R u110 Z2462 110)⟩,⟨⟨(R u71 Z311 71),Z3930,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1074 6),Z1730,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z535,Z4001,Z535,Z535⟩,(R u57 Z1226 57),(R (R Z1926 u46 46) u166 166),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u71 Z721 71),Z4088,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3351⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3691,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z952,(R (R Z1612 u64 64) u160 160),(R u57 Z2505 57)⟩,⟨⟨(R u1 Z376 1),Z3947,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1118 7),(R u51 Z1763 51),Z2768⟩,⟨⟨Z579,Z4020,Z579,Z579⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1973 7),Z2902⟩,⟨⟨Z758,Z4105,Z758,Z758⟩,Z1485,(R (R Z2270 u107 107) u124 124),Z3413⟩⟩,⟨⟨⟨Z189,Z3866,Z189,Z189⟩,Z992,Z1639,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z440,Z3965,Z440,Z440⟩,(R u71 Z1153 71),Z1828,Z2791⟩,⟨⟨Z633,(R Z4038 u107 107),Z633,Z633⟩,(R u123 (R u91 Z1368 91) 123),Z2011,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u1 Z795 1),(R (R Z4123 u45 45) u107 107),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1508,(R u110 Z2363 110),Z3489⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3912,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1035,Z1696,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z472,Z3983,Z472,Z472⟩,Z1190,Z1883,(R u51 Z2813 51)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4056,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R u91 Z1404 91),Z2048,Z3310⟩,⟨⟨Z854,Z4142,Z854,Z854⟩,Z1528,Z2392,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,Z895,(R u91 Z1566 91),(R u110 Z2474 110)⟩,⟨⟨Z315,(R Z3934 u124 124),Z315,Z315⟩,(R u70 Z1089 70),Z1741,Z2755⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4007,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1269,(R u70 Z1941 70),Z2869⟩,⟨⟨(R u71 Z729 71),(R Z4092 u107 107),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1457,(R u110 Z2161 110),Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3752,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z962,Z1616,Z2548⟩,⟨⟨(R u65 Z396 65),Z3953,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1126 7),(R (R Z1797 u107 107) u115 115),Z2777⟩,⟨⟨(R (R Z605 u5 5) u45 45),Z4024,(R (R Z605 u5 5) u45 45),(R (R Z605 u5 5) u45 45)⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1978 7),Z2906⟩,⟨⟨Z766,(R Z4110 u124 124),Z766,Z766⟩,Z1490,(R u110 Z2304 110),Z3424⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3897,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1001,(R u1 Z1649 1),(R u51 Z2606 51)⟩,⟨⟨Z448,Z3971,Z448,Z448⟩,Z1163,Z1841,Z2796⟩,⟨⟨(R u6 Z644 6),Z4043,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1387,Z2022,(R u110 Z3198 110)⟩,⟨⟨(R u1 Z804 1),(R Z4128 u107 107),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1512,(R u110 Z2368 110),Z3500⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3916,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1045,Z1704,Z2703⟩,⟨⟨Z481,Z3989,Z481,Z481⟩,Z1196,Z1890,(R u51 Z2818 51)⟩,⟨⟨(R u7 Z694 7),Z4061,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1412,Z2059,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z863,(R Z4146 u127 127),Z863,Z863⟩,Z1532,(R Z2406 u45 45),Z3581⟩⟩⟩,⟨⟨⟨⟨Z35,Z3651,Z35,Z35⟩,(R u51 Z905 51),Z1587,Z2486⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3938 u127 127),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1097 70),Z1746,Z2759⟩,⟨⟨Z558,Z4011,Z558,Z558⟩,Z1275,(R u110 (R u70 Z1949 70) 110),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z739,Z4097,Z739,Z739⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3810,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z975 u52 52) u148 148),Z1622,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z421,Z3957,Z421,Z421⟩,(R Z1132 u151 151),Z1803,Z2782⟩,⟨⟨Z613,(R Z4029 u124 124),Z613,Z613⟩,(R Z1321 u122 122),(R u71 Z1994 71),Z2910⟩,⟨⟨Z777,(R Z4114 u45 45),Z777,Z777⟩,Z1494,(R (R Z2328 u105 105) u125 125),Z3443⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3902,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1005,(R u1 Z1656 1),(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z454,Z3975,Z454,Z454⟩,Z1174,Z1849,Z2804⟩,⟨⟨(R u70 Z661 70),(R Z4047 u127 127),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1391,Z2033,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨(R Z814 u145 145),(R Z4132 u45 45),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1517,(R u110 Z2374 110),Z3519⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3920 u107 107),(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1056 u69 69),Z1715,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u91 Z506 91),Z3993,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1204,(R Z1901 u69 69),(R u51 Z2823 51)⟩,⟨⟨(R u7 Z701 7),Z4079,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1427 u124 124),(R u57 Z2072 57),Z3320⟩,⟨⟨Z872,Z4151,Z872,Z872⟩,Z1537,(R (R Z2434 u107 107) u127 127),Z3598⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464015 ok2464015)
