import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2437587 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139104127590605) (lf 286739) (lf 286739)) (node (lf 819750800968704162) (lf 100066832859176) (lf 819750800968704162) (lf 819750800968704162)) (lf 69823350956087) (lf 6510288969)) (node (node (lf 99516339626131) (lf 132507057856689) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315365933) (lf 123158724870216) (lf 7315365933) (lf 7315365933)) (lf 13624713411) (lf 140202833862863)) (node (node (lf 120409073901723) (lf 1157564759124345024) (lf 120409073901723) (lf 120409073901723)) (lf 3691405331) (lf 110514274869385) (lf 128108474425509)) (node (node (lf 2885984291) (lf 3178809) (lf 2885984291) (lf 2885984291)) (lf 3825541145) (lf 13893198023) (lf 132506789388489))) (node (node (node (lf 13423149193) (lf 69826572574799) (lf 13423149193) (lf 13423149193)) (node (lf 128104447402149) (lf 105565196386356) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117051) (lf 51683154018330)) (node (node (lf 87421443301523) (lf 6577340466) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468971) (lf 1785946) (lf 7449468971) (lf 7449468971)) (lf 55530505183301) (lf 53332220182560)) (node (node (lf 1319069) (lf 3326217) (lf 1319069) (lf 1319069)) (lf 101716973625493) (lf 1663051) (lf 61029808136231)) (node (node (lf 55528088969251) (lf 3211591) (lf 55528088969251) (lf 55528088969251)) (lf 864792845361676440) (lf 12396716473473078771788) (lf 495455339820105770))) (node (node (node (lf 13825851550) (lf 140203907735783) (lf 13825851550) (lf 13825851550)) (node (lf 8560118009301034107016) (lf 123157516910646) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588751483038) (lf 15101288605)) (node (node (lf 84122774184073) (lf 17181941996) (lf 84122774184073) (lf 84122774184073)) (node (lf 1450033) (lf 138553498501216) (lf 1450033) (lf 1450033)) (lf 954875284611965122) (lf 7181475939)) (node (node (lf 14966595743) (lf 3277077) (lf 14966595743) (lf 14966595743)) (lf 105015777091735) (lf 1053955576194228418) (lf 9076870068535266394278)) (node (node (lf 99517413531813) (lf 3342687) (lf 99517413531813) (lf 99517413531813)) (lf 279255615845777434) (lf 5704933395) (lf 68727060930667))) (node (node (node (lf 945840594210685075) (lf 9372026984762097385646) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 129205167055019) (lf 131953878499386) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744801) (lf 1135030266031079580)) (node (node (lf 7969822186296669536392) (lf 1153061708850118878) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132503030849705) (lf 139654889193596) (lf 132503030849705) (lf 132503030849705)) (lf 126457260597442) (lf 15772442819)) (node (node (lf 10625612834976808796184) (lf 3309861) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 3825655861) (lf 1941709) (lf 7584161893)) (node (node (lf 56628003266595) (lf 92369177608216) (lf 56628003266595) (lf 56628003266595)) (lf 35738221977645) (lf 48384216432660) (lf 110016824881924623630434348)))) (node (node (node (node (lf 1335443) (lf 8855504637150434525356) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652258) (lf 116559507521576) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 34638576148511) (lf 123709622493385)) (node (node (lf 117108525703317) (lf 141303419314385) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218155) (lf 131954818023496) (lf 15906218155) (lf 15906218155)) (lf 14161600707) (lf 1144037465621479630)) (node (node (lf 981886983818403986) (lf 3162371) (lf 981886983818403986) (lf 981886983818403986)) (lf 1482805) (lf 128106595147913) (lf 130307766132901)) (node (node (lf 3422871587) (lf 3195197) (lf 3422871587) (lf 3422871587)) (lf 101717107974297) (lf 16040714439) (lf 1080992019110461640))) (node (node (node (lf 147339658756124) (lf 61030076833839) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716705222821) (lf 123157382692916) (lf 101716705222821) (lf 101716705222821)) (lf 140200686117039) (lf 14967070923)) (node (node (lf 86871620378770) (lf 16510632146) (lf 86871620378770) (lf 86871620378770)) (node (lf 4058562945784431853606) (lf 1917034) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 11953940561512800755778) (lf 123710025113761)) (node (node (lf 2214846487) (lf 3260685) (lf 2214846487) (lf 2214846487)) (lf 12148048020) (lf 12175256455500821782594) (lf 495453140528185382)) (node (node (lf 55528357437477) (lf 3195211) (lf 55528357437477) (lf 55528357437477)) (lf 34638710399003) (lf 132505178595529) (lf 130307900137643))) (node (node (node (lf 3422724115) (lf 140203907735727) (lf 3422724115) (lf 3422724115)) (node (lf 58827831861283) (lf 131953610063926) (lf 58827831861283) (lf 58827831861283)) (lf 35738356260897) (lf 16980336845)) (node (node (lf 101715631349911) (lf 8523726910) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737416605737) (lf 131956697071716) (lf 35737416605737) (lf 35737416605737)) (lf 1026937276964864197) (lf 6913024067)) (node (node (lf 12819095703) (lf 3277079) (lf 12819095703) (lf 12819095703)) (lf 105015642742935) (lf 5436448837) (lf 9076870067985174806694)) (node (node (lf 810742502202319010) (lf 3178861) (lf 810742502202319010) (lf 810742502202319010)) (lf 104466155389082) (lf 14698586323) (lf 59930565189709))) (node (node (node (lf 46731190509587) (lf 62129856946225) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053944579064430763) (lf 116561118134336) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1153027620231053472) (lf 53332690034767)) (node (node (lf 50031738724379) (lf 1148553160883421374) (lf 50031738724379) (lf 50031738724379)) (lf 132504104607917) (lf 44535120453701) (lf 59930162520133)) (node (node (lf 106113677910169) (lf 3162411) (lf 106113677910169) (lf 106113677910169)) (lf 31339772715033) (lf 6376005711) (lf 7047258153)) (node (node (lf 10847144907794660253730) (lf 105563317338136) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 68723839311901) (lf 14564368581) (lf 132507057873101)))) (node (node (node (node (lf 1122313) (lf 1957999) (lf 1122313) (lf 1122313)) (node (lf 2066251531580122365960) (lf 125355600674856) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 69823216672815) (lf 123159866671304)) (node (node (lf 954848893111279762) (lf 9445818464107210014896) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1062946280693907620) (lf 119860995244116) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 8338874188302428700867) (lf 1144036915530023070)) (node (node (lf 4093878299) (lf 3227907) (lf 4093878299) (lf 4093878299)) (lf 29140480991253) (lf 128106595131529) (lf 1062977070778040484)) (node (node (lf 11476967587) (lf 3277119) (lf 11476967587) (lf 11476967587)) (lf 106115288703145) (lf 53331750412361) (lf 1080992018976014504))) (node (node (node (lf 13691617436) (lf 69826438291503) (lf 13691617436) (lf 13691617436)) (node (lf 128104447385737) (lf 131953475846196) (lf 128104447385737) (lf 128104447385737)) (lf 140200551866551) (lf 14698504347)) (node (node (lf 1253401) (lf 139654554501302) (lf 1253401) (lf 1253401)) (node (lf 16040468655) (lf 123159932829786) (lf 16040468655) (lf 16040468655)) (lf 125907571876035) (lf 17248821457)) (node (node (lf 4228112411) (lf 3211535) (lf 4228112411) (lf 4228112411)) (lf 30239992635415) (lf 120410282221763) (lf 135805726957799)) (node (node (lf 10773348923201055662114) (lf 3178833) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 34638576115755) (lf 132506252353741) (lf 129207851638955))) (node (node (node (lf 3422773267) (lf 140203773485263) (lf 3422773267) (lf 3422773267)) (node (lf 96218878664867) (lf 109963645616186) (lf 96218878664867) (lf 96218878664867)) (lf 292768064666533920) (lf 15101239453)) (node (node (lf 88520954912905) (lf 141304358953183) (lf 88520954912905) (lf 88520954912905)) (node (lf 11215908654132681343016) (lf 131956831289446) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 56630151012419) (lf 106993846205060452603936802)) (node (node (lf 1318945) (lf 3277083) (lf 1318945) (lf 1318945)) (lf 1107989974287311014) (lf 13758980293) (lf 57731273498697)) (node (node (lf 1026919682631073957) (lf 3342701) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738222026797) (lf 14698569875) (lf 68727060930661))) (node (node (node (lf 46732801155093) (lf 508967238012370992) (lf 46732801155093) (lf 46732801155093)) (node (lf 3020251173) (lf 125357211287616) (lf 3020251173) (lf 3020251173)) (lf 4765294659) (lf 69825498701855)) (node (node (lf 10404368998033204142098) (lf 141304358904033) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1080969475564880044) (lf 44535120437257) (lf 59930162274341)) (node (node (lf 123708011454621) (lf 3309867) (lf 123708011454621) (lf 123708011454621)) (lf 35737953542169) (lf 7449731147) (lf 62129453998121)) (node (node (lf 127004935774371) (lf 123155503644696) (lf 127004935774371) (lf 127004935774371)) (lf 95509714830349899919622172) (lf 972894631594852500) (lf 130307900350637)))) (node (node (node (node (lf 145140367032329) (lf 62129856929839) (lf 145140367032329) (lf 145140367032329)) (node (lf 3837174995301750308872) (lf 138549740404776) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 96114251522628260181950494) (lf 1794139)) (node (node (lf 30238247673875) (lf 9445818463007429755056) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228259887) (lf 128657088397396) (lf 4228259887) (lf 4228259887)) (lf 46734412128323) (lf 53332622901328)) (node (node (lf 10805813403) (lf 3350935) (lf 10805813403) (lf 10805813403)) (lf 270246767524986916) (lf 8560226109437932765320) (lf 1892455)) (node (node (lf 15235113123) (lf 3195205) (lf 15235113123) (lf 15235113123)) (lf 864792845495992488) (lf 62128917192781) (lf 59930565173323))) (node (node (node (lf 148439304618014) (lf 132507192090855) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118009301034123428) (lf 105565330604086) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551833759) (lf 999919527894007962)) (node (node (lf 3246879172297385738248) (lf 1024060) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 12819226791) (lf 125359358771296) (lf 12819226791) (lf 12819226791)) (lf 117111747322053) (lf 141302345375905)) (node (node (lf 6375858207) (lf 3326223) (lf 6375858207) (lf 6375858207)) (lf 252231819058266134) (lf 129206509461699) (lf 131407143526599)) (node (node (lf 125905424130211) (lf 3277139) (lf 125905424130211) (lf 125905424130211)) (lf 279256166205636650) (lf 1080987069898653896) (lf 1062978719843958954))) (node (node (node (lf 14161191059) (lf 9372026984762366017742) (lf 14161191059) (lf 14161191059)) (node (lf 129204227498147) (lf 123157785346106) (lf 129204227498147) (lf 129204227498147)) (lf 106115691389089) (lf 16980287645)) (node (node (lf 119309428007061) (lf 141304358756543) (lf 119309428007061) (lf 119309428007061)) (node (lf 97318524526761) (lf 138554169589866) (lf 97318524526761) (lf 97318524526761)) (lf 127007083520195) (lf 15369789603)) (node (node (lf 35736342732825) (lf 3293473) (lf 35736342732825) (lf 35736342732825)) (lf 1515577) (lf 1712333) (lf 62129454243881)) (node (node (lf 30239724216359) (lf 3342703) (lf 30239724216359) (lf 30239724216359)) (lf 33539064504349) (lf 48384216547396) (lf 68727060930605))) (node (node (node (lf 10182981059645553156114) (lf 132507192107185) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4094042157) (lf 138551351017536) (lf 4094042157) (lf 4094042157)) (lf 5033746499) (lf 12913288357382577569822)) (node (node (lf 120407060603027) (lf 141304224686273) (lf 120407060603027) (lf 120407060603027)) (lf 3557187619) (lf 3837319128084159954952) (lf 486444291670442020)) (node (node (lf 1008911880453079196) (lf 3309873) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 3825639449) (lf 14027448523) (lf 128108608659625)) (node (node (lf 100617059360931) (lf 131951596797976) (lf 100617059360931) (lf 100617059360931)) (lf 35738356244511) (lf 53332287332377) (lf 132507057823949))))) (node (node (node (node (node (lf 548883) (lf 139104127590573) (lf 548883) (lf 548883)) (node (lf 1035923583082487970) (lf 102265856147496) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 69823350956079) (lf 53332287234073)) (node (node (lf 117108525670547) (lf 141303419347153) (lf 117108525670547) (lf 117108525670547)) (node (lf 3984766962290204688420) (lf 125357748158536) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 14161584323) (lf 140202833862815)) (node (node (lf 120409073868947) (lf 1157564759124213952) (lf 120409073868947) (lf 120409073868947)) (lf 3959840803) (lf 119311039013063) (lf 130307497681061)) (node (node (lf 3422855203) (lf 3211577) (lf 3422855203) (lf 3422855203)) (lf 94298575369917379513745432) (lf 14966972619) (lf 132506789388457))) (node (node (node (lf 368669) (lf 69826572574767) (lf 368669) (lf 368669)) (node (lf 101716705222823) (lf 109963242962996) (lf 101716705222823) (lf 101716705222823)) (lf 106115691372719) (lf 50033282596890)) (node (node (lf 100615582834835) (lf 2023651) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243495) (lf 1835104) (lf 4228243495) (lf 4228243495)) (lf 55531042054213) (lf 15101321425)) (node (node (lf 1286293) (lf 3178765) (lf 1286293) (lf 1286293)) (lf 12349513892) (lf 58829979623499) (lf 495453140528414790)) (node (node (lf 29140078338083) (lf 3227975) (lf 29140078338083) (lf 29140078338083)) (lf 1531963) (lf 114912858317001) (lf 495455339819909162))) (node (node (node (lf 1204243) (lf 132507192058063) (lf 1204243) (lf 1204243)) (node (lf 1400875) (lf 125356540198966) (lf 1400875) (lf 1400875)) (lf 9371810785588483047582) (lf 14698586317)) (node (node (lf 101715094462613) (lf 2089087) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737416622121) (lf 139653010145376) (lf 35737416622121) (lf 35737416622121)) (lf 1026932878649893058) (lf 6778806339)) (node (node (lf 10671579287) (lf 3162391) (lf 10671579287) (lf 10671579287)) (lf 135802505339063) (lf 1679437) (lf 8781695141208057757862)) (node (node (lf 125905692598437) (lf 3195235) (lf 125905692598437) (lf 125905692598437)) (lf 105015911211163) (lf 6107586627) (lf 62129722712141))) (node (node (node (lf 1220629) (lf 9372022478413690945710) (lf 1220629) (lf 1220629)) (node (lf 129205167022243) (lf 138550948364346) (lf 129205167022243) (lf 129205167022243)) (lf 869299194036617376) (lf 1135026967093543068)) (node (node (lf 7969822190145161576584) (lf 1153061708850118846) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 132504104607919) (lf 126457663258823) (lf 15772442787)) (node (node (lf 10625756950164884652056) (lf 3211559) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 35737953558569) (lf 1695823) (lf 62129454227529)) (node (node (lf 56628540137507) (lf 98966247473176) (lf 56628540137507) (lf 56628540137507)) (lf 35738221977629) (lf 14295916741) (lf 110016824868412175078228012)))) (node (node (node (node (lf 1597587) (lf 9298240007368015970476) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 1376296) (lf 1384489) (lf 1384489)) (lf 69823216705591) (lf 123709622493337)) (node (node (lf 117110136316053) (lf 141303419314353) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686309) (lf 138551887888456) (lf 11879686309) (lf 11879686309)) (lf 15235342531) (lf 1008928926708908190)) (node (node (lf 1286173) (lf 3187075) (lf 1286173) (lf 1286173)) (lf 31339638579221) (lf 128107132035269) (lf 128108474179749)) (node (node (lf 6644097059) (lf 3277117) (lf 6644097059) (lf 6644097059)) (lf 106115288719529) (lf 16040845519) (lf 1080992019110461608))) (node (node (node (lf 1417373) (lf 69826438324303) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 125356405981236) (lf 128104984289445) (lf 128104984289445)) (lf 140200686117023) (lf 14967070875)) (node (node (lf 100065759912082) (lf 17114783975) (lf 100065759912082) (lf 100065759912082)) (node (lf 11879702699) (lf 1966192) (lf 11879702699) (lf 11879702699)) (lf 11953940565911115702338) (lf 141302345490593)) (node (node (lf 4228128799) (lf 3293453) (lf 4228128799) (lf 4228128799)) (lf 101167217803412) (lf 12175328513094859710530) (lf 495452590436827174)) (node (node (lf 55528894308389) (lf 3244363) (lf 55528894308389) (lf 55528894308389)) (lf 33539064487979) (lf 132506252353743) (lf 131407411962059))) (node (node (node (lf 5570207763) (lf 140203773485287) (lf 5570207763) (lf 5570207763)) (node (lf 10994520702001000833058) (lf 138550679928886) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738356162593) (lf 16980336797)) (node (node (lf 119307817394327) (lf 8523595838) (lf 119307817394327) (lf 119307817394327)) (node (lf 62125695672361) (lf 138553766936676) (lf 62125695672361) (lf 62125695672361)) (lf 1630279) (lf 6913024035)) (node (node (lf 14966579351) (lf 3162395) (lf 14966579351) (lf 14966579351)) (lf 135802505322663) (lf 7315529805) (lf 1908841)) (node (node (lf 1026915284316102818) (lf 3195245) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 12550750362) (lf 14295916739) (lf 59930565189677))) (node (node (node (lf 46732801122323) (lf 508967238281003088) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053944579064422562) (lf 1572928) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933327044768) (lf 69825498701915)) (node (node (lf 50031738740763) (lf 141304359002353) (lf 50031738740763) (lf 50031738740763)) (lf 132504104607913) (lf 40136939708425) (lf 59930162520101)) (node (node (lf 123705863954585) (lf 3195179) (lf 123705863954585) (lf 123705863954585)) (lf 3825655849) (lf 7449747535) (lf 57731139051561)) (node (node (lf 10847144912193109418018) (lf 109961363914776) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 68723570810925) (lf 14564368533) (lf 132507057873069)))) (node (node (node (node (lf 40134926082057) (lf 62129856929895) (lf 40134926082057) (lf 40134926082057)) (node (lf 3837174995301750325284) (lf 126455112319016) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 69823216672799) (lf 123159866671256)) (node (node (lf 954862087519248530) (lf 8892402629997261095088) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (lf 1613893) (lf 1843297)) (node (node (lf 2214830101) (lf 3260675) (lf 2214830101) (lf 2214830101)) (lf 33538930286629) (lf 128107668906121) (lf 1044961022799544484)) (node (node (lf 15235063971) (lf 3309887) (lf 15235063971) (lf 15235063971)) (lf 106115288703129) (lf 62128917192783) (lf 1925227))) (node (node (node (lf 385055) (lf 110620845065368920025317422) (lf 385055) (lf 385055)) (node (lf 128105521225897) (lf 138550545711156) (lf 128105521225897) (lf 128105521225897)) (lf 140200551866543) (lf 122610245066907)) (node (node (lf 18143619768329) (lf 2072701) (lf 18143619768329) (lf 18143619768329)) (node (lf 11745452199) (lf 125358956118106) (lf 11745452199) (lf 11745452199)) (lf 117111747289283) (lf 15101206689)) (node (node (lf 6375596059) (lf 3244303) (lf 6375596059) (lf 6375596059)) (lf 34638307581975) (lf 129206375243971) (lf 131407277777063)) (node (node (lf 10773348927599370608674) (lf 3211601) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 34638576115739) (lf 132506252353737) (lf 1071986469458690250))) (node (node (node (lf 3025491222364862709779) (lf 140203773485231) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 102816082665643) (lf 116560715481146) (lf 102816082665643) (lf 102816082665643)) (lf 292768064398032928) (lf 16980385997)) (node (node (lf 101715631349909) (lf 141304358953151) (lf 101715631349909) (lf 101715631349909)) (node (lf 11216124826914795126824) (lf 138553901154406) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1468216364308684866) (lf 15504023779)) (node (node (lf 35736342749209) (lf 3178785) (lf 35736342749209) (lf 35736342749209)) (lf 1107989974287310998) (lf 1679563) (lf 57731273498665)) (node (node (lf 1368103) (lf 3162479) (lf 1368103) (lf 1368103)) (lf 35738222026781) (lf 981901281160872082) (lf 62129722662989))) (node (node (node (lf 46732801187861) (lf 508966138500743216) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009387) (lf 126456722931776) (lf 4094009387) (lf 4094009387)) (lf 5033730115) (lf 69825364451407)) (node (node (lf 102815008792731) (lf 141304358904001) (lf 102815008792731) (lf 102815008792731)) (lf 1080969475564880040) (lf 3837319128084159971396) (lf 486445941139456068)) (node (node (lf 123708011454617) (lf 3178801) (lf 123708011454617) (lf 123708011454617)) (lf 4362543157) (lf 6375989319) (lf 7047028777)) (node (node (lf 100617059377319) (lf 125354526933016) (lf 100617059377319) (lf 100617059377319)) (lf 1564735) (lf 1777753) (lf 139104127639757)))) (node (node (node (node (lf 110512261243017) (lf 69826572574823) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824421) (lf 139649252048936) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405495) (lf 52232909905995)) (node (node (lf 30238650343447) (lf 811091) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449485359) (lf 131955623329876) (lf 7449485359) (lf 7449485359)) (lf 55530505150531) (lf 53332622901280)) (node (node (lf 10537361557) (lf 3178761) (lf 10537361557) (lf 10537361557)) (lf 270246767524986900) (lf 8560262138234951729288) (lf 61029942616103)) (node (node (lf 1017906985415508131) (lf 3227973) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 864792845495992472) (lf 62128917192777) (lf 61030076801067))) (node (node (node (lf 1433759) (lf 140203907735787) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 109963377180726) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7084410014100092207262) (lf 15101288661)) (node (node (lf 3246879176145877778440) (lf 8389492796) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 16040452263) (lf 126458870415456) (lf 16040452263) (lf 16040452263)) (lf 125907840344261) (lf 9445746397715736690848)) (node (node (lf 10805829787) (lf 3178773) (lf 10805829787) (lf 10805829787)) (lf 279253966913847318) (lf 129207314800843) (lf 131407143526567)) (node (node (lf 99517413499043) (lf 3211615) (lf 99517413499043) (lf 99517413499043)) (lf 279256166205636634) (lf 1728595) (lf 1071985919098699946))) (node (node (node (lf 10403111059) (lf 9372026984762366017710) (lf 10403111059) (lf 10403111059)) (node (lf 129205167038635) (lf 125356808634426) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744825) (lf 1135030266031145164)) (node (node (lf 6789122479188201341064) (lf 140204310388927) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783085) (lf 139653681234026) (lf 106114751783085) (lf 106114751783085)) (lf 127007486189767) (lf 15772475619)) (node (node (lf 53328528777241) (lf 3178789) (lf 53328528777241) (lf 53328528777241)) (lf 35737953558581) (lf 15906513101) (lf 7047274569)) (node (node (lf 56628003282983) (lf 3252619) (lf 56628003282983) (lf 56628003282983)) (lf 68723570860085) (lf 48384216547348) (lf 68726792429645))) (node (node (node (lf 86321931657363) (lf 141303419363561) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315267629) (lf 139650862661696) (lf 7315267629) (lf 7315267629)) (lf 5570617411) (lf 123710025195727)) (node (node (lf 120409073885339) (lf 141304224555201) (lf 120409073885339) (lf 120409073885339)) (lf 3557187603) (lf 114912455614661) (lf 486445941139210276)) (node (node (lf 1008911880453062808) (lf 3162419) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 35737953443865) (lf 14027448519) (lf 132506789404873)) (node (node (lf 127005338427555) (lf 138548666662936) (lf 127005338427555) (lf 127005338427555)) (lf 69823350956091) (lf 5973385289) (lf 132507057823917))))) (node (node (node (node (node (lf 548899) (lf 9298240007368016167116) (lf 548899) (lf 548899)) (node (lf 1035927981128999074) (lf 105564391079976) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 69823350956063) (lf 6510288921)) (node (node (lf 117110136283283) (lf 141303419347121) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686315) (lf 126457259802696) (lf 11879686315) (lf 11879686315)) (lf 15235326147) (lf 140202699612367)) (node (node (lf 837756402579759250) (lf 1157564758318907584) (lf 837756402579759250) (lf 837756402579759250)) (lf 3959840787) (lf 114912455614601) (lf 125909316706469)) (node (node (lf 6644080675) (lf 3309881) (lf 6644080675) (lf 6644080675)) (lf 106115288719541) (lf 16040714443) (lf 128108474212521))) (node (node (node (lf 630813) (lf 69826438324327) (lf 630813) (lf 630813)) (node (lf 101716168335497) (lf 116560312827956) (lf 101716168335497) (lf 101716168335497)) (lf 106115691372703) (lf 423388398255423514)) (node (node (lf 100615985504407) (lf 2023635) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449468967) (lf 1867876) (lf 7449468967) (lf 7449468967)) (lf 55531042086981) (lf 17248821471)) (node (node (lf 1302559) (lf 3195149) (lf 1302559) (lf 1302559)) (lf 12349513876) (lf 58829979639883) (lf 495453140528414758)) (node (node (lf 55528894275619) (lf 3342663) (lf 55528894275619) (lf 55528894275619)) (lf 34638710399027) (lf 123709085573325) (lf 486447590205374506))) (node (node (node (lf 1543675923) (lf 132507192058031) (lf 1543675923) (lf 1543675923)) (node (lf 58827831877675) (lf 126456051843126) (lf 58827831877675) (lf 58827831877675)) (lf 9371806279240076607646) (lf 16980336853)) (node (node (lf 119307280507029) (lf 69826438225983) (lf 119307280507029) (lf 119307280507029)) (node (lf 62125695688745) (lf 126459138850916) (lf 62125695688745) (lf 62125695688745)) (lf 1026937276696404162) (lf 6778806307)) (node (node (lf 12819095707) (lf 3211543) (lf 12819095707) (lf 12819095707)) (lf 135802102669479) (lf 5167996997) (lf 9076843046387410583718)) (node (node (lf 125906229469349) (lf 3309923) (lf 125906229469349) (lf 125906229469349)) (lf 12752216234) (lf 6107586579) (lf 62129722712109))) (node (node (node (lf 29138736029715) (lf 1974385) (lf 29138736029715) (lf 29138736029715)) (node (lf 837765199746654370) (lf 139650460008506) (lf 837765199746654370) (lf 837765199746654370)) (lf 1153027620231119024) (lf 1135030265628426396)) (node (node (lf 7969822190145161560200) (lf 1153061708849987774) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106114751766697) (lf 126457663250626) (lf 8634112179769926238370)) (node (node (lf 10625756967207516225564) (lf 3227943) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 35737953558553) (lf 5436465227) (lf 62129454227497)) (node (node (lf 56628540203047) (lf 100065759117336) (lf 56628540203047) (lf 56628540203047)) (lf 68723839311925) (lf 14295916693) (lf 132507057873125)))) (node (node (node (node (lf 1597603) (lf 9298226494919463764140) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 119858042454056) (lf 26940786663461) (lf 26940786663461)) (lf 69823216705583) (lf 119311307448473)) (node (node (lf 117110136348821) (lf 132506789224625) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906250925) (lf 139651399532616) (lf 15906250925) (lf 15906250925)) (lf 14161633475) (lf 1144037465621479582)) (node (node (lf 2214830107) (lf 3195139) (lf 2214830107) (lf 2214830107)) (lf 33538661834789) (lf 114912455598217) (lf 130307497435301)) (node (node (lf 3615787041520735256611) (lf 3309885) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115288719513) (lf 8781650092566125297862) (lf 1049465172316979368))) (node (node (node (lf 1679517) (lf 69826438324271) (lf 1679517) (lf 1679517)) (node (lf 101716168319113) (lf 126455917625396) (lf 101716168319113) (lf 101716168319113)) (lf 105015911309487) (lf 14698569931)) (node (node (lf 100066162573463) (lf 17114783927) (lf 100066162573463) (lf 100066162573463)) (node (lf 11879702695) (lf 2064508) (lf 11879702695) (lf 11879702695)) (lf 112713432342723) (lf 15101272273)) (node (node (lf 6375612447) (lf 3326221) (lf 6375612447) (lf 6375612447)) (lf 1499191) (lf 113813212455107) (lf 128108608643271)) (node (node (lf 55528894341157) (lf 3293515) (lf 55528894341157) (lf 55528894341157)) (lf 33539064487963) (lf 123709085556937) (lf 131407411962027))) (node (node (node (lf 1812127763) (lf 131407411994831) (lf 1812127763) (lf 1812127763)) (node (lf 10994736874783114616866) (lf 139650191573046) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738221944865) (lf 15101239501)) (node (node (lf 101715094462601) (lf 69826371108926) (lf 101715094462601) (lf 101715094462601)) (node (lf 62126769446957) (lf 139653278580836) (lf 62126769446957) (lf 62126769446957)) (lf 56629748359235) (lf 7181459523)) (node (node (lf 14966841503) (lf 3195163) (lf 14966841503) (lf 14966841503)) (lf 135802505322647) (lf 7315497029) (lf 62129454243941)) (node (node (lf 1026919682362613922) (lf 3244397) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 104466155389082) (lf 14295916691) (lf 68726792478797))) (node (node (node (lf 29139004497941) (lf 508967238281003056) (lf 29139004497941) (lf 29139004497941)) (node (lf 1417261) (lf 119859653066816) (lf 1417261) (lf 1417261)) (lf 1153027619828400288) (lf 53332690034719)) (node (node (lf 50031738707987) (lf 141304359002337) (lf 50031738707987) (lf 50031738707987)) (lf 864788446912544936) (lf 44535120453641) (lf 55531981545509)) (node (node (lf 123708011454623) (lf 3244331) (lf 123708011454623) (lf 123708011454623)) (lf 3825655833) (lf 5302214727) (lf 7584161865)) (node (node (lf 96218610196643) (lf 116558433779736) (lf 96218610196643) (lf 96218610196643)) (lf 68723570810909) (lf 119311307415701) (lf 139104127639781)))) (node (node (node (node (lf 145138219417609) (lf 69826572574827) (lf 145138219417609) (lf 145138219417609)) (node (lf 3837174991453258285064) (lf 128654135607336) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 96111964126363120197550110) (lf 119311240331416)) (node (node (lf 954862087519273109) (lf 9445818464107209818288) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3288719403) (lf 125358553464916) (lf 3288719403) (lf 3288719403)) (lf 46734143692867) (lf 53332690018385)) (node (node (lf 4093911069) (lf 3293443) (lf 4093911069) (lf 4093911069)) (lf 33538930286613) (lf 8560262142083443769540) (lf 1062975421309026468)) (node (node (lf 11476983971) (lf 3350935) (lf 11476983971) (lf 11476983971)) (lf 101716973658265) (lf 53331750395977) (lf 61030211084363))) (node (node (node (lf 647199) (lf 110621361578709332567638062) (lf 647199) (lf 647199)) (node (lf 128105521160329) (lf 139650057355316) (lf 128105521160329) (lf 128105521160329)) (lf 140200551866527) (lf 122610245001371)) (node (node (lf 18143619751945) (lf 1024108) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819226795) (lf 131956025983066) (lf 12819226795) (lf 12819226795)) (lf 125907840311491) (lf 17248821409)) (node (node (lf 4228112407) (lf 3260687) (lf 4228112407) (lf 4228112407)) (lf 279253966913945638) (lf 129207314784459) (lf 135805324288167)) (node (node (lf 95119098552483) (lf 3244369) (lf 95119098552483) (lf 95119098552483)) (lf 32439015923739) (lf 1008921229322191048) (lf 1071986469458690218))) (node (node (node (lf 10134659219) (lf 140203773452495) (lf 10134659219) (lf 10134659219)) (node (lf 129204361732267) (lf 1523770) (lf 129204361732267) (lf 129204361732267)) (lf 292766964886405152) (lf 16980385949)) (node (node (lf 119307817394325) (lf 141304358887647) (lf 119307817394325) (lf 119307817394325)) (node (lf 11216124835161333678124) (lf 139653412798566) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 12027736546106405347394) (lf 15772459235)) (node (node (lf 53328528793625) (lf 3211553) (lf 53328528793625) (lf 53328528793625)) (lf 1107986675685179542) (lf 15906480331) (lf 7584161895)) (node (node (lf 30239321546787) (lf 3285391) (lf 30239321546787) (lf 30239321546787)) (lf 68723839311931) (lf 1744981) (lf 62129722662957))) (node (node (node (lf 10182836931263069331474) (lf 132507192107241) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7315234859) (lf 128655746220096) (lf 7315234859) (lf 7315234859)) (lf 5570601027) (lf 69825364451359)) (node (node (lf 120407194837147) (lf 141304358772929) (lf 120407194837147) (lf 120407194837147)) (lf 3691421747) (lf 3837319124235667931144) (lf 486445941139456036)) (node (node (lf 864779649745649816) (lf 3211569) (lf 864779649745649816) (lf 864779649745649816)) (lf 31339638497305) (lf 7449731143) (lf 132506789404901)) (node (node (lf 127005338443943) (lf 126454038577176) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244535) (lf 53332287332425) (lf 139104127639725)))) (node (node (node (node (lf 11275534473) (lf 62129856897103) (lf 11275534473) (lf 11275534473)) (node (lf 101716168335525) (lf 100067638165556) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405487) (lf 51683154083914)) (node (node (lf 1252017190694215698) (lf 811059) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 3154468903) (lf 138552693194836) (lf 3154468903) (lf 3154468903)) (lf 55531042021443) (lf 53332622835744)) (node (node (lf 1286299) (lf 3211529) (lf 1286299) (lf 1286299)) (lf 252230719546621972) (lf 8560262142083443769480) (lf 61029808365607)) (node (node (lf 1351717) (lf 3342661) (lf 1351717) (lf 1351717)) (lf 833265998702641304) (lf 12396644407632502292552) (lf 58830516477995))) (node (node (node (lf 1695903) (lf 132507192090831) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 116560447045686) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371810785588751548590) (lf 15101288653)) (node (node (lf 3246879176145877762056) (lf 8389492796) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 16040583343) (lf 128657893703776) (lf 16040583343) (lf 16040583343)) (lf 125908377215173) (lf 1859683)) (node (node (lf 10805829783) (lf 3195157) (lf 10805829783) (lf 10805829783)) (lf 279253416822489110) (lf 129207314768067) (lf 131407143297191)) (node (node (lf 125905692565667) (lf 3277151) (lf 125905692565667) (lf 125905692565667)) (lf 279256166205571098) (lf 6107603027) (lf 1941613))) (node (node (node (lf 14161207443) (lf 8855513644349823500462) (lf 14161207443) (lf 14161207443)) (node (lf 102816082649251) (lf 126456320278586) (lf 102816082649251) (lf 102816082649251)) (lf 106115691323553) (lf 1008926177527169180)) (node (node (lf 7969714099905612644488) (lf 140204310257855) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132503030849709) (lf 138554572243056) (lf 132503030849709) (lf 132503030849709)) (lf 127007486173379) (lf 15504007363)) (node (node (lf 53330676293661) (lf 3195173) (lf 53330676293661) (lf 53330676293661)) (lf 31339772813353) (lf 1679557) (lf 7047274537)) (node (node (lf 56628540153895) (lf 3187075) (lf 56628540153895) (lf 56628540153895)) (lf 68723570860077) (lf 396363501956268052) (lf 68726792429613))) (node (node (node (lf 99516071190675) (lf 132507192074417) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009381) (lf 116561655005256) (lf 4094009381) (lf 4094009381)) (lf 6644359235) (lf 140202833862875)) (node (node (lf 102815008776339) (lf 141303419248833) (lf 102815008776339) (lf 102815008776339)) (lf 3959873587) (lf 119310502125765) (lf 130307766132963)) (node (node (lf 1335331) (lf 3195187) (lf 1335331) (lf 1335331)) (lf 4362543145) (lf 14966989007) (lf 132506789404841)) (node (node (lf 127005875298467) (lf 139648178307096) (lf 127005875298467) (lf 127005875298467)) (lf 35738356211759) (lf 48933972287513) (lf 139104396091597))))) (node (node (node (node (node (lf 141841429446674) (lf 9298240007368016167084) (lf 141841429446674) (lf 141841429446674)) (node (lf 1035927981531660455) (lf 109962437656616) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 34638576148527) (lf 5973286937)) (node (node (lf 99516339658901) (lf 132507057660081) (lf 99516339658901) (lf 99516339658901)) (node (lf 11611234469) (lf 128656283091016) (lf 11611234469) (lf 11611234469)) (lf 13624729795) (lf 140202699612319)) (node (node (lf 981871590655615122) (lf 1157563658807279808) (lf 981871590655615122) (lf 981871590655615122)) (lf 92484965266054652776169490) (lf 128107668906183) (lf 130307766132933)) (node (node (lf 2886000675) (lf 3178813) (lf 2886000675) (lf 2886000675)) (lf 101717107974313) (lf 14966972615) (lf 132506789159081))) (node (node (node (lf 630829) (lf 61030076833871) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 1474612) (lf 128105521160359) (lf 128105521160359)) (lf 140200686117047) (lf 14967070931)) (node (node (lf 100615985488019) (lf 1859795) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449600047) (lf 1884262) (lf 7449600047) (lf 7449600047)) (lf 11953868503918762827842) (lf 123710025179297)) (node (node (lf 2214846491) (lf 3244301) (lf 2214846491) (lf 2214846491)) (lf 101167217803412) (lf 58829979607107) (lf 468430992672604198)) (node (node (lf 29140078370853) (lf 3162443) (lf 29140078370853) (lf 29140078370853)) (lf 34638710399019) (lf 132505178595533) (lf 495454789460115498))) (node (node (node (lf 1812111379) (lf 140203907735759) (lf 1812111379) (lf 1812111379)) (node (lf 58827831894059) (lf 128655075131446) (lf 58827831894059) (lf 58827831894059)) (lf 1581121) (lf 14698586269)) (node (node (lf 88520954929289) (lf 8523726942) (lf 88520954929289) (lf 88520954929289)) (node (lf 62126769446959) (lf 128658162139236) (lf 62126769446959) (lf 62126769446959)) (lf 1026937276964839618) (lf 7181492323)) (node (node (lf 14966579355) (lf 3227927) (lf 14966579355) (lf 14966579355)) (lf 135802102669463) (lf 7315497035) (lf 9076870068535266164902)) (node (node (lf 125906229502117) (lf 3342691) (lf 125906229502117) (lf 125906229502117)) (lf 12752216218) (lf 12470404363979179180050) (lf 68726792478821))) (node (node (node (lf 46730922074131) (lf 62129856946257) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053937981860438178) (lf 109964048269376) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1153027620231119008) (lf 1826911)) (node (node (lf 1269787) (lf 1153061708313116862) (lf 1269787) (lf 1269787)) (lf 132503030833321) (lf 1646665) (lf 1876069)) (node (node (lf 106113677910173) (lf 3309863) (lf 106113677910173) (lf 106113677910173)) (lf 4362543159) (lf 5436465223) (lf 7047258185)) (node (node (lf 10846928735012546469922) (lf 102264782405656) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 68723839311917) (lf 117112149942421) (lf 139104396091627)))) (node (node (node (node (lf 13020446866) (lf 9298240007367613317292) (lf 13020446866) (lf 13020446866)) (node (lf 31338833158153) (lf 123156577386536) (lf 31338833158153) (lf 31338833158153)) (lf 69823216705567) (lf 123709622395033)) (node (node (lf 810733705035423890) (lf 9445818464107210014928) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 15906218149) (lf 1736788) (lf 15906218149) (lf 15906218149)) (lf 15235375299) (lf 1144037465621381278)) (node (node (lf 1946378261) (lf 3219847) (lf 1946378261) (lf 1946378261)) (lf 33538661834773) (lf 128107668906181) (lf 1062977070778040516)) (node (node (lf 11208532131) (lf 3211583) (lf 11208532131) (lf 11208532131)) (lf 101717107875993) (lf 1712209) (lf 1080992019110232232))) (node (node (node (lf 1679533) (lf 69826438291535) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 128654940913716) (lf 128105521160357) (lf 128105521160357)) (lf 105015911309471) (lf 14698569883)) (node (node (lf 100066162565266) (lf 16577781943) (lf 100066162565266) (lf 100066162565266)) (node (lf 12819243183) (lf 2080894) (lf 12819243183) (lf 12819243183)) (lf 117111478853827) (lf 17248821465)) (node (node (lf 2080595991) (lf 3162383) (lf 2080595991) (lf 2080595991)) (lf 34638307680295) (lf 129206509478091) (lf 128108608643239)) (node (node (lf 10773132750418941878306) (lf 3342667) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 33539064422427) (lf 132505178579145) (lf 131407411765419))) (node (node (node (lf 5570224147) (lf 131407411994799) (lf 5570224147) (lf 5570224147)) (node (lf 10994736881380318609451) (lf 105565599039546) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 292768064666533936) (lf 16980386005)) (node (node (lf 119309428007063) (lf 141304358953199) (lf 119309428007063) (lf 119309428007063)) (node (lf 62126769446953) (lf 128658296356966) (lf 62126769446953) (lf 62126769446953)) (lf 56630151028807) (lf 7181459491)) (node (node (lf 8191210140627843104918) (lf 3244315) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855785096552431766) (lf 14027432139) (lf 7047274597)) (node (node (lf 1026919682631049378) (lf 3309933) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 35738222026805) (lf 14698569923) (lf 68726792478765))) (node (node (node (lf 46731190542357) (lf 508967238280806448) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703019) (lf 123158187999296) (lf 3288703019) (lf 3288703019)) (lf 1597507) (lf 69825498701903)) (node (node (lf 10404224882845128286226) (lf 141304359002305) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1080961229026328744) (lf 48933166964745) (lf 59930430971973)) (node (node (lf 106113677893785) (lf 3260715) (lf 106113677893785) (lf 106113677893785)) (lf 35737953542185) (lf 6375989323) (lf 7584161833)) (node (node (lf 100616656707747) (lf 1245208) (lf 100616656707747) (lf 100616656707747)) (lf 95507501207548606221221916) (lf 14295802005) (lf 130307900350669)))) (node (node (node (node (lf 145140366901257) (lf 62129856929871) (lf 145140366901257) (lf 145140366901257)) (node (lf 3837174995301750325256) (lf 131952670539816) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 96114251527134608856825886) (lf 123159866572952)) (node (node (lf 1237015) (lf 9445818464106941382832) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 126458065109076) (lf 3288719399) (lf 3288719399)) (lf 55530236715075) (lf 53332689952801)) (node (node (lf 4093878293) (lf 3326211) (lf 4093878293) (lf 4093878293)) (lf 33538661720085) (lf 7969930299079227113608) (lf 1062977070777794724)) (node (node (lf 15235080355) (lf 3178821) (lf 15235080355) (lf 15235080355)) (lf 106115288604825) (lf 62127843418185) (lf 61030211084331))) (node (node (node (lf 647215) (lf 110621361574202983892762670) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 102266795671606) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551833775) (lf 120410684874907)) (node (node (lf 3246879176145877778452) (lf 8389492796) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 16040452267) (lf 138553095848026) (lf 16040452267) (lf 16040452267)) (lf 125908377182403) (lf 141302345441441)) (node (node (lf 6375596055) (lf 3293455) (lf 6375596055) (lf 6375596055)) (lf 279253966913945622) (lf 120410416439491) (lf 128108608413863)) (node (node (lf 99517145063587) (lf 3342673) (lf 99517145063587) (lf 99517145063587)) (lf 2287666513556575436826) (lf 1080987069898670284) (lf 1071986469458493610))) (node (node (node (lf 10403094675) (lf 140203773452463) (lf 10403094675) (lf 10403094675)) (node (lf 102815948431523) (lf 119859250413626) (lf 102815948431523) (lf 102815948431523)) (lf 106115691389105) (lf 16980287693)) (node (node (lf 101715094446217) (lf 141304358887615) (lf 101715094446217) (lf 101715094446217)) (node (lf 11216124835161333661736) (lf 131957099724906) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 113812943986883) (lf 15369789635)) (node (node (lf 53330676293663) (lf 3277089) (lf 53330676293663) (lf 53330676293663)) (lf 1107989974220062870) (lf 14027432133) (lf 62129454243913)) (node (node (lf 56627600613411) (lf 3309935) (lf 56627600613411) (lf 56627600613411)) (lf 33539064504365) (lf 46734814781461) (lf 68727060930637))) (node (node (node (lf 10182981046451145187346) (lf 141303419363565) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 3288703013) (lf 131954281152576) (lf 3288703013) (lf 3288703013)) (lf 6644342851) (lf 12913153249393756454942)) (node (node (lf 102814874558611) (lf 141304224686305) (lf 102814874558611) (lf 102814874558611)) (lf 3959857203) (lf 3837319128084159971336) (lf 468429893160960036)) (node (node (lf 1008894837821505688) (lf 3244337) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 3825639465) (lf 7449862223) (lf 128108608659657)) (node (node (lf 127005875314855) (lf 128653061865496) (lf 127005875314855) (lf 127005875314855)) (lf 35738356244527) (lf 6510288981) (lf 139104396091621)))) (node (node (node (node (lf 13423018121) (lf 62129856897071) (lf 13423018121) (lf 13423018121)) (node (lf 92919941079177) (lf 102266661453876) (lf 92919941079177) (lf 92919941079177)) (lf 106115691405471) (lf 51683154083866)) (node (node (lf 1252030385236402194) (lf 679987) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 4228243499) (lf 139652204838996) (lf 4228243499) (lf 4228243499)) (lf 46734412161093) (lf 436900846807679008)) (node (node (lf 10805813397) (lf 3227913) (lf 10805813397) (lf 10805813397)) (lf 270246767524872212) (lf 8560262142083443753096) (lf 56631493189671)) (node (node (lf 29139809902627) (lf 3162439) (lf 29139809902627) (lf 29139809902627)) (lf 864792845495894168) (lf 12396716465226540220488) (lf 495455339820105802))) (node (node (node (lf 1695919) (lf 132507192090799) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 1490998) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9371810785588751548574) (lf 16980386011)) (node (node (lf 88520954929301) (lf 17249050861) (lf 88520954929301) (lf 88520954929301)) (node (lf 8781505959783715651750) (lf 131956428636256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125908377247941) (lf 6913040483)) (node (node (lf 12819112095) (lf 3227925) (lf 12819112095) (lf 12819112095)) (lf 105015777091751) (lf 981897982156300482) (lf 9076870068535266394310)) (node (node (lf 125906229436579) (lf 3318163) (lf 125906229436579) (lf 125906229436579)) (lf 270248416591036442) (lf 5704933443) (lf 62129722712165))) (node (node (node (lf 14161240211) (lf 9372026984762365821102) (lf 14161240211) (lf 14161240211)) (node (lf 129204361715875) (lf 128655343566906) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744817) (lf 1135030266031145116)) (node (node (lf 7969822190145161576596) (lf 140203773386943) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106114751783081) (lf 139654083887216) (lf 106114751783081) (lf 106114751783081)) (lf 113263121064130) (lf 15504007331)) (node (node (lf 53330676293657) (lf 3227941) (lf 53330676293657) (lf 53330676293657)) (lf 31339772813337) (lf 15906480325) (lf 57731273269289)) (node (node (lf 30239724199971) (lf 3219847) (lf 30239724199971) (lf 30239724199971)) (lf 68723570860061) (lf 46734747664404) (lf 110016382146554406048989228))) (node (node (node (lf 117108257235091) (lf 141303419347177) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315234853) (lf 1638472) (lf 7315234853) (lf 7315234853)) (lf 13356277955) (lf 123710025195679)) (node (node (lf 120407194820755) (lf 1157564759124345056) (lf 120407194820755) (lf 120407194820755)) (lf 3691405347) (lf 128106595147973) (lf 128108474425541)) (node (node (lf 2617548835) (lf 3227955) (lf 2617548835) (lf 2617548835)) (lf 4362543129) (lf 16040730831) (lf 128108608430249)) (node (node (lf 127005875364007) (lf 98967321215016) (lf 127005875364007) (lf 127005875364007)) (lf 35738356211743) (lf 5973385241) (lf 139104396091565))))))
set_option maxRecDepth 524288 in
private def p2437587 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1de43894d0387f623222e9c009001a174a680c781113133fe36086f499fb1de43874933926600e267dc7750e1d33e636788a09617001c0ec8b0a99ef22ac4704cf58fee3242679c825118d33c620588ca99df057c3504ced91de3042675c59b0d4133a600581031925339e1928329038a0e7a672c7d10de5338e3de871099c31f4445a4cdf90261b1c3914b738dc62dca66ec59b0c021a6266dc2f50631328e2658ca299a7018c6694cd9810a0ca266bc605196133561cc808b073d334e24985f099a332d44544ccf83562e02666c1ab0ded3006600889499971eb41e64b8f89a62e3c01c4cc99036231a663c5f919613316038831c998707743924cc18bea166c34c4cbf83560c6265ec5ff189d32ee36d87b299730f3c1dd4cb785ea228265ac00900161b92659c48b090a1462658c15f0d3532be0d5831e995b0774655c2cf042d31663608c5899530b3c4364ca789461762652c8111125328e4088722994320544634c9f8d821efc37a4c9d8ece2e0a64dc1fd0e9132660fe8744992f16f42ed4c9582be2f9a649c5410c71324647588c0991f1b944544c8d904a1c8a5f1c4a317c5322e17e83369913166c4354c878b3621ca642c8250e49320e1c2846c990312843794c7f860a228263ec1dd0e4d31ee2df85c1164d31e61fa833698ef1b043e484a50de531d636087bf0ec21bca59fc00712c624364ef890c921f243c24e8b3e98e7057459acb35007131c617a833698df1e9c3d085470a5131b63e38b1698d720945fe4c6982ae0ffc2294c6780da0c6a632c3cf08a1318e2f5832898c3074c3924c5f86e6317617b83cf0631316e3de8b8098b31efc62a4923924600a262bc3db117131563b38c4298a70bec484490b87e60f12484c90b121131463e388b4989f01c42ed4c4d8f7a22d2625c42708d531261f288b8988f01c418d4c458f8222d2621c4a30de5310601c8833126e26fc4eb49a793ba269a61fc4810aa2131a61ec8f91877230461cc6590ff92f062d88bc0986f0e2c61ac1f7047d30ce2ad85570e1d30c642281fb0e8130be1c58350985b194c5d388c0985715840188655101930a62ae84c0984f15742634c17982e309c50387651505309e3b88763142130964228896982f305c5644c239182200c59c4c218da61c4a60fc8c1183b1ffc59c4c1b86ea306600980bc982f2a243b58a16982b04f40a484689673192c59c4c13908e16a444b4c11884e2392607c39702e6038a606c60f0d75302e26d873e96df21145b74c098ef61d02603c1210ff930161758464980720444644c019022231a5ffc1d30e912ff620088c897f71b6c39f4bf98802232a5fbc2cf04312fd601c8415132324d44ea899097e707143c187109313277c4c44bf187f6232a5f7c6d511512fb60e287830daa1f943884bc38ad22f0a5cdc39117352fae0af80bc97d30b7c231493987220bac23149198072246449c4be78b361a7a5f2c1030c712f8e2cd84f897c3040c1e64bdf8ff200c25eec82f118d2f6e25e870e97831fe444c47fd8ffa2f025ecc8ad084e2e725ebc81b17ab1afc3914bd38d7e1c9a5e8c41b06a52f3e0fb8740979b10c41e34bcb90aa23825e4c83111912f1e15c8040978b19bc34f8bc38ad6231a5e0c7ff00612efe25e87128e5720943954bbd85fa0cd25ddc973129727744a54bb9829a110a5dbc8cb0aee23225dac03901e224c44a6c9df12992ece175846a9763211c5d7c5ab11292eb63638724975712fc0184ba987aa22e25d3c80300612e9642088e297470bd418e4ba188420f1a5cfc66b11952e761c2835297370bac2364b9991ee1fdc4604b978722071411c4b95903623225c9c4cf0e4525964ed896497231fb44604b8f9266268e4ed89a2971b1b1c4504b8b904a23225c4c8ef118125be4a889d512dd2e1e17b83db06312e1617a835d06392e0e25186f697031afc37a4b7f8b7a22825bec29504952dee4d389dd132d2de638987110abe1fec0184b778e261c442af84c096d316245b44b7590ae16240204b7384c61eea5b8c6c10f7e1e825b7c84300812db641c87ba96d71b043e3879e96d30af40204b678d821e9a5b2c1d303352d8e12e83cc96c3094c1e44b5f8db222a25aec84711d623825adc7bf0de52d664f8807114512d5e409886a96ab018c2ed4b5381e60f1a5a8c19d0e292d3e20f83c6969b077419a4b4b8ac21eca5a4c8c1119e22a25a3c687168b1a140204b4391562d0636d88a8967f24340034b3d80d6176a592c007035a2c9259dc5d10b9e003a59cc64900612cde2aa8030966b24c4599c0291663243c4924b2f90261c92596c90b00d62426484800696571b8429e87b8965301cc593c007164b00a448489dd12452c8e3b086f4963f2c7c4974b21934e2c7e4ee89b0963b1fd43f980309637102c4644b198fa22c5e1f288b6962b128c5404b1389ae2c4629b8490961f078c0f28b0d800e2c2e01c890d13be24c2584c93100712c1e17e88a0960b121424087b296070e3c0714b0183ee1d1257fc1b7064d2bf604585f095f728b43aa8a3095e72bcc5764af986e628e2579caef15e6071457bca3906fa280257aca970eaa2a6a579caef06d60d9c0e28a0495e32a8c3008a7e95df0d641918aed95d628e41b98a1c95d70d841b38a2095d32ba4562875515912ba63a7876115a12b9e5478ae58bee2a8a571c11b0061) (ReplayFast.packedGroup 6 0x39ae1c08013043139a656687691435399e0a081769ccb201c01884bf0e29398e0fd87489cc3098c6ec87b49cbf37643d94e5d807e160c3dd89db04c9396e3bd873e9cb3161c2c184909caf27e44fa8d6513d539560a580ac9c8b297c6788a46990b1b1c6424d759aea3912729c3fb081628e26bac8cb19e235d2725ce4b1ca32b6c3e38acc9c9f33c45248ca1148d3936409879e9c972b6c7218acc9c93351c723c7c70de539165278bf9146d390e36086f29c5b38b456b87c7159139062cd801309ed31f65668a1b15aa293435f8c7c9c7f162c430803b0d1d1a3637188a88d131a3401e86889c7b21ec43f87b29c77172c37088a89c73052c0544e379c6e180430389f09c6f2a0430289ea9c6b12bc28b4e338dba1cfa718c8a903260c8a717c1d5067138b63e087d1158d38ae15980409c53290c65f8a1c9c4338845514e27824617c2712c5cd115130b63218c2c9c470a143da4e218c0a27ba70fc08b01bd387624084b31ae5386e62b88b50fa228aa709c7410e92141c3c84d738f66276c40749cb8322272a65fc1ab170d30b6314864713b600c25ebc2f706de32fa4efc3f506c6113a4eec53d0921276e3d982890f7527560af837b08a9272e14381c8938f0bf41fa8363169927160d48b80938723ec61649bf8e9a2f5a4dcc8af1ae526b620d83c6932b0aac7094029932a00a2003c995000d24864ca8920807326fc01c4915937e24524d4c9bf135925664df895892532754494491793aa245a489c9d5122524b64ed892c9223276c488495f93b6257a4a3c9db128d24fe4ed893e923f276c48f46d193be1b42183c9df060d25fe4ef89ca92fb277c4d4496b93be25aa4aec9df12b924f64ef893c926b277449a496993ba25a24a1c9dd12851b464e186d092f7271c3684937938a1b422e3c9b90b8d0c1e4be8306926b25ec183492d92fe0c1a01cc937007124a649a8038805324b40144927924e00a248bc9290051001e48b8006922b245400349139226001a488c911000d310e3608b7e9323206c4c847518ea2310a649c5d1192534863ab8d2099d317446744e1991f2307a6b1c6bf1ac5378e36a8de28e571b1c3954d7f8e9a35fa5d2c8ab174935f64578d7c9c2f0e346b04e15915e348a667c753199d30c636f8c3096db1b6c5b64da7850e369a676c3911b1d2df64568cec84df09bc5be4d458aa23512709c28505e138460af837108a1301e47c8c069c1f006c0714e0d902a2322705c53b0f7138262d18516980f301c2364e078fce2302702c53b0f65380e448857f1131380629d86db109a1eca6ffc01b0a3937f629d858c9bf710444644df9803603926fbc1c3006137d64d385289b07360c00740f781ee003a6f9c2430f4137c60b380309bd3046423349319156238a492cdc3105600e449889df124a37a445a4def8f66224c6f6c5791bd7153c2da4de98f9e1f340144de784a60afa6f2c4b10921378e3f787b30aa21c3a6f0c147078d377e41f8ddd907a0102603cc071181376e12d80309bb31fa43f580309baf09e413b83189bab096c1e24dd384b6194a497c92f0071374629787b29b9f0a241334dcd8aba1c526e5c1510d4112ae27b84f908e212aa6e4c2a7054a0cd26e3c4131b8b19c4465406d80da0fb418d4dc387da22e26e0cdbd008136fe0c883c49b7b03f41e3492b805226fc4954dbb91361bca07ec0fd001d36e63e088b69b6f19ac6504db582e211a26d9c6bf1529243648680069b630b44598c029166225d24cdc9db133536be14c8297066936b613083c49333277c4cc4dab8f7e2a626d4c0570236024a6d3c191039d369600d80da9b4706541e24da18daa1b646cfc2670789367614383c49b37212c4744d9983c61b2c3924991903a207c01c8991082d365e3358cf2963f167c58f80389b2b098c1e24d938b1601026c8c4b10e1d363e0e283229b1b124c37b4d8b827604640bb4d8984862dc26c3c86d033a0b0411b4d8591fa16cc44b4d8381ee0f1a5efc4bb0e1d201e3fd8bde900b2014017880699a3017c6684d81807224bc4b9499f93ba267a6bfc6bf10361c926bec1f706a135ee3b28ca89af30bf420583ba9aef2c6c4648d7587f628e26b9c1fd06ad10fe016802b101110f621f803b08792f3e4578bce9ae322e408a869a99331b7c4578c989adf137c2bd8589112535b62178b689ad70adc1334d698cb2195c01846538ca619540184d678cd6335a116c22f045a147a6b2c59b10261d5c3e0886a9ac71d3c3934d61884a02941a94d5f94be0f5453a4d5d8ab616d2621c6bf1885356e17e8d5987ea0cd26abc1b90e2135564248d538866238a6a8c2e11092225a6a7c5f51a9b16f46534d4b887223926a4c2f705ea28da6a3c6bf0d822b3a497c9dd125d351624085409a8723a44708421120d274e4ee89d29a830bdc18c4d3f859e21ca69ec74d0de534ee42588e09a731ec431c4d37859e114a69ac6bf0ea63332699c6c7104a330a698c085064934be17a8361066d34b636a870e9927002c02d8c929a57025c6384d298f620f32693c1c5046d349625184f29a471b4c4544d218d7e1f446214d1f872e118a68ec3f31191346e1f984529a3306ac18e4cf791d6210467b4d1783e21d0268ac0130429344e00984f49a231c044544d0f9036341a686c59b09e5342e2fd85d89a1323b435d4d078cd6231a682c6d3038a)) (q (ReplayFast.packedGroup 6 0x42c1ec810d163a0efc12187b49d2f232c1fd840d081e3ee47b94bb5951e3a442fb8eeb1f7219bc33882f71d2e0f3c1b7844f07760b0c30c8b3d17693a5e30c821186ee3a5c1084eeb9dd63ee61bb8f469dd73c441fd840d0cde19c45568ae514d623e44978aab1cea254c775427587ba22dc13a83b89d6b208c75a4fb7881e10345844fb58fba2712761c2fd1d853a467488a269f67232c206840f117222d434c8f5907ba152c59a4fb182be1142610c4bd18413ebe09080e49f5b2a5c40d8a9a9f5704bc02680f09f5304d409580ba9f4f1afc3a986f69d573aac03b4fa596663d645844fa385d222627d0c5350b693e7e25e87169f3b350476a819f164d3e6e4a880f09f33000400285c68f371e6c1264f9780d603c2748cc571d213d663378f589d233a445134f959cea1a627c9ca31103628b27c8ca2f102a28c27c7c06f01793e362fb892f16123dfc2ed85d9094a12744918069121912662fb892f161212647bf85da893301bc0338923093224327c5c97d1611243e7c488a10dee0c0c4874f898d8a1b0c4864e919d222a8a7c3c6d30daa2aec7c2c82515793e0e55f881515793a467488aac9f03313c7bfc5bf0b8224327bec6d50e213dee4978933122212644914f67832a0992799cf6b18bd3a5e76a8f47033e3dac7b3840f081a23147b94e919e663a4474b4f79879e38427bbca7b07ea2932748ca0b06ee3a427bac4a30bb93a465058e9118462a927b9c5f71eb73d6c0b0869a84230bdc2fb831d00e201ac76a8f471192232c338866f1ee63d944978b091236254c4b98923129a058407886a1078216542cc8187002e0b541084f7385360a8415282110782084c0788773129e247c00b4f7189461dac2ec889b17053dbe14d82a504253d962fb8f649ed717dc465866f0ce223247a3819f05ee2cf47b585bf0bb23db623b88a09ed7244c4888951126603c415083c09e4b06947a382f7167a3dac18b8f249ed7176c2f08f05094a248a7b4c92f124612942f04f678bee3d1c46388c90ce219bc2068f65925e24cc49184991ec72cf44884e918bee0bdc0d587691e1e3a4259ec5c1167912662df84990bb13d8619b8dc91d2a0272792c3bb1e4a0ee27afc5d90d7a3d7624987149eb7254c4978f5997861a627abc4a30df53d5640a8aa89ea7206c539496f81e225bc1264f51959220545634f4f94ea205453b4f4d8d822aa27a5c6e304b21ed27a4c3cf02ae11427a3c2f707b23d16039831a9e673a5c7998aac9e8705042344f418026085a79fc7a10a8e1e9a79ec96b16113cd636987e51e693cee36a87f10e293ce600984f89e6f1b4c79ac7750e213cce3228a8e9e631f4c797c59910d53cb636087c90f413cae0fd80409dff06ac35f8ccf10623bfa794c1ab1a813c9e0d586fa9e4b0a845da4f2380ee3c8649f89329e3f2fc45344f1d8c963a9a78dc6750ce63bbc367890d1612103478cc82d11913c5e41c873e9e2b205458d4f139576206c55f4f1186ee3b5617b8ed49e1f0c74786c89b0bae1bda785c81b16353c260cf81a718f53c1e2de8c4e9e0b16fc2e089089e07166c3018698989f17e46274f018b8a244277fc6f71dfb2c242a68b329df73aa453a4ef98fc200a44e84ef78b3620544354ef585aa0862779c1ab19a53bc63b98a8299a71bdc669831c9ddf1b34776c5c311413bae0b086a09dd30bdc36388a10b8a170c7738725105224cc4888249033e0632773c1db03ae2c32772c15d0d353b8e0ce8c5e9dc333cc55d4edf8b2a1a6276ec15108d13b6e389870f051e072276ccc330b693b5e167844e9dab0f5c769c1a706313b4616789d49d9f2b5c2cd8a869d47200c4604e979d462abc5738e7d151e2a845138aa30b7a176c30f88cb00e203ac74b4ecd9532328454d4e87997a3a1a765c201001a063c5bb4ec988162d32763c2cf06de113a762c93f129d3b0e20583369d83162426f4eb99d522a1a751cea3155a3ae45574ebf8ede0b3c6434eb99cfa33c44638a3f10223aa45548ca1104a2aac75c8aa69d7b1f144914ebb8b9612dc2484eb98fee1dd436988af0e1e223c39f84bd097e3ade2bd85b49d473a8c5524eb5858a21c2751c3a31d462ab473e8aaf1416289c1bb876903560bdc75483191196231c55483d907ae103c20686c110561bd458487c916653ace207840d16693ac636088a0850706a41e882c9048a0a0a757c7bd199d3ab60768b269d5724fc4934ea98cb23a9e58e88c09d473a8c52a4ea58d7e1b0452e884b14bd3a8e5528ae7151e282c5508a2706ee06ac2de8e909d4312a426ac007133911f623e85670bb6176403584e90a92135274fc6bf0d822a5c4258a989d3b232c5574e9b85ee228274cc911129d0a0e3e5828289ab12a44cb899f12121b2c26a4e97881a0fec7434e95928e24ca749c161122e255a748c2f711420c746a086c30d8a01cc03583d71212248c747c4a50bb13a3635f88a09d17228435f8aa69d132aa44258aa69d0f16f434c869b178624a44ab8161021a187a742ca0b06ee289a741ce8306fa0dcc4ff4e83940a0ddc5104e8187f629aa73fce7f06d60ddc50e4e7f93fe0d845004bd7879e2f5a73ecaaf154619ac5504e7b84aa1eda73cc57d0b0e147273bc3d5089d39d62cc8593166939ce04683249ce329546788aae9cdf39bc500838113c939be1b6836b13c139b652387c71485) (ReplayFast.packedGroup 6 0x4022818c17308cd40a646383a707520f5c1ec840d081e219417b902920623edc759891913b2187c44d85c50b8624340cf818d1dce20cc2918620a063231c1d485710c4140a68148a8ea05f07ac816c2d5042540ae4a28955013e059405b50298c9e18ec55b502787720604138824ca04b1d84508501f80e202da80bc19d19c50a8662b82a0a0270b1c227501186e2311a7e9c4ff08fe130a740c597158d2fee243858109bd2cb60d58c9e937b231c650881b159d0a861508a0a8da326c42ce45978caa3a9a150c2a10da23a045558aad1faa165c1bb876f1fa63c6c3278b2d17f623242078a8f1e220ddc34985fb1e8e26f45e1857309e6128c5524bfb86ee193c78d8f110d2615dc5fd867520220ddc3b78f11152a3ca458483d916661f4c2508f2697f7193c54785fb0c7e2fec5594b2d85ee2a0c5968a7c9fa73c443b78fd3102a232440a8c2314fe2a847ca86731d66042c4e150118bf63d1c4de4fd397222aa278dc40d1df7208c4644ba790022e9a5fdc1ab1ee1165e4658cf1118e3284408881b10423bec5c887911d523c441bb876f151e3d1c2cb90111d65165e5418bfb0bf63acc2658597093e13ca77dcca115511b467408fd50da20ddc77d8add202629e277dc3771fa60ddc80b90130ede3c4446588c71942204440d882114ea29cc7de8a711e520f6477d8eb3202229a2368ce810da23c6c5554c8d8d8e323278dcaad06ee0bdc3b78fd5203e3c6c5528b2d8356404418e8f0d11421b0c3628b2c9e370ddc7ea901f1e8e3c4417b90210b7a22843398b911552205478d88c901da408e75985230c4540866118aa0a03f193c547501d923a25d400b900b8432085414b82d48da33a045558aad1faa1b4480550198b3a3b5601489b6965b0bdc76a8f47063a2cb44915011894a1f4c793500b85ee0ddc3b788cb19e2231c65083f31022206c410864f2016404455281ab063a3c34035890f1f6d402e4f68a3d201305cc1c684668da33f541ba844705ee1a4c3b78c67119633c44638ca1081e1034408881b1042193c8049011152a3edc499892f00e217fc4a38953063a05940cf80b71efe027c36888a0a0130dd463382f71daa3edc8048eb29d033f5480582a186ee406474082a0937b24a458489bd0cee16f4599901b893e1762150c37705ee29dc1fd83cf1daa317c18d83bb07722edc464819f0266011c08782a1007224a4584890d12e225441268eef01e140661bb8e81202d404e1fd9012a02f2fc453b5015978615cc27b4fd39fa63a067408a6b20270f3c76b501195523ef45534fd385ee1a4c53b837707f60f3c7e9831b07760ee45db88c908a2044c09982a11d213f4e53b83cf05ee3f4c3278a9aa01f01c468c500d80e21772805c8fb155940260d587d3063a1bd40328f88a00f3ffc802d0011246400e3eb88b4a0030f7c45c4fff87ba3ff63ec88b69ff70a6c15282169ff30f7445b4ff7842e085413b82d49feb1f3c45b4ff386f63fc60af84529fdf1b2c0eb87249f7b1b6c3f687771f7a1ed27f6c4810aa2130a7eacfd5144d3fae48f89269fd30fdc1fc8b0c9fcf057c03b4fe38d3204b43504dcd8daa37347f14fe58b3215344354f5d833a3d727afcf5f11413f8e36a87150e2221ec3c08b0509813f862de85d89fbf1b344884fdd808a02727edc6d30f1d3f6635f8ad49faf0a6410b4fd584222aba748ce9102c53f4e1ba8c469fa3172473e4fcf897a17c27e6c2cb0fb221b27e5c0e101c6047c0bc4fc9917e1eca763c3cf1d8d3f1e28f870f0a36156c7e2c57b0b6d3f0e25e87811f831f943874fbf86ee282a108cc5704213ef64e587109f7717444544fb98eea1b4c3fb8710842308445514f958b2e1f0c4354f6b81d2187a108caad0422282a74bc1611d2324a44ab4e8783fe1d22108ce871196084474886451ed63a5c78888c710362084650881111960fec206840f1252255c5548aa715421b6c7ca810b01d22c7431085210f653e5673a81610d393dae7488f951ed507e60fc83509f2b0ddc3028c671e22232c206840f1f292fee5218ac5158e22bc5fd4f6b9d2e232a07cc0f9001d3cce53388f915113bae2058ecd83ba2ef274bc3fb1d2d3a1e74382109d2f2aac47c8a6a9d0f39f45dac645155908461088aa2893324a44de867684233a445da82111196103c20683fb0932283450485bd0bee3a1a24cc8cb07f6103420784991d2d084633586710cde283455b8a910bee3b347888fb9042210341fd892914da255c47c8161156a39d4350421186ee3ccc1084bb585ee3a445da8eeb1196103c20683fb1ed628645048a0506f217dc03888f9142e3d1c18d869907ae39d27b5c8cb07f61034207849986ea126454e8a690c0a3c4447c8a9b18ce3e5224cc8cb081a103c24c4f25833e0c7224cc5f91eb21262775c61905ee19c43378eeb143228241bc85f700e217847a3831b063a124c1e783d7033a281447c8a171ed623245ca88151e4a284c50a8a110db63dce3f687149ed719bc338840d118a3edc4978e75166625cc2a682d110dd3bae7758a8e98cf0bdc1ec8c669dd71864766cecd1dd51b4600186d09dd701c41ba82f71ed60c72766c40d0cde19c424cc07106ea0bdc788831d033e12625daca0b1d222ed474bc8cb118e103c20683fb10223a5c54e8a6911f22a6c7668821103624bc54b89530db62b9c17b869b02c2))) (q (q (ReplayFast.packedGroup 6 0x128c60088cb1eb21a6409882a7163d467e32a87fd118146760fa8740a3371f6c64045919dbe1a6434d8591022a2cd28ccc42b11c9465e47788570852238a8cac6d723271b64007519191f20bac44c51058bf644128c7c08b0649463601489d10fbd1bae375905a97ff102c58d833510222ffa8c5c05d1c71462617a835b0669461e452835106aa0524054506f8a3e41bc28d5185955629547638a6aa3072a9c7668a54a303143c614517f859a2cd28bec07102be454c05e8f81123a00628bdc60d01b945e62a8853e9f630dfc7d8517784d60a428bac28704c945ce1728236a2e317dc2ed516f850e0ca28b6c12102ed45ae08e8106a2d30d8466d4d278722349a81ec5692079459e36d88af0e91459636d88ab0e91458e0c381e8964b129424e8b24a2bf1b6c41c8742a2af1afc8ac915722ba457a8b0c5b30ef614628abcb81138a455a8afcee71612084c13d8b32a2bb076c7b78724a2b723ec2cb51598352455e0d08b26a2ab0e2c20d8d7ca2a7069417c831ca2a30e2c1a7514f80e21daa8a6c6db109e42628a5c84b11c5452647588e2a27f1df45e7476b8ed644fa6e5c58f1b95451e16481a9042545161f488b8a28719d446550e384060aec871514188ce118c44588fea27f06ac68c889d170544f62c782c1112544ee24b86c30ded44e62658d62a26f16ac4475135858e39d2623cc472267227c62751318862238a897c405166944b61f28e10a25723ac4724c11915a3042894c83d0f65449e3658910a24b162c3d9512390a21a14474412d825604b446542f1855e0bc2890c8e910f6239288fc43111d1447615c8202a2370e340b98462a233050c054511783a60d5a88ac2fb1141444e479842711c5443e151910ea22306240bf8318a21f0a5c227510d860a0fe41dd4f738daa3dca885c3010b822282884c6a10ad2167a883c495164d44162518c5511361772881c49d0bb144062cd88709da70f8476950ff967e07a287ec3e1063243ee13b844ea1f306940c650e1a1c224ca87bc3e321eb057422850f39076241a878c66b17f143be17a90ed86b631e2875c261079943a67f58014a1cf257c0d850e58ae61c8a871c2b30f6943864b281e8a1bf100460150dd857a110a86dc26108660f3286cc26707953d161f18f4498cb0d6c1fa8c64a1af04f405750d591962edc24c50d3921a40fa868c4011729311e1f28c46a19f3dfc58450cd902a2dc2865c2010e914326415892ea18f104c19b8137119543163ed88b4a187011c07750c187d63ff285fc41301360cda85ec66b1196187c1f980e7078d42ee1f889171315301647c8c04a17311cc29450b7914a238285ac91713160fba596c6bd114102e600c80b88ecb1d9459650b388420f127a4c3f91e9137162078dc4a1630de462350af9b5e21c2856c453022a113a855c8ed11c142a603985daa14f16f465e50a5904219bc46350a3858e372443650a187b622da84fc1f308460d3a84ec1ad07c20c6284dc4111b92232284cc2610f69425e2008334a12b424445a509391421bb637685dca123228437485d8a11f0c7437885e0a11b1da40d586f4a11705340a383c8a1133c14843c95b035d421636186c51211420e167821293bf0b3c4ef508181ca038409e8178a0ff1f9c3d94fc58a363f1428f507d894a1274593507b828a10ea83cc14102f122f63ee83e7117933fe0d68cfea0ef1fc43f78030a0eb00b4015880ca0e7067419450718ebe1c9a837c4890af61392836c47f09c941ae08e83caa0d30a241e55067853a061c1255065878e0f2c15a8dcea0c707143885061859e1dbc438505f87d2056422a505d866e40e41ff892ea0b7227418c50598712388282bc431078941562a284a6964b06945924f178db63c5a829c3eb20a31f7445b504b8d8a0be445050498d7e1d3440d87231036231c2b9904b1192412409c874d0d7e1f4448c89a50de615cc827c47109a54136599903ea097206c3a686bf0fa221ac27486f2a0930a8c6bf504787b60c6a822c3930645410e36e90418dbe003a81fc573207b04e45845039866e0a8c19c50378f0a40ce00d851a965f1b1c597502f8ce62f72815c60714fd40a641c87409e530ddc79450238ca219340184f0d85c60102487cc57121d3ba632888069d0312fc67d4b998ce6231a536c1ab0ed233fa487c2a11faa3ba41bb83fb08160fcc17b890f1e52311c81c88f7173229c4521900913e5243e1bb83fb0816103c1f982f70d260f64487903900e20c740cf80710bfe2cf42ed8f7f2055243e432840b081a0fec1eb8a6d06ee0bdc0d58769063a01ac786890f1142258c4ba86c50d7e40ba536c8f707520f5c1ec83fb14da2e645388e811c322acc2de8673204529b61d483fb07e618fc6008ab30fee29b2600c5bd0c3d29b66008a6c811f01540474ee987f60a847ea8377205240dc54e8a690caa1ff47748f2913862a52774ca9d06ee0fec20583f305ee0f641eb90331dd22a540d58769063a019431f903d15213ba647b83fb14d2103c1f98b9118462a6454886730ca60ba423486b311321d2c3ba8ee9152d40f63398fb71d663e2437a854d0ded40ee3038f38a0530ddc1fd83f305423f548148f2920762a745348a950fee300647b865305d211a43598c00a07740dc7ea5039949629e44fd88fd201140de3278aaca06b0ba444a5033953a27b451e8a6911ee) (ReplayFast.packedGroup 6 0x4d0e14090b4a2d70f2c8b583c4a68300240c883cb22d705148b5533f8b7e1704587533d878a0f1c12d80fb00614cee6f08040a6731d3c0d68b8105020c6299bc77b10864cd626d8742a6671afc3a786f2a663191c997c64300614cb61c4918ea3c31b048f0532b851e0ca2994cd6910154c9e56f840114ed4c9652081dd15754c8e45188a526194c86147832aa1c32c6c40d8f1b19e215dc20582fd177a431c870531f810e0e4c192531d963a1ed2945c8af06aa1d149458740a6370474952531988660f1415b88e89bc305346f053178f721ecc15b8264a6231ecc98887b6a62b228c46d87b2a62720ec72f87b711c64c46371930f856a0992986c4bd0e1e1c4c713930b8ac24c261478030a0e3077483853078b02121c29f5305801a14e413353038c8200c2980c4df25ff002c05452fd90ae23a28d0cd070b7a206c8d052a582864a9297dc19d05214be63a88a22a5ef1f0451752f58eea1d02692c5fb0ece3492979c7770e814bc607d83caa5df209451751c18f0e4702976c36d14394bae4ad92e9933e134a973c85500814b9621c843700814b8e0ee81e3035d4b861f392df859a113a96ec1730d754b6e00d8612a187188c30e813321854b6634092d7908e238296ac78711314b4e1218290a5a30b7444a52cf88564a32966c6c118a94b2e7218a2ea593052403052c788160bf419e52c58142003a961c16d00814b0614282eca57f1aa40b88dd911294af60f98c2e80a3014407752bb82ae39d295cc1f104794ade0ff8740a56b161c5e352b3904a487a2b8c8cb118e187415385711881391e3608e46a563154c2a052af94b606ac5014e299c522802956c14908754aae31c811d02094aa60158664a54f29843e88a5aa54b016c08252a3945631245384d0d989229da3b1c763094617d46864c47988e2a5a950c6bf254134f635f8d3c988f28b455d8a73188e27d2950c7230ea61d3450b529f8af2153c2db529d987e18e408e855d0cc94a6e0f98350a53310dc94a529790a2238294ac85311c54a4e15e885ca5231394947c51b0a3a155c263528d88520102945c14916d14a2600d8240a383006c11f51b785760102807c7c70fa22aa441d8aaa97ff0bf45ff447d913611f2487c309121d0a8610582a09c930dd48074cff91864702108c3090421216e37091b690b31e4c72447478f9633fa3a1c7470e85197e42c803f10b5196e32d802d0cbd243e105890ea50f1d8c64442a191860a82942c75d1985470618482a09b9b1f946e64211918608428dbc52d238138762428e1c9da71b048db436f86de3b4a740c7f91d014a0e2fa8ede938b1d4c4e24e5d8b163972735c7731cd53ed63a98fb49cc71b7c73151ab8dc646aa8b2c84b22c9427e1c5909ea0ab11cc82a4ebb8dae3aea7b3c2b31ecd45d60c89174a503146c2bd851e9817302c020527f90961ed288cc05b223149f603f8060a4f7005c10c5279915a22a293bc19d09261c5a93ac385084e0d42939c40b177949c60df832299b70d6c66d526f80c61782936c97f161149ae0ee918898e7055c63952698cd61a62032c0650639485e77d9216a4cf272c1e25265915a10c41a852639136176a930c00b02093bde3b88ef6a4bf0bdc5c6525d8cde2f7292dc08b24b30e54193525787220c8a92ac8ab1151494e2009188a4a306440e544d189a21c8a927c19d0bc2018c195524d84c61ed2925c08b065149260f7835099170fd46455247872a18340458df8a48b114422a829905a5490e41d88f30842238a920c74f170148fe30985169b7736ec2ec523d85ea0ce291dc48709bd48663629218906f276441b52398f7e21aa59fcb3f03cd48de2138c2e993f1d8464f4c09915621046045235906223241519226a0a30f7482852338a961a82918c27905a548be338922d880a232a915c91d002d48a60e58322a44f1afc3924c4786e2311a80fc15f06fe407a912c7c70d821bd4911c19d064548863ea8922a43f1afc3a98cc2a43b20546bd521b9206225290cc17f0de9485e4118870a42b082411b4e1d896e3872655c0131955484e1f388b704f61152908c0e501c60154049520f86ce0cea8bfc2c722fd48363878715045e1e3a905d095095148261f98c02a40f208c6fd4ffd87ce3ff2902c7d9116e09e44365203871635f2900c1bf065147fe2018bc8a3fb1dc45fbc01306f62fda8fdc4930e1d47e60c488a0a3ef0f5445b45698ad215dc4354b018ef22c028fac2cf08a947ce24188a8a3e320545fe51ef8ede32a28f6c1550d3547ae24584e4a3d309ec22751e786ae089c1a951e582060f2a8f1c063192d47863e386f4a3bf228c1c583528f2b18743ca88c69dab3b542cf51dd890a131a8edc4850985476617a8b8ca3af017445451d587ca0c6a792c2f91e49474e20888231199474607280e300aa02ba3a3c8a30e8d473e1bb8d18a39b22bc45451cb8dee227418e51c98a3a41b428f51c789ca122c8e2c4870f65470e01c896703cd47063f784b50f66162424851bf883646f408d83c6a37b0e1419251bb87aa28da8dcc2eb1121452e455914aa36f1efc3cf51b58bf6329a8d9ca3714ca34cc52f51b186aa44741a951af824630a48d6c00b012146ae13187b893b324644ec51a98866098442991a791d2228c3da4efb85323bea8d2c6d90e293c062e18f00a3470c0c45051a18cd617dc68385d9094a)) (q (ReplayFast.packedGroup 6 0x4eae9d489e906ce27929d4c37f06da28e29d3c9f706fe29d29d2c1f7115e48da1dec3c1077a0c0c18283df07ba2c9a9d1c32311824e8614788098ac220229cfc1b90e254e763288dd8a7332aac9aec81b154d403e3df8aa89d830b3c7f94c2f836e0c8a5dfc7411d821d1257fc1bf0e2905f65df8a5502fa2ab4617935d15fe29ac51f939d18ae4e645134c2fa01e2abc0be8aad177e29542e685cb001e2ea45358c2f031e4e7c2058a3f03de282c487938f144d4e7e2e685cb001e2efc52a817d155a2ea45358c2f031e074c62b8bbd144e28fc9c7c385064530be9c78aab201e2abc5df8a55114a16ec4538c2f10224e7451f82fd0816431c19a8dc911421c74553934f0e821b043ba8aa4a73b4e3c555900f155e05f455685c915422efc52a85cd114a4e741f98423084a2e7c46580411546199c2d588fd18ae289c1c291870c164b729cec351070a315c5134c2f955e232458d83f3147e0d44617838514164e6e4878a26a7332bfc51f83590b9a172c007818f03de0c9c505808b070227ba9cacaa127273c6c9c99395272f20845cc5395881e40167ff9004a7273c6c7ff88cb176e19d4802c92f20094e1e423804095ff0d642e685cb001e0d841b6836b144e27bc505808b15fd403e9c3817d155a17245508bbf14aa17342e5800f114a16ec453938f155623cc45a8c570f7a289c8078429084e10ac51f804105fa211c85b88a10cce160c30e87b30f322aa2807c7bd11e62394471858b1092403c0208aa5028206fc234887d0e214e465538b8d15514e3e0be8aad177e29542e685cb001e229c45a8c5719c21ef45138aa5037e1c542f38328a71b007428b5389975229529aec5cd0b96003c1b9837d144e282c0db935ca70f05f45568bbf26b32954866cba914d53f4612f80409d130534340928c82fb4e1c8b5817c98732a8c2f1cdb7155105f67448a6b270e30e455585e3154a17342e5800f114a229c513817d06ee0d845058a3f03de30bc0cd842704862abc8668aa904b235a20becbbf14aa289c17b8e8914d64e1c61c8aab0bc62a942e48aa10b9a172c00788a50b76229c0be8aaf11de3aa45548b8d154e465c7e8819b03e243863b28a0a9fa309a414488c082fb289c17b8aab02fa0a8467f88a10d7e1b048708aa7155228fc0f8915b185e2a8c745c3f3173d3a265df8a551d122abc5f8864f1fa13a265df93870b96173452a85e3154a3a248b58a269d13003c45285bb114e0bdc1e78e8b0336090c7948a0b077222841f986bf0d822a9c5548e8926b245943a0877f09bd4e1e5df8a55033a4e1c51393892717317c5355389a70e2efc52a85cd0b96003c6b4864f051e06d446088ef1fa94e1e2e685cb001e06ec6b44c39987230f453585c915422efc52a864f15464e146488aae9d170bdc7948a0b03e23a2a9c2c3fb173d4e0e0dd8328a7032e7c551535d86b20dfc193808b13dd178e2e685cb001e4d742f187ed0bc61fdc9bfc80310024ca29bec3f514d54dee3a487410eee137a9a8c85711c545ae2f28328a1671a0c0204bbfa2d62a945df90b326a14dbe4168b34a6a32abc2e685cb001e172445288a726a24dbc1e2819104ae39929b7c3f3119220449b79379879605140835351955e00ac9a883f31196408c7e8536f84c606545548b8b26f14d064128aa6a1672efc8b58aa50b9a172c00785c921664dbc018934126a304741e35341a2d62a945df90b30b9217342e5800f26de00c41f98431086a10842198a3f008229ac42393410b9a172c00788a50b76229c9a88263032a2aa49b98a2705ea22843639379a5ea2a9a9b9c08d06514d461e5819b0236074c9b950b38b9a172c00785c9114e00b40178e6503224d425dfcbbf155a31348595373865246268c48a26a6df00ac12b9351878a0f2c21a8106a16717242e685cb001e45ac5528aab26de2efc55690b3114e1c5438884bd097e179c9b98a6b26f22aa43e08b1726a14de613187b52356214429f5373955622942dd842126e62a9c3c78ced144e0f146d18263185e2aa49bbd1d9147d4dce4538719188a2aa4744924ca16706440df8a27189242cc535536192ae058a5dfd36f155645ac55285cd0b96003c5df935d837a35a25dfc64f15464d848598a6b0b9a172c00788a5114e066c9ae85e30f7a1fb49b98bbf1552166c408881307960f1453f8aa7028a10cc9bac7771815178e45385e30e294dce2e685cb001e1ef43f68d3f177e2aa4505881303e22a9a5dfc8a710d621b42cd82cf14fe282c3c28bbea6bb229c9ae536f955617342e5800f155e4dbc5548ca1102a3f44464890b04ae408a9aec74b0eda4d729b8c52316694dbe557916b154a17342e5800f114e098c9af83f3119220443da936d8f7a4dae3f69369916a2ab29afcd95001d30ee4758c3aa2d74d7c2e685c922d54d9e6708aaaa6cb314455653638d0201029b0c5cd0b96003c12b8d6899ab0c8c66a8328a6bf17342e5800f04ae4d7c6b48aaca6bf17342e5800f04c6467e6288aa891ef23dc8cf535d977e29fa9adca0b0ed22a929acc8a5114e215447485870e914d5e20d8350a6ab282c9a9c37d14d54d461948a26a69f23245db8c40a3d30a048f450fb84fa43ea1b1c36305fe075484b534d820e00c40a2825707894d2e1e1930ea6930d641938e7ea68f4d1c508875d15894d1e3a7876914254d1656587691431) (ReplayFast.packedGroup 6 0x2d6aaa1c11d028a0412aa0c73110c154fe46e88a8aa7b0534a9c553b829a0102a9cce5d008154de29d8040aa6b290c1b689f2a6230af473d9310aa67173c454953186860c8aa8fd3ff1faa297c5318a61102a547aa97c2e9052154b656c8a4b15a634cc50c552b91964ffe53293ff15c154a6570952795b6311456f51b394ba46cc50155258b7216327c8cf911469548ea8d8aae8aa3154424084c0aa43298c5708a19054228caa8fc8c914ca4ffe56d8adf27fe28d26a4cd49144d4d269a49183947e460c505551d957e2aec55e8a4115f2283aa8dca5519fe289aa8cc08100c1545e5329515975229eaa43cad9290e2b82720ce411515544e52f87c114c1544656d87c115bd543e37f88a899730bdc65c550d81ba0d04072550b9faa2992a84c2f7079e42c2a83ca75171629caa82c03f0875540e59d88a8a9ff199ca7f55018862199c1f994ff89265242a7ec03f0d1d4abe9578a1ea9f70e147ea94eca5df4bbc51654f986c20c6aa7bc4ff29eb11fc26f54f380b602a2536c7c714d953c656c94ef904a2b4a716d44f29da514471690a0a9db297c52d8c7514c153ae1ca8324a9d3142c2ab85b4a9cf222c3c394e49d3b199c74e54e5839a0a4274ec3f31d3933364658acd15b61b0466654e38206003a2fac5f515452be60ee8b2e95d72bac57c54e191f22252a5fc3f3297d52ae02b94aa96b72b2c56c8b5b15b9537e71688b6a9bb52ec72554db950e17ec54c54d994c628cc53c94d797ae2862a6ac50b0aae1322a69c19d0ded534627f847f0989532636c870b2991533e53883e5145553360dd8290a92b2b84a4a8ad2a9970b3c53854c19c5a530456554c98572531e12e819aa98b10cca61c4350081530656c87bf15b952fe46594bd959a2b6c63a8adea9774e6446454b993c22d344f254b7857a0ad43da54b5943628d41bb8a1b15aa2d3452654afa8e652baa59c8fd112952c68fb8a7aa95f1bdca3e8acca91308445318a0314b6522452f54ada9523f545328a5b14ba412453054ab82360412a54cfd514c5529e3a59490a94b22a40cd88ad040d528ea5194a51d06529c52793fb143d529ea538a7527fe2882a53c3d508a152965318ad91466497c56954a394c22b7453b83d5142e29dc1be8450a9430384071811f0125527e54c86c7152d527656e8ad91432292c569881329371b1c9425499a64a283a9e3c8ad084e4f1aa4bcfd514a952565ca8adca927199ca48c8cb1c95523ea3986f710b228bc0d58a14a91b116c22b8894a9170e4c8c754898f8e4232a42d48515b2521e5c58ad2a90b2324a3d8859290729d46248a2ea9032e2c5534ff194ea2af47f889f69c97392c570547fa8f62322a3ed47311921bdca3dcac7104a2b12666cccd146939467288ae0a8f31bdc56554778dee2b32666ca1b199a2b3290dc2ed24350d2e454819b069622c2728ca1b159a39448468a34a8eb00fc01e8323065202448228389088534d65658ad3143234d45194e579cae27daa39cd47158e1b1c5625471a8ae2ab2a37c49328b951b656e8ad9159628cc3b28a18a8d72b5c50b8ac914da28c2a34c2e50521519e56e8ad9193e2b2aa32c8b11151518e1918329072a0242a30c6f51549517e36086f6a8bb2a94555945b98ea2aa2a2ccaa3151e17e44f7545795563114554545585ea0cd26b2ca3b1492291c5228d651481514e17a8b4c979722ac5e5545195ba2b6463a8acaa89f28c45178c75145551362ab84c0a89700c429a8e5ea89305240a183cca88f050c02d80aea88b23f496e54438e9e489aa20c78117b550fe2038409161150f60e283910655270e32a89c2a877076ca1cc8290e4940b60eb902ca86f108c235543585d61df411f54338ffe2302a18c895111e0aac142878305d950be2de8aa0a76f4edc018542d836e4ae2606c5b3181950ae369873f0e921de4100542983722ddaa13c1c1065543a60ae815f21d110664c98418a5774aec22954258e921d0c36987909d5b1b4c3bc874081d303a47564ed786fa3b5aa11c2b90401508661f8518a83f0a042c853758da64dd21d0c0a30741507621c868311d1506e3698777261950667dd800ea82f2a8c53f94158b364182720ca1913f62b747208ac0a827283c3b78abea8233374542540f820201028a4c8492291503621c8040a8070e3ca01540b8efe4cd2855c6812155502616f8236a80f1f0458b501f8bfe407aa02c439014e0d5a99ac8552669500e21c9401814a0d3a9ffc7c121414ff62ff85fb13d54fee1f28450a7f30e3c01080dc96031b4c58053f79346249a9fad28b24053e3e157889482b305647c753f3884a4fc62118040a7df213c4268040a7db225c447828d05d94fae4af8926a7d3210447988e6a7cf14f498b4df39be60f129f2c3871af94f8e1c393b4a7c30f5453553df87a639d2296c52d0b1a155c24853dd824602429edc85111d14f6636e800ea7af0c8c048802b039534561c08d14a7ab1d040ff8c0aa7a70a2c17753d18af6137a9e7c2ed1add4f360df8326a79721549e4c85700814f1e48388e0a78b071c19153c38042038406d86b70c214f0607080db023205e435b88e0a77f29a45298a3d152e455450453bd8f6e1ecc0cc8264a19320b486453bb871a2f429dcc42b11c54ede0438324a76b07dc4578354a767222c43f8290a763276c7b353af8ba2003a9d6c3870645)))) (q (q (q (ReplayFast.packedGroup 6 0xd2c04992dd2a8e0fcca8f9540aa8b00f4aa2556d870e0c9aa8fc6450c7617bc38583f30ef20ca4a8f5547a5ba024c2f7834b0c761c2c1f987830eea0ca4a7ecfd514be29745c58a64a5bb024c1a585c90dfe49e4a7e9547266219142f7834b097a1724385878f25ba55aea1e955eaad32ab4ab3ca271556315cab2cc4514bd557e556955b944e553e62b8a54aa8f17241a586ff24a953f61a586ff0126172493c8e2d2662191c31d870b29fa53a4446803f0af218e4082800922ed53f699885c92a9e10a4aa394fcaa9f172496e409386961c2c37f83f30e9630a48c0851109fe142c3bb87850f02024caa0d4bb155d116622c845b0d7554e648086bb027e528c220550d8bfe27ba04ac58d0081024e04a8b390c7e024ca6e8ae709264b74a73c5bb0bb22a6454d8a9714122be451e54dd91de308a96ece2d1f63528c21d40938c7e2b9c32584930872109c45681791152174404983f32a1a16ec65ac5d915362a4c50489ed1d8229a204ac493196a19047d8806329ba02542dd85d10122539c47a92dca9cf52749a48d5f188a177c54d40959c5a52ac31c8d45007e10ec47a86bb02e611641918094a9bb22b445485d10127024ca5fc091295b0e24191534991722ab27d8c3f31f624d22a51c2b5055e0a427d8ccb5115a22a42dd862d1f614fc61c483269f63109c1f992e50b1a235c35d81510652528a65ac55d07e6124c332812302424d2457383f3084e22b4a8688a90b7617647d88a53153a0f54534434b996a0d2c0a6862926224fc46c98b04a7e332d41a58629262205349f893311c1619142f7863b0c56189c2ae84930986144428594bf29ba1a3c222800f1c02162c3db806122ea0a141a0834919b208dca5654dd829a2d12a5fc14d1c161d2c3c394bf0d1e11142208e5d0d7a46f47ea8a5b255e1bdaa5fc14d11b2237c342903525ca10ea9f8c55d184e47740069538869732d42ae8fd3092652fc28785110a16553c2e4863b0c8e17bc3229331095e539c1a5955b26621724aa0843d266217241f9874b088a0af415c82af296e3d2c35e86db27e21e2c1cb94dcaab7557caa0c03d0076556c3718f4b2a8222a2aafc8ff2abe0af422080411c0214ec3c5863905ca0e2c95280e11b1611b2705c25900821b8c705555f87e61d2c6fe8f4b2abe2f1c15794b72622003c8b386bd0c621e2c030834129bb08dc0ce94bb28ed0d2e99886450c7617243bd8787069622c4a6e883f2aca1112a6ec43d0c764cc47a5948d001e34c4a4b53f1aace11121a5d3f1107e20f41a5842500810d2ea6e955b04b21b8c1a581bb292d4fc66fe8f4b2ab64fc4a6e555b82920514aae54e7996a52fcaa784af0bde142c2ae8fd329ce556c21584292ab2557e6fe8040aab7191431d955b2abd559e988800f015a18c4030555fa662191431d85c9120e557c15e88db087655960a286390f563894346800ea25b44b4ab1ca63158229e45198f7913f544b6ab18a59149e279c8968a1eaac73ec4ab0c3db07aa2882aafcf4b11c2228c98a94b70c624ab4aaec061001d556e21b8439278e55664288040a9cf32d4a5f850b0a22143c2ae8fd3092620ec58284c70bde19149988dfd1e96539caabc8f32069539e3bd878707e64b94a73843b255a04fc06e839f001e34c4a76ce832305539e3c3877b10760fcc3a582b5055e52dc44a86bd0dc6003ca738d3106b253b4a7d554d94ba2d3450154fb94c6292c5698ecd143153b6194819d0dee534e52d8ba914e152fe2ae954d0991524ea6088b528a132d63a5849307e632d4a5f86452926534aa6ec44112063e3e15e8f8ea9a7534ca5f85c9196a19142f7863b07e6124c3a595572ab25374a76877f1faa5574aad94fb064955767168440aab352fcaab850b196a17243a584930c8a18eca6993310bde1e1caac9553237a556e7168444aab3392c1f989031805555e2ae94bf2a9b17247f6954d0985300e601889505160b9c19495539faa297c52d8a63255e4782a69d4bf0b9200fc6a2954d297e18ec01f94e90aba3f4c65a93310c8a124c26182b5057a1d2caa9843d29a651ccaaac77b28b9534e3a58e4b07e62d6c3bd903528fe534c9d95553855e0ae415e83f30846240c44a8b5b29ba22bcaa95545807e1112a7bd2a50c7132d6a5f86450c76124c3a58cb5029a237c46e868529ee2f1ca7495530d0a237c46c814d00820abcaa255538d7a1d24a394cb5a97e172465a8cd180161204aa54cb5a97e172471693310c8a18ec2ae84930986142c66894fd0e9632d4aa38b5b2aa31af492a9472aa8f23cc4239034996b10ec45692792a8e4f1c42a8585196a552aaa3c77b108e1b9447081990326222c1484fb191722b0453c8fb113f553f60208e2d807a05146a2863899a352fc28593310c8a191c31d85c9092600fc01d82bd056a0abc2148d450c72041471688e119a21dec4834e2d91a622ac44a878b1c5a53460e08290a97f124c61f94d5184e002c2e7954329a218e4aa3814d0cce2ce4a7e80410882162ca5f94e185d25382a7ec14d0c7e53f2aa3c14d11b2237c3428041055e2254a2e54d18aba477461394d529a230fc1f984930e96551ca49954ea94f199c1f994a6aa9f309c2e78c3f2a9b002caa5d5430c715526a6088b4aa8f002caa185cf0e9618e40a688d911be23743428bc700821d2415794732a8b22545add4c1116a) (ReplayFast.packedGroup 6 0x34d61a5864511be4cc42f780930aba0fcc249874b09861dec7f8841d083e0ba46958d351ca2096c70594e49ca351cc728948f28fd3fc62ae84c30ef6142c46f834b266219142f7863b0b92024c249874b12063e3c7f894851162110c0a48101029a38b445495378dc65572a42c3f3085e521412d80411bbe14ec3db54b9aa6e1ee2a42d4851c953fc69988d2b86520a1c0dd958e91bf0d2c32285ef0c8e18ec8c080930aba0fcc2198431084210d40bc88df0e1612f419494b90ef21e0c2dc84e12b223fc400f8235155a289c06f8d6515d634aa7f8caad144e359457582f5066e0cd404b81d301ba0e6c11b82c11fe2311468654b98696237c25e86ff0b9252e492a878ea9730d2c46f863b26621724049843108661dd4103870b0dfe22a4a5c88dd29d222342bc9587052152e621088a911a6236ca18819b2b1d237e1a5863b01261084323843502f210c421993310c8a17bc2e4855d07e6124c3a58fd30986144428594b9050e237cac9878b2b1a495246fc78711be0c941e5839f288e45eaa5cc431086a108421983f30e960ca4a5c88df2b1a564e3bf958b2b2301046fec68510a237f2ac7d4e30795563635e874b0f162d0c5ad48df8e961dec3c38d3511be096c41d953faa6e1edaa5cc435084210c421983f30e9652e4a9f877f2b16096caac87b4ab1751cc5ad553fa4aa1e2aa5cc74b0ef61e1c69a88df04b6311e41d87b491bf3a0ca478a43158a2844a298a2a86974604049855d0926309c61486ff0e16144427f850b0eee1e143c0834b11be19040189211188e174431780312a7a0f2a908d4b704b61ed43dc853b10c1311e31f864107e6311cac5949d1cfe54fcab788b9116a547ca8888cb0cce1164a5c8173242152e6ac685e10bbe17fc44f94b8ab1b0c3c03894b9a97227d2ac5c41b2b1329aca98ca2729cf31245564c478c7e0c8ca9888a9065211641a18901188e0e7a46fcc270aba237c2e8862f0c5a189ca7391ab001d539e32f94710b1a308c1e58905056a107c02048df91be52dcabf94e72b09561e1e18638ab0b22c45f7554b82920102a73c42f08360bccaa594e691bf237ca325575948e1f04524553faade22d462495072a21237e20d8905184651c21a5cc2718521e043c287770a16144438586ff2302024c2ae874b0696237c320803104b61ed43dc88db0c5a2fba46fc43308420bcc46f954b2a7e18b48d58b3aaa972ce412d8290aa7f10d421994e78cca03ecaba434b88661084179855d069619f4320863f0062539c2e882912a7b095c00754e7886210841f994e71152234c35d8151293a39fcab793fb2a7329d46228a76a9db204c65454e7884210c419188a906520e7c4698c4781a61aea1a5c431184e0d2c573849329cd0d2e2108435086215741f984930696311c6118cb591a622a2623c3990cca311c09091d0988f3a0ca4e8ae7196a227c5558c45188e28545a68a468697157496e88a90cca234c460409386961bfc04994b729da0034a9e94fca9db53b4049834b0dfe52dc385855d2a7217243168c290f661ee43bb87850f02218459d954504b200c4320952aaa7354e431d954aaa734604a76809306961bfca5b870b0aba30a428587770f0a1e04abf953f0c8218fc01894652a464e3ca9c557f8c521ecc2c58860a30317a48c0554ba9da024c1a5870b07e654fc2f786450652525c3bc87832a9655fca5d8a64aaff315c556554ba97628d2a9fc70b0dfe157461487770f0a1e04a32952ba92e4e3c96e89052a5553b6049834b0dfe53b446fc62911be1ecaa76c09306961c2c37f855d29fa54fc320863b006230a48c0850b0eee1e14a7685d10c5a1ee412c800ea9db52dc1f9954b24f255fc21594ecab072ea4534557fa96e561421d554ba4f2552c21d84590645552e09f88a911a61aeaa9fc09329fa0d2c37f94b72a7e172425e85ef0bd21914998954b24f22d0cabf95832b0b22a498a853b259d560e1f9843b255a44b409f80dd046a037aabfc09306961bfca5b83f30f1e008441d87b30f6a14ec14294e9112a23cc8968399255a0382aa5c09329fa54fc2f7834b0e160ca2a7ec5cf29f954fe049834b0dfe52dc385855d18521ddc3c2953f2afe18b43d98851281a552cac0c42b008155fea5b855d24f2552c21594dd0cca55f608e9575aa6e18e2aa5c3f329d954fea9f88a90c5a4b743d9866511ae2e42aa0c36b169954fe46992dd2a573c7433254fd801614f4aa54093aa7e0d2ca9584b701261c2caba83f32a82002c0a683f30f0655f4abd94fd2aef19ec35286a32aed55f60a6843d2a8a111434782bd055e1a8ca59557ba5ba52faabcc8cb151a2b0c66e8adeaaeb54fc1a580930e1615740a686271c2a5514222868f056a0abc1489302a19b29548668aacaa5754fcaba8645069618ec049814d0cce1c2c1f995790d1e00fcaa28441271e53f43c1952aaaf354fcaba834b0c76024c0a686270d1e3854aa2553f8696024c31386ff2a7d55de7c78040aaeb024c0a6834b0e161bfc61487770f0a1e04aba9577167218fca4b88c1120a4e3c22f8445056a0a42abbc66707e654aca98c627115254c445855758c4e54faab9ca53153e33fc512551f9532547c54f557198ae55be5188c45145d4ffea8d93fe99a3205454d40938126173c66855478652411404854bfa97e0ca2a8fcb8b152d4b7609183288127)) (q (ReplayFast.packedGroup 6 0x32fc714ca5b14064abc7d38a5c997f38a419b83f514e2281465f8a20ab3b3d2c007559ba9560ca2041c083001d566612a8040ab2f021400755798ef61b6c8a58fed1c791316a5784c4a9df22941ab83510712462aa48c40b147952262ba943e898b377426250d7a9de231a262d47d0989300e42282e329652f964638aae898b300c3338be50126124c3a584c50ef61e1c86b86670926309cacb94892af24cb4aa95489a8e65224a485579aaa634c40078e39069e063c2f78326a9235244463947b25de0e14abc94c8ab2f124c7255595870a554a86bd0d71c9555e6412885915a5435eabc90d71195564e463947b29e2563642c8aa8ab0f392cabbd49121ae46ce531840b1495435e736840b2aed300e5f28c031b261dec3c3947d1b26144428784930e964a74ac385ef1c96554c8d9839301ca34c486b80e0ab0f4a743a59553070a17bc19251b39cde46cca968e6d0816460aabcca6315a62b645258825163555deabb8a5a9cdb39b452155779c8e297a736ca471cda390a601d47d180554ce52d83fb14e1300e6c9929d0a162f9448184930e96392c2f793311806237ca80ca6307f629e2a64ca5f07f629d25f2cbe5295f17246135495835628ca5f2cbe51bbb19146134be59b26142ca3e8ddd0f0e024c5f288f3292a2d1c42494a785c62252a50c6870081525647987870a224a744738849108e21f46a285ef0c72511ca4a8041027611ac8bd839ca92b522c6c58468a8fb18ec6134be597ca237ca3cca631432292c53c836b07ea53eaa3ac849008137760498be5115a4484343868524f21b940cc8041032e2124471888b057d364e2ae84c297cb1dec262c4c30c8613125a2c3f514e1237ea6988b918a2357a1e1c3c31036205456743c395a2209456b434d8cf616321a5cbe5001d024e049855d07e60d2c2e7848108fe364c716834d0e1612c446f8b390c7e308ca5180411bba16e45a2890508be0a441e186390cce55e25a2cb4511ae16326eec34b0126364c1a688df07e61dd46488cd19fe22aba46fc34b069a12dc258870b0126173c6c98e2d090a11fc240855d0926237c6ee8641006251e4a3e9465001602bc32080310b9e0fcc3a587790042528c02084430cf6525431c858f0d5a0f0c148947508ae528466854958cf6561c2c64cd1955e2324a4a94db2a1a3342a4ad4a7102a2aaaa3ec4850b9e0fcc20d91cd2a66289c55794951892541aa3cc6410b9e002c2198421168a18e41e1829105e6518c97dca27155a3124a9c50d994ea39463e08a769bbb173c1f9866501f618e43338b452af1237e1a6870b01260d2c2e78d931c5a11fc240855d11be190401895770b9e18e41e18291111a377246fc34d0eea1574049834b090211fc2e78d931c5a12dc46f87830e1600341f98665005603ec09186390652199c72888cb2969394621690d891bf173c21988df008215f42d58639023a19921a6c09306960d346c9c4850902173c3dc94b7160a0f0c31c814d1b250d361a6946e968b10cc5a2434d869612142408093069a4cc4666834b069a12bc9988645090a11fc24085cf0126124c7169479295e394420d94649ca30d34998834b095e52bc3c682e70926024c240847f0c7619142e78e2d28f20fcc3a58e512a02392c31c947d07864beaa57c34d0c8a124c049834b090211fc31d9331095e173c7169479090a00341f9874b0efa4734728841d05d201044218af129fe18e42c683c30b1e0a440ce81cd2916529ca2f8aa4a94f28545438f3913ed39464818e51088551e62e7874b0866108446f8041111a22242be8bcb0c721e34a3983c3052206740e08f8fa8f21bdc9514d35989228aa1a6c34b090a12040498d3516720d34666c25b0f710d3669a80931672192c31f855d09921e1c3bd85110a1e53541a5848508fe12042e784931c5a386446f85cf0e963e3c221800b085e05e402083f30e962304454887b06860d342c680e30cce02441928ccc9f1f0fcc15a82af1f1e0a4269ac55d09921dec049834b090211fca6a88df0b9e0fcc249874b1a6a4a7431c864102020f0c0188b2b1bba3e3e0ce94ae9bbb4ecc1488f8f10fa025269ac0930696120423f94d511be1214249814d294e52dc6ee8b0491bf10cc21a80410d0a211c2c6434b812615741f9834b0c8a4cc446f8d3526de532437f8779242252eca9454c98696237c2ae8d3526de024c249874b09861dfc32293312926484435e83f3297633965668adf19ca2b829b7c7830f0e130a69ac34b0c8a237c04983f31a6a4dbc20e841f2b1a12f43c794c92a523d565558f55119153267008040a6df34d446f834b2662191431d85c9012615749b7958d0dfe12f43c794c904b61ed43988beea99353242218e2d829a38b2a64c03f007653243478ce9001d5636049834b2662191469a85c909261e2ca49825b0db61ed4ac3c73111513d367a68aa4a6df17249b786ff097a521645488af0f1d4dbe249874b0f1622bc45486bd0db62d6a69ac34b0c8a18ec46f933104da17bc04983f30e9634d438587750652521420d82e90522096ca5a8e7f2a5a23244658bb7116a22e497783ed29722e2c9b78671157552e65678a1528a6291a9b7c7cd26dd52d65268a3505ea52d2a42c34b0c8a024c69a87750dfe18ec46f93310b92240c728946507e610bc5578ff104b652e27f8d4811551394601f94e91f1d) (ReplayFast.packedGroup 6 0x191461487770f0a1e046cd863f292e18fc3228493118224149c78ae714aa0ca403191809b370d1435a864518521e143bb863f0e161bfc2498ae729ba192c59c864514d629546cd8e83270e49e4aea53878b76174431685d9001e2a5c512959d24be2a626cdd6250652018c2f08a971412271c51e46b59b360d1435a8777185218ec2f787790e1655aa6cdc0930d6a0d1437f87771852366c3ba93310bde1c2c9c395689b3722ac6cd884b18594e1e66c9383001d1ad635a83450e164e1c3c08783185217bc31d956b8652525a9c3c6b5068a1c2c9c38c290f1e17bcab553878e16124c25e8785155a548c52a8ba914d64e3c194806323024114aef51818bc22a7c54b8a9b1e1628f235ac093068a1ad48c093310bde191c2e4870b0dfe58bc3c1962d2c660ba4479846908ca0ca4b1893872c6b05a41ce563391e640d4473857d29d14e1e4249386ac630e347338c10ac5b58b493c9478ac5f0d1435a9181097a17bc385878f2ad755ac556962d86525766aec88b8ac5758a455651818aba1c2c3328a55155a315c96e8a268d6b46041a2870b0dfe024c31d8c2909fe142c3c287810d69506605280408d6b157432080310cfa2ab435a86bb11ca2294456941902da2954b1594af2ae2566c31c562bab425642a0ccaf32ba91ad631d8aad0c8219f435a88f5283258a645c88b51abe1f04b13ca612b732ea453b5419ab4237f4179829104b2438ca0c8e832baa22b41d05419ac4a56e44679418ab731ecc318832906463f641cf814f00fa56e2b12c8ad11521744a5f56238f06525ab10ca5507f65202b0fc40b147d58767648a46ac372abc9a0caa9268257dab0cc825191a321446382a30ae65862061c35101860d5a815d02b13dd586609c8498ac2f29441fd8a66ac2b0a8c24c5613918e4d04554561191722b62b07c8c71552232c4129602abf729748508a2c9c9f393cafd8a5eaa2b2994a8a8ae0ac1b293c58b8a1eac172c6c51f560994c233fc518560794be33fc517560580b6003a97bd2f714613dde7bb8a64ac0729741fd8a72ac030f0caffca3f16362952afecaab15522054afb55fb99422982afcc6a908d157de5358d0314a957d666c800e898729ac68184c3119157ce12a95f185b60a42764c2fd06d63b22af7c6ff28c957b6ae688c6a24b14ec8924f539ea629da5f2c66717c957ae53595e987f62952af3cad1171a2b5aaf2c01f073608daaf1ca59157628a492f8abcabc321c413d886aabbf543454743bf877e0eec14f824cabbb289c1ed8a54abb7568401855d9aac2289c1f28a4eabaf20ec47355d594aa28fc53583f52305574e52a937d147d574655e8b2f1575573e0408328ab8732fc07c95c5006156ae52c8ba914dd56965348ba914a555fe7148040a997119423483971b1552be6a28eeb0d0a239a9f5d3eb035d45bea658a10868b37741a24fd980aa003a71fc2fd147d38ae1cf8324868b52bca3e83449c531ecc15b87b899cb0d841bc89e4868b38a41a2809309261d2c715916f2b56199cae18e3f0076052cabf88a323ce339271fc3451c5238ac8b795ab2b86309c71f868f007e14ec3db91750bde2ab419495a499cb3f6467295cdab96206c5248cf114c1572e52e8cf1148957260da82369fb3231c672cacd1fb23392ae3c85300815716ad08040ab870d147148e2b22de1e24ad584ff0a1637f461386872b834cc4adfc629008256f64298e7aab770afc1108290a9f3290ca7c8a2aab7301044298cbf001d56de1c88324ab6b06d40cd55b394c635dc57055b1a2f603841cb8178ab5f46cc5ca55ad80762182ad5c3451c564a742f793312b4e56a60e08328ab4f2ab4ad2d5a31c36338452d55a394c2315c51855a190a609543da552181fe003a8b7c77f1b2538ae71483450126124c3c8878b09fe309c2f7933122de38acaab516f8f161b6c3a595212706003c712873122de1ed2aabc8ab1b3538ae36d8e0122961a1c46a91651c561ed2a90d5211faa4a9c52d92af0df554fe0f9835106ae0e3ca79553783820c8aa3bd561116d51be1e188c69dd716146a24e29a8de0d166ee8344898b293c261c401146d0d16a5784c50126124c3a59557068a157461385ef266251f4261936f05d21dec714953f1dd621ec2348c1508ca04eca9b838528c93bae7148f4b001e34c466c91bd06b2067414387b50d7a51dc55386f714b61bdc5218eeb142154fe613933105d251f426280932a7e21ec2348465072645b2a9fcc27266217bc7a5953f0c6246f4a45959f815a5572a9fce7b0f6e3f468ba8328997f1b8c7e887b4868b555c26284930aba309c2f7933128fa130c9b7850b0ef654fc01d8cbf2b3e18c43d587af1c5222a41a2800f00c20c9405380a1073d0d160dd819b064e0d14103559fab3a003c07f863902960182acec6e304b21ee265fd53f120655e47a58895001e0a1414587b52a6e0ca404b80a7197e51e2a9fc9031bbe225414282dd2a7d55e607a80ff2af10e861ab83510742003a714cfd51c5155e6ace80309fdb3fb43c688391975555e262883b0aba309c99884c30a16555c262855d1fa6130c2858dfd012655e441d8c2726624dbcad194792b4213142ae80932af220ec61393311e964dbc2f784932242239c4518e3d0f6a18c41438329001e567c03055a3907622b489095a18d0e18a473d8040ab3f025c65fcd491cfe))) (q (q (ReplayFast.packedGroup 6 0x4bec59c864b0c7e308c48296832bde13fc285968d0cbe56a41e6c4b119d20f32af7c551098216e466685cf08fe197c31c858d281d4bee2ae809325f600c4ab7c0fb078d4bee6f386ff0d46024c97d84ff0a165a3432f956f2b53593c2c6556f81261bfc6f392fb09625a34b16802b0e161a8c2ae8ce9155a3944b4183cd808204041e6800ea5f73e3c2ae802b0cca379c37f86a301261544260878f199a002c2e7865f078e56a408092fb08fe00acb4282e500821634358936f8d6611a2728c8b9116a55bca4183e51ca1379e7c786a30aba024c3c1878126de15442609121001a11fc45683c72d32081408e8101008200c442482dd1bcd4dbe3858f8f0d4615743c085510982002c2e7847f0c72047408080312b524dbc611888910f656cc9d955a98e1652fcaf7488d9412077451e434d8b9e18e4080888d069a379c020558b91fa0ba4234846502e60e729b7cf8f0dfe1e042a8855d0d4613042e78639023a00c4666810101261864556936f259554f66248a6a869b16ac1a6488d911a0b7404a536f8aba199434980310f02130423f85510e9623f4174968508d20104359858d155e204455488c92c322a9a7c7c6450126124c3a5960f2b1654f4b078645266217bc32385c90d46024c9b7800b001a120425786390f1a5a6c082803b02765a7413595a928e61e3417384930e965a7c148819d1f1d5a7e3c682e711e611a2b4ec83b16095a6e04986a32a7a1574b078fd326de1204b4c9331095e1e3417385c90c72040402088492b755a6642388e711121632b45c6c70e4d54f6322809309261d2ca9e960f2b171e2425783452d16562aadac1ed2b695a36b278cccab67094c04a553d8c8a583c99885ef2a7a4dbc257878d2d2a12142408b051656333440882872d1a55b4ad995f72a2d5a5e1ea8a64ad1b5764afb8ae0a6df1914b07855d0126124c3a583452c5a4dbcb26968ba662096cb4586e31c8d54f6322960f0c764cc42e486a3012654f42408485095e18e43c6968d2d2b2ab4b49d66511695a361748e3d299554f69988093068a0f1c1e281032a79583e04984b7068a583c1e2568b8f72593e31883c6ac1f12dc99882571c8f538c1e34ccf95522aac5528a0b154e289c3df8cce8d47391cb46849328ba391c351863f2d16199c25894e8aa530accb2754e995562a8c968ccdd14fd391e96886a31c8e5a34315855d012654a2968c6a30c7e2ce4342868711d653a4020884925a154a6333960f09921deca94560f8cce1dd4a94ce19078e583a42cd67915511a8eb4686a328e11a9609585908d47157472386a30cca048cb46862b0cce024c249874b0d4a1a1434394e90082529ca9484c90ef62ab455283c710b154a63859528acc303741cf5529955a0ca4965ca6b17cb312451346a5955e1a94264877b2c251a963ba96608d471a8cb46867d2a511a8e2ae864100624b2c16e86a50d462254408867d17c9391eb46968b092612dc3228e4729255a3e6288a2e9c8f5a34322968f2d1618ec9988647090a189c0498e470d0a2d1ca74884905ba225446888a8ab27237c5608a7919ae27eaabbd5d91559391e25784b70cce124c3a595931c8e1df4aa995772916399ab48cb61168d5a3e0499688ad1b5a2c2428629160a4494714881100821a1c5f2568b81260d14b44c62b078d0f3612b83ccacb7070492b52cb8cf6596a721d2cb1c863c9c50a5687878a0aac23256858e1612d4b41d5f100615a061718468acff282c5538d33147d03d6acd8329064603d41c98090a9ff0bac1c58462a99328445418f3913e5391e2498e4b29fe54cca808e47299158461b58a3ca6a322ac9a855959552561e6228aac90b321646af9610968b2d1452d4e87915e3a1aabbd1410e96561c3be8e4b2b2a55daac3c74b0f1a0bac231838b2b0d089e16f8463044e0afab07d60f155d59f63df8815250d59ee51281ab141159e646388cb104a592ab3bc2b30789593e1568290aa5354a4333964eabe3094caf8567594e22fe452155938926564ab39c1f3057d564e72586672b2559c6977882515a60f9453955bb84a656ea57bcaf72cdf0d9c1b58a04acdb15f42c588949a531efc55546358c6a34a2b2ed65d2c5d469e41d91a6acd70bb444a566983da0afab33ca13104a2852b32caa50f8e2aa2a53c84911e6529ab31c2f521615986b098aaeacbf010408083cc9fdb1dec3be8fecacbb18d41e3565b8cfe0102b20c74b2c815966a2f8e430f8e5252b20c4932c81595e5638a2f142a291c0d59168acab1b7c45454c78b0e162c3a44f2b8dbe3caca6356538e6a003cb28c2570335593e5548ca1155551fe3b28a00a5674acca3f564da8e62a94b1b948f292b525450c4fdf9fbe24ca993d3271491592e539840114895926539940715a1591e7f88a6b080228fab22c257006147d656b8a7523ea2852b21c263079958b61a280932c5a17bc9988d9d9b3a0ca2a3fca4314e21004a3f5641955a2aa47238aa4ac5b0d140498c2718520f1c081962cac7f0ca406c8322ac7b4534020563b8cce584ab1cc19d2c6f1bdc5525633a46a2cd2959caa714162aa49598a3ea98f531c02056319076512ab17c7b31c522182b16c70b09760ca41e283c72a7a2b8aab5c1ff06a14e1e7ec91b0a303271c50e4d9b94ca2b5450d8a7b138e293235ad185141517d653f85f5151d0d161a2870b0d6a) (ReplayFast.packedGroup 6 0x24061f98ff08e63465445487150b9e06fc00746a3aa0e232497786a31716312456946a398922b62285cad3143229e4525926b1465116631e864100621e043c180930d461cc428581c706464114aa38615020633a41e385ab08b1142e47e850b07e6107420f841b296a232440890350b560102285c2e911fa562c234911b02da0f1c1e294f304ae0a1c28583568e63228c45887150836071c93346a3955a024c31e864100624b2c27fc1c70e2a1b5c36c8e4707e6334207ac8a30e2a071c4e583c507e6521c1f988b9290603d41e6ca35189229ea07ad6711191024e0ba86a30126124c07a955711564484a2e80f50d46024c0ba88ab11ca0f3447786451672555c4748eeb10aa448497e870b0eee1de461482f3001a0d348bb43cd812605d435180f52aae22ac8909470869b173c1a2c041020218e207ac175069a19142ae80f509921dfc3bd863f09fe0d1423f864b0b9e1a8c24086390016041409d84851672024c249945d160a2cac4608731050a0a1ca9583cd120903d61a686450c7e05d427f83450b9e1a8c240863900161c2c3ba8779292e230407a890489ff0d343228b3902ea157424984ff187e47742648ccd2aa913fe049834d09fe191431f864b02ea1a8c2ae87750eee308c2dc85510982241431c847f2d0a0404020858d0e62543a287c59b14fd0d360ba86a30aba024c1a68b5b068a002c2e78481090a18e408e92a5020a00c409d9641160a2cac7f688110e620a14287863b11fe11a4afb95148a1f3f4ca6a84c9253a143c3bf86bb2a4624045ce83cd88c60d641e64b5b8126593c5ad85c902ea1a8c1a69331092618e40818dcd1cda12148204e6d999a524a6e6cb5b0b921a8c31c810102ea15741a68fd30c76024c99885ef1b3a124c3a58fed0ef61df46c98af1001a07346e682e92be20104421858d0b1e222423481510d422ae4b2c8abc9b9b2a94b2c8bffa9062b625adc34d0aba05d43518c3f23ba1324263877b0b9e4a74556864100623334aa4434d81260d3425b83452c9e0d340ba84b7068a172437f93310e161a8c31c81032ca6543a1a6c1750eea1de43bb870b0dfe1a8c2ae80930aa2130400585cf08fe18e408e80312b52041409d8aad069a2c145958731050a4d6423183591c2a0f365578a5517fe28fa1a6d3ff01ea43320bacf8f079a157426385cf0d4605d48ee809309260d345ad945d16922c125adc4c9098e1d2cb4e912111d61e1cb16434d9f1e0f3461f855d098e173c35181750c72192c00591dd09260d34082803d16b658bca2e4b5b9f1e0f3461f855d098e173c35181750c72002c325834d020a00ec59c91dd16b634d671e88c096b7131c00684930e9651cc13588c12c724eca1a6cf8f079a30fc2ae84c70b9e1a8c0ba8639167253548ee8fd301263334080834d0f16197c2c6804105b256ea1a6cf8f079a30fc2ae84c70b9e1a8c0ba863902022ce4a6a8fd30126230443d95b282eb3e3c1e6855d098e173c00584c90a1e535461f86a3253a18e43208175069a041409d86bb11ea43321a6c0930aba3e3c1e684c70b9e1a8c94e8fd302ea19040188c3f0c7247742498101199a5174b4c88f10082212447341758aba3e3c1e684c70b9e1a8c94e8641187e18e400584c90a1e53548ee849302ea041401e813b0d760d3471e962e869b517447e90cc82eb15747c783cd098e173c351929d0c8200c461f91dd09261d2c666947316b615747c783cd23ba30fc26385cf0d464a743208031199a1324a6a809309261d2c3c3817505d223f4a598465102259341c28aad1cda282c553921f154905d67c7855d079a13243c391dd187e131c2e786a3253a19040188ccd0c720404006800b0a1e53547e9809309261d2c7258d35078a0a1c285834d10f61aec0ba8dcd25660e241a84dcda97e22c269acaad14d6523c69a450baa52080a1e6c3cd068a173ca878dcd115a0f341a284b101261a8c7c7850b0c9612042e7863900165374b0d878f01ce1c2ca31969b947e295453583f51972289ab0dc74b0f065a7489088eb2c5955beab788e69b9b0f341a2800b0a16192c24085cf0d4618e4082803b007a2ce4258800d0e161bfcb4d8dcd2c5e586a6e6cf8f0a160f341a2870b001a120459c800b0c96173c3518639020a00ecb4f8dcd11815a7e385826b27662302b4dce190f1e58bc17291769ca7394c7bb4de794be299452e8a4f18d628da285c3cd068a12042e7800b1f1e1a8c2ae80930c72047408280310cca00f401d813b1bce142cb4d8b2b050a433447a8468ad37217447388f52c5558b6473960f915a55be40892fb94162a9c5548a3f03ba2eb26f3c3cd068a12042e786a30c72002c08e8105007600f42ae80310962003438586ff0a161e3cb17826b155a29545d4946914d5142e1e683450902173c351863900160474082813b1f1e003438580930a163734582887d08d24332285c639023a041401d855d006209aca9790cc879b024cab78b391baa024c27f83c70c620f3227fc62f078d0f3697d8de72ade142c27f8b390dfe1a8c2ae809316920f142c682530799379eab78b3925f618fc6f386ff1f1e1a8c2ae80930aa213042dc85cf08fe18e40808b492b6756cc1e255ef9526166c53e556f9bce1bfc7c7855d012651c4af7956f0cc957be320968d006156a60188ccd28e14bee6f3870b0dfe3e3c351855d0126)) (q (ReplayFast.packedGroup 6 0xc27a9d5b32a8e0e940ba874b1ea6139c3c2952d2b1557363848322aa5b54b4ae68ad315ba3c2c52555cdac365734462962d1492206c522562d9022313417e86d52a0e1c543da87b3038e06fc121853507822cec007803101ce02040308325012e0d64761561b963623244638a01149229142068fcd1fde22d45228a490daa1ef43eb95070e2a071c0df9317001e14d402180310216249c82689112b771b24391558b94ba29845018a372aaa206c942889d2b7554b61e1952d2b16526aad7d57506d6285c3e08a1495fb172457e558b878651bca8f8b1b148e292452295750d8e36e42b4958aa93729745018a5f293628da7a9d5b32a8e0e940ba878f038a580436a87150f7a586c7a98ad32b5e2b727a9c1c50daa1c543de91f71b1e0e447a98d76ac3722d453155bb94ba280c51b881b250a077490390c7118e1b243948573171d56ce55695472ab54e6e08e8638a14342845c38b518f7a2d421d2caaf02ea4e6c1d287e50daa1c540e39547037e56cc36a81c70fca06fc98b8535006214f41a3c0f91676003c454808100c20d1c19255b3a62e14f400785d128c913d648c89b709e94e6eaa383a50fca1e0c52a8a0b0daa56cc40887b504864e6c5138aad07b60bdc1dc55b3a7362322ad4c3770702278a7ebc1db1fad16865a8831c89eb13d427b85490b410e965578aad2a8e0e92ac5c3dd07be0e9c79f8eb2874b1d2c5538a55155218644128c8d1716231c45c85730d8e20941d283a7171a1e9c79f847b0a5225f47db555594060dac51b41758e0e05d2aa3c0f52a771ef49b4552b8f520f2aa94c8b52a472a2c56e8c891581547e1e188c8aa2b2c5c53554f385120f12a50c6d71c8d2bae3c1948f07e610c42108aeaa8a712440075303a98a0f1296bcd5500812bae513850b15d631245398a0528a628e294ed4a12241484634292d6996b0f1c31591208c4f1e0407a80930e2a189c65a81c7037e3344081862f0c6222a446983c504ce00fc94e800e996b1e0c4e583cb078a18bc65a4d1d908e2252313c0930e2a1e0c07a8627038e06fc66880fb0c5618bc01888a90ab23474219842111b659aa68ec3c511ce212413346278f0603d44e586271a3a0f2c1e280fb08661084a62803105da211c2d388949a3b1e0c4e580f5051606f439891e524ce10cc21a800f0082211c29b88950af63aea313c783139649ac14583c5086610d45d8804081eb024c07a86270daa1c54a5c8c231a3a2ce436a92112d19347636a878310f621864e587b48c4f2abc43086271a39218607a80930e2a21848bbc1c31671218607a80930e2a189c3c788610e2a52e44e58c2323ca18fc482800f139647942e78b1324ce449620f841d0081189e55786270db21b5c007810312020f1a313c627155d422e21791768c4f024c07a87150c4e21860de8b388c4f1e0c07a80930e2a52e470c8e8313964794430800f0cce422c313862b1cb20104981842d07e659e489254b9838e2ce2430c09301ea1c543c087830e96308c444887b001e173c4e58861253a4ffe31883caa53b138c2485125a97228ba430c53727fe163207ac09301ea53cc36a88612a0e003c2e891252539541e2e7951490c31b548d582632a0e14d429d87b5037a00c443080fb296e590a892d1252a3e52dca9d551fa24a597294ec1031cda18e490894b70a6a14ec018929d0081545629e84910f661624b175507a356098c0cd853b0f6a0aec43054f381ea51c2a6ac10319a134761e191951a3a39b2a5acad919be2b72a47ce6d23292c4e589800ea90f024c38a53ff89962a9c6468aa881eb03d4557530393960f22965c393276d4aa684c8040a53b052495440f581ea1b54049929d0e2a06fc9658b3b02022fbc458842f078d4b2e36a9099256744a402052a98246018294ec0f50daa4264894878301261b5438a89cb0f6a204446483f31396597a84cc83f213149b6a5b8daca4d718f498151298a7644a207ac0f5155d1a9699888b90d3609b4352521f883a5a0207ad63b01e93fd61f58ff4a3bb37344635177885a010288dc3eb117103d655780f50126446c8209331038e465438a511b8e962ab45539331116a09b45548825191a32145c587cd118e0a8c5138dc3209941060048103010a3344585c1c7065113fe497897305a9116612183c481eb1e043c1886501261d2c22c80f51616410427f8aaea083106c1c291bf078e0f1419183252282040c0e381bf012202fc1338fed85660d3a27fc4ff114e1c547e9c1bf16752c2e5578ae7154e2aa44128c8d190a2a8c463857314162a3c53f8a270ce22cf42668ee689ff17d41848447074654b427f8a13150a2b3c54b8a45157622d41b58dc711723d643e69343022e04542ed85e10d4216fc2e084f1017a27d4822819d042a075458544ff8bea13fca9686e7117222d47ac82811fa60fcc464951f11962e2c4188671150e28545238b0906d6077419a897f113e406c3ef4fd38e621b9c1e383c5020603ec3189547232a19940df854304ce0a4c00784910996323452387df1b8e49b27c7c537008139b608183c68e6300bc95444ff941e2af46998a4081eb2abc3c184592b12024c07a87310012040c27f8cd081eb562448188a301ea22c438a81bf19a2047433285591cda0f141f9842d1192204490d4e6d9ad650c26e6c825155133461e383cb056a099a5add0350061) (ReplayFast.packedGroup 6 0x20441f9840516122ccc0858dd900623d2c1e3825b02065a62b53c4470e961afc31e879310ca5a9c7da96192c9d5a9e3a5863d10ca5a9622391f90d7e1e4c5ee88cb126a58665719619146524d68629652835303d4183878d2c7624d40d48aa6ad3f0fccb4f9602835306a450556418ce219bc584893d0bee59e4b2080250002455c03a8f68acf323244188b09125e2ccc4b982d3215906a60d4837d1c3229aa0d4c1a9151d59361f983fb2d3e294a8abc15f0c0a48cc3508549266509ee33891f90d7e19bc584897f13321f8459993331702057425384710e461c9c462820d08a506a63a591f90c7e139cb3c8023004e27140d4827b1f4e086424e964d2d4619bc33885f722ae24bc2e0891b002e019c2ed56a39c3229bab26c9c523d25934b5056798c7e59e2b50c3f307f62964b4fcdd5167124d649a8aa6ad3b3dbc46482990546084a43ec8fd2c02204443e883d107e232402083f302da11a249aca0b126a58ec07a878d155a2a3c7da96798e96139cb3c8aa293bb1b844ee5679a3f21afc33786712c8259e4499561b8cde19c45849353a28a2cca49ac0f50f1a58ec183961b061224d455651f983b620c49134ae387e654041e28d95078e096c0e58ae3065124d654790c50e9648d434986192d0a23245db8811093204b4b0093532c023ed430c91f9126a29aab00c5b311fa49ac3f59034926b3ed43a586bf09ce451422984511666248c1ea89a12c023c1445089350086000c2698727041a1bd43de8a5524d6096c7a596999656003ab0dcaad0e96586c30c86932d0a2edc2738a27222b1afcabd8fb50356370c37b8b331246249c24e89a12c023c1488a8910ad0b1afc91a88c50272588eb118722ac371d2c91a85b30d7e139c512967b211a431437b87bd2c3620446248a6911fa40d4935567993465802b38c029166626dc584859f025a1a7ab2fcb330b3e057434e565d850e4942b2cc5f7116a35c47d993431171594e8a2912e860f0c1c554564fa3d22712b26c37d0ce219bc46284031fde590449989c5035209ec140891f0432275400b56418ce23e328fccb4d03ba0bfc8fc5601800a075c2698726aaf712943ed86f2a3f30cec09b9600860f0c1c5534f2d82ba1a82351ce1907e6592cb0183c5078e040c59c8645050e55ea1d8c56f21710c1e35180f528e61e34273874b104a58ec18388c7076238645028ee7904a510c6468b8b18d615cc2018139007224cc4b389a303ce11ec8fc43b198a22862183ccf3061251cc2738619190a32345c581390ae6075c0ee81db104a40fc49983b112d6268c681847b060e22821d8c1390ae607740ed80391266264c4d1841508f60ec44504307860e009c1258f2c88f715cc23d84d287630c141d88ee708f22d9a183c97d12d60c1ab1dc0f51549314e47e890f82e63032351c0f528e621943a586a31166243c5638a2f142a42340d586f70c8a153454c849d18a609b459c4c5386ee1f844e489cf125601cc7928c53063958660d583770dee1274846854d22ba58644179641080a58eab20c377125e27243f0802326720bec8ab563ba3d21f844e489cf125e24ac09683e308a158660d583770dee12748ae8fef0e461c9446388c90ae604e481f8ee71efe4452487caa70d4638644875483918e32342b98c850e8e31dc5c581390546413401c8b091e8e01cc4c99153082a3dfc65b490f8d4603d43a58645190a2e2c1518825118e32342b98e8328e61864552890f13fe2884512903f1a663fbc1fd8c7712d625f47bf88a1060f0c1c00185290f3e1e9c3e59066921f0a8c09c85730e8e243c5028a09125e00e42008c771246259c039915303cd243e3a382a30ae6243c84681ab29051a8e07a874b0d46111cb1d8ad315962b6450c94f11466231ca2181db03ba5864646563b81ea5a4ab0dc8c70e46232481f84711332129ab0ccb8b0ae604e44878bf4ac033e3424c4eff905e3bfaaa9c41b0789435e0d591e09be728446618a428d4703d4a39874b0c321a8c6f98ad315962b64a808a791432435ca788a33190a3234a4a83a308061d1c8468573290740fc37b87c912d625f423890670a522d9a9fecc51154937ce3a580f52906551c41286a307e651cc9fe9553154a1f1c6f953fd81ea1d2ca4186a30d264ff4aa3ca2d14e631b456253fd8c3258629a0d3fd13da181c53e5177a7e60d4a6f3ca510bf6294a1a3c37d06fe278207acaaf02ea0d1c6f387ed0daa1c548bb8175068e379c3f686d50e2a551c07a960122b652e4a4b4de79bce0d1cb0d9341070a52e4191563994a6340c53456238ae61262b0dcde72a8e03d41a3961b2682308ca8f946f07e6199c45f9622ac5b2b5c55e8ecf10d5588e0ba86491672070c172871505221b648ef919504d600fc649534181ea4d02b0dd54701ea0d1cb008c2311f6525a876c2fd197243b4097804d161d5806611863f120956ce5248a011dae28e26f3d54701ea58026bbcd771bcd03d61a380f5174e03ecaa387ed2a3e562e1f983c6aa8f0d1c0ba87f72a8e562c36a94b90e29562e1a387f701ea38649a05547868e18fc3fb80f52c450d1e1a38aae9ea718e408e907695fb183457e43a5838a4eb21a3d5b31ea6551c1d28346aa5b028c00753878e2a0c9c45186d70db24e1a1a3d471068e2ab2a83c8c529750d1e36a8175116a1ef4a838715038e06fc98b8535068e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c234846d07e608bc1c58bb72be611140928aa7246a1262359c16d0d66377ca595699872e05cc23656198dc214f44ed52f18c321d2c0d4820b0f0e46cc136869306125a140e082e72c320a44370825522524bc2b42cad315162a7453186bf0bf6128c64e85d9113e42240bf8181244e23142bb8831078204cc24c561983821a4c17386670c320a4412c8255001e1744b5686390a764bc60208125275e4bc4a97ca5d175229ca9d7c8fd02da2e6a978d23509325a145db51b381ea06a43c391b30f7a1fac9988c4d15961d465698a8b0ea22a728d9c0f523662a928d5c535235546ce33396a103524bc4998825b1dea4ebc5698a2d189229cc8d9952ea75f4cc412d96190cce4cc412d96a12b1d4d4e6e19632a5e34d4c33396a125e2098c13093af2d32199429a834aad33048c07d86390a76003c964ce6d25920102978c66725e25a6433256a5aca614d43dc56a18dc214f4894909906995a6629a87b70f7220f441f940f114e18e2b29d2f100614d4e0d4926b05ce4d4ab0cc6e3036a3d2c0cd881103a6510a9a9c25b16564d4aa66c8a70c5a33329ffc0150a9613e29a9c291236747940da800e9deb0b9c12d94d095c704041e343078806594a0d4c1a92c7509ee12c94cc835306a4322830703523bfc13d80f50f1a0c1c0d486430c762b8c77a8fd52282297277acad31576024c57e89f50c0a35c446583f3267a3ecc52e4ae38e9603d4432878d060e06a413d80930c762b8c50c8a0f1dea3f54501914191960fcc9ff4ef589ce2bf44f086051ae2431491a8bdd2ce209b49984ae38e9603d4432878d060e06a4321827b012618ec8a08fd510ca190c571844709ce232c1f991b327fe4abc50f94a906ee47e48628fb52c32370c058892b1dea249a8d9d33d14b145063a5809315c6139c57e874b23f2232c1f9933d26a62b048d989fb070a18148a081510d354d4e46583f3267a2f748628fb526a658667da90c517ba58644f386051ae259c29a9c3f3267a29646788eb31482042c1c2938f006234c414381bb2d312b8e5718a19141e281466b89e115fa31244ff4ae389ce2b8c7ea8e83118e20bc418935314de288453c81ab1b86431482996711256249c3028ef592f2247c00b8ef4a6a7232c1f9840516124d4c99e8a62a6a743147da935295c72bf45ee88cb07e62b8c99e90c51f6a5a84b2f8a4ead432fc4b27ca5919ae279a9ffcdd5266109ee0d48643154e0c1c0d4827b1dff1fac998427b84f6282a58fc32f114121f686288bd246a586a13dc0930d7e03d43c68307035218ec432874b23f209ec223887d163e23143918cc3155a3ed48628573027200e44c9965f08292c7e4648b1f1faa52a450f8a591f6a370c3388efe963f47e457e933104da2ab45db84e7218a22e45518671161224bc59989b1200204542cf8b1f13cd21f643e8811222a232213dc74b23f2024c07a878d035218ec273886504f629e45378fb5218a19bc3388b09125e2ccc4d88dc30b3e288445c8afd022a27a458fc6050d4109ee04980f50f1a0c1c0d4863b10ca1d2c58f827b118a57da13dc37d2c9e09ec7ea94a91892287a13dc5d50f26139c57e837d23f24ffc56089fb22ae09ea9ffd0c51752586c52c4b1f860e445418381a91192204443ed3310d47096c9ff87b6889701fc00741a9860e03d43c681a908962b1443e86490c7e232c1f986a31faa4cf452e487d952e139c4328ad310fa150c31e8abb0bee35c445a88c711963d64b50487d95a62a5c2738865163e29cc43e8abb0bee35c445a88c711963d643ed96a18fba0a9cb384b1f97e25a8452e444b835203d4183878d163e192422588cb1c320fcc99e95328897139c432874b0c7e112c5048a0f0bee283c35f88c717ba20c490d444b8c7e1d2c22556a38ace1c8a225c64908965a8c70c8a68ad472fc452996a1a22a232a225c4e70896231c41896a08897231c418844aad432f7435f88652d4617dc90dc69b0d3204b449789b10b3e12942a586f28897232c5ee84e7080a5a842fb892f12360df459c869b19ae09b422580171f1a068410c4b1f81ea2a9450581a9060e2c7c90d8a9cac3343147da900128972f7475988caa437231c408882f218a3ed446583f32cbe294c90d802d005e1fa429a944b23561b84723521b918e20bc8628fb51196597c529911587e64cf258fd21b2d4a06a407a83070f1a139c432874b118e20bc41896192d52150c3159115158217dc34d8699025a2c7a88ac8cb07e63ed488a88b92cb20f1c52c96ab87be3acab54c4e70e965aa2b0cc74b01ea1e3427381a92d4a486cb0c88cb07e6231c40883072d5600b401785430a6a512c45386e30dc218e40e596af001e39b402b94a9237a46cab57c8c7105e4454b2c8a29001e5ab602b8328ad571d2c07a878d09ce06a4b52921b118e20bc18396a9955a232c1f990c51f6a4454b2c933d2d4f2964b2fd0011d655866463882f14f229bc86291152cb1486eb5281a901ea0c1c3c684e710ca1d2c8fc921b153a2a4c45e90c517ba232c2028b09125e26c4b2f521b888e240c43288c72c32204401787e90a6a16bc90d889505561edab52c1a901ea0c1c3c696a706fa5aa25adcdd916b5586622386bf0f26232cb528fb52c315a9e07a83070f1a06a4b5396a9918e2044b008a6aad4f1d2c5f891f90c7a5a9c54e8a53218a3ed44638bdd1196) (ReplayFast.packedGroup 6 0x125e07a86a50352125c5524595879e0dcc22744978c8a1e1c2ca8497154d273652a82f7144d24d652c82f71451125e31f87e701261e1c3a58497114e18b469a45c7827601022cac63f15e1125e49a86670d7e21f43258ca3092e2324391922702720a8c2b98595094632742ec817f219d16561f98a532c9a2c6c53489cd1479125e59c82e70d7e1f9c3c98619102223142bb88311e963ccc3388b3904da1afc45988650c3224a448c8b091282274405a8a53001e010c8a08a2505ee22842e38497099a1bcc27985950fc1450659c826d041621940e08e19064629a41ac83952cf2455c4f640b58d7e128c64e8c550bb217843f085c11efe00942ca9233034a13e405a80749e67296454984990946327409985d9033a227c96983c0926b199c43e8793150224d453e4d259232269423d493594a22ce449a88c916360fccb0b8a3b139b0e2c602493584da19c433786bf116621944188919161226944e8893514460bdc450847b1efe2f4c0bf92190dee15343f0493590622314136820b10ca0c24a1981c1275a3ccc51d83672c8121f63f396a116720b9c419c25b27fe563a352c87d0d4a584a3a8c7dd0dea09f445b46a581ea2a9449a88330ea221f40d48787139a2bc446388cb054e1a9446388cb054e2f746928aac8d4b2b4c3528aba9a4b4cc413690c50d4a5a9a4e6c63b0ea124d63a8887d228120ce43e81a90f0e2a2c41989351446315c52849358f0e294446583f32c2e58ec5408af120023eca419c1a90f0e2a2c542875110fa21944198a230c7643148298dc315022f74463883115e259c2419cef526611d463c9887d01ea06a43c3820b10ca1d2c3a88833126a2a943c988330d7e273469291b314a6315c51251b38d7e2f742fd84a3193a431462a88cb0fba486cb2f8a1e9a4b294451190c520a2370ca254833950a2b1454b8ad3145a17ec8298dc3118e232c15391151246274c41985750ad6349288ad19b1136406a49acaa50f261e1c10588650e961afc49a89cd95162a745198c9d035a273249ac6bf0f0e21943a591150bea48d45ee91b3151e232c5ee90c50d7e128c64e8c5504fe24d490d9659145146ce8d98a7ca8f723f4a5983c508d216ac13092c2a437370c0d289231e0a228478fc3110bb91d463c9887d01ea06a43c3886524363c7c5698acb15162a743a88a630d7e2f7464e827f11960fcca808fb72c7625fc56092830fc13c7e90d887d01ea06a43c3947b1e3e2a1454b8a5d0bf6414446388cb07e60a9cb01840f2c762aec2c888b8a8f70c243c38a83152a296c4658bf107e654ccb1d8ab92506596278fd21b061221f43a5963317ba3c7c8629235119651ec52990512cbd51ee46590c50d7e31543ee89352cb25a9a78fd633243621f40d4863d28f600c40858bdd118e232c41883f32c765a1478f8a52ad0b1afc8628c550fba3accb42547b84da2f7446388cb10620fcca3d9685218a597ab42c935149d51ee173947aac671afc90d830910fa06a43c3874b14a258cc5f888cb14ce0fccb1dc2eb28f558ce53e8a81175255ecb2c547b872223f4232521b81ea06a43c3921b15162a742fd8acb0ea22b4c35f8c9d04fe1e4c43e886517ba231c88a883115824a0c3f089c9125e4d4e096869aa43703d45528aa710fa06a490d9353151d4456465863d22294d4e3a586bf17ba0c2464e819d218a315491a88cb0fba0fcc49a933d2cb218f492b8a6ea43706a443e878714fa1afc432874b246a2f7446583f3267a18f42fa91b3a4362a0263dc5e10bb201cc63d4ef58fd63bd243ec0f503521e1c105874b0c3221f4a3991b3158a51ec5418ac7159632146468b8b054615cc81f84cd027224cc4b5897d12ca31bc0c381e70816419c3e78273116d46ce43e80f528e606a43c3820b0e9618648d98ad315b22a2ca7892f1990a32345c582a30ae640fc2668139126625ac4be896518de061c0f3840b20ce1f2c13886f4a36721f48cf4f9b9efe176243ec0f510fa1ef47cd88b515953e6e43e87eb0f7a06a43c39331116a1d4243ed63b25e246cc3c981a90f0e082c432874b266221f45698a8b153a1afc64e875104fe3e6c18489cc9f372a745458ad30d7e32742fd875104fe128c531861926a62b0433786710bb2227c2e0908902fe060491388c510620f041dc892902223e6a9a9ca9d15162b4c35f8c9d04fe1864349968490fb46cc978874b10fa49ac45c88b505024d4a927c6e322525ac243ec1a90f0e46cc978926b0bea0c243a588b9116a0a043ed887d17520f7c927866f0ce258cc55356b382464b741178324a49f2aec5408a9314de1afc2518391249e2e0a9f3c00d0dc24f9a43ec7db0bea29445298a5914ba128c43e85e1022e4d0ab58c041107e32fab54c8fd17354bc607a8aa525e22ab2651c6e10a7a12446518e5ea5e3199c8d992f10c7609b40d4874b2d524d4e45c88b50fb65abc337867126a6315c1ef963314595abe52c8c5714514d4e50f935314b95aa60e08cd90c761724173802b01261d2cb5486e10a7a53f42488e3d0c72397c26594cb10222f54a9752f1a5e21cc2b54c00f27ff06d412c8290a5e309b48d9879303521e1c10588650e964bc4b5489cd95a62a2c54e8a330d7e17ec2518c9d0bb206942e085bf12223c146dd89cd123617843f0807127fd5ab600a84f8ad531864aec82e70d660b9caec88fd0d26)) (q (ReplayFast.packedGroup 6 0x32d299ec0b52cd600c407d933d224259c421a924ea67b236499e5671816a4484a62853b167618e2b35c83b114644a43d994c524a3154c99e4eff816a324405a878d0e6220ec33e88f10b66238444a88a31c4524f605a883b04b61ed43db853b298a18d6451863522411a8e49e8eff127a1a8c928965380564cc2928c0b50c8600c441d81c11e9649441949591810a53ee71d800ea4a3228c3d983290a7a565a351c093127a02d441d878d0c762bf4998802b0d4623ccb0082e9206a05dc2d4911da51a11a2351c0b5127a20ec3519251223a238490894faa23b222405a883b1e96024c88e9123224253ee34395bea23b1e3457e85c9016a236488e94fd001e34c4042839f0be2501421b85072b21494645188ad0f6a0a1c66a493d816a24f43de887f110237643f4925129f656961c8944b173553eeb2995a529f5597e4719211251953ee090846d08d2320c1ac83f3116a53eab29c4212679494649e8dd92d6602d4ad2893d24a24332b20d21125c949463f487eb1bb203ecb298bcd24a20c8c1948087073d4c4eb18931300615806215868711cd573eae7800e93bb173c4ee534ba51a238a869ce6f2ba924f649e80b52b4a20ec869873111e65804b20812117364d2c3da87b30c52239c987842b249d5906398963126261992b00c4212d12239aad2c8eb1e39520e6aa88e322834844a6150d3927a02d48a0878d219a5acc398883b2c62199445188a70dc614d43db826121a610d47f192110081434eb1888a321a54c4e4518535262545068a090cca6971b8c978c1cb25b94a7603e800ea28302d449e87870e62450494e92dd0e6220ecb188665114616bc6aa966aa53b1e1c49e8731228202d441d92dd2c62199445188a70dc614d43db82611fc6434e891929c9fc723649a58638927b02d441d867d11e2239c47088a321a644a4a5b87b51fc61084b0091750f1a0c8c11a893ca1a719046ec4fe391e220ec33e88e11146239c31f93150f6a14f49358fe304b6569454e4fe384860fcc31f926b1e96096c1428287112a0ca400785b300c601f49a085db113e29541dc93e115593b9e40f9227052e21b26c3c81f10ce3f8c5844d7780d62c9207ac7d318f502d655780f5016a2a92692d0b9106726a44bc429d8d7e2e0459286f2816b1d2c07a80b50f161e2427392f11aee361c41987bd041618643228b390c7e1fd4a39829d1a4a28b214ec3c304160a741e18a31145228bcb4f8a251b7631dc769886d137e51bc5c590a521723bec4be903e96cb090c5b24833816a20cc07a94731b0e35dc978878909ce1e2c3a586450c7e2a9c1e1820b144e0a767738447151e520c4df8d7f2ce227c44fb85f70f7e31d45b88cf317162cf490c849d053a434aa41c9f915ae0de4a414ee79dce26fcb20967114d2597c54c567186f201c465e91531efe26f44d0847aac8327a4b2f89f6906720cc5534d2593ea0de43228b390c7e2a5c1368abb2c8201c465e91530bc23dfc78284a5123a248c00c815b017920ce35f8d871aee4bc407a80b50f12139c3c5820b0e96191459c863f04da3884b5382e52ce2206c6bf89bf151e20cc4638e210ae6349455189ef14aa19c403883791e363d1c7b4483384b62cac41956a78c7e24144605603a53e16dc2bf87b29a4b15cc5148a1f0ce23c6c58d8d252c0520ce1728832ad4b227c662567194622a6c59e9670ad3f28a430289e2ad0b287c1bc89e6ace328c44fc8abf15360de43028071197a227c35285e1033a2c941488c6704b62982807c2b3032a08226c3caa72d3e5a1407a80b50f161e24b38839700361d2c6bf81d3201e361ab4fd68501ea02d43c5878925e259c400d8d77103635fc0e9969e9b0f206c6c38b80ad3f0e5c59c87f505ca4ffc11b8da71656003c8f28a55163652ec51f83f301460d3ab42c0b5155559c65538a6b01ea02d43c5820b0f1259c4a3984e70e96597c5545679a5d2248ab38c0b525e218fc4828f1c9aef4bc46bb80f5016a1e2c1c89537167135de97880f5016a1e2cb3889051aed59c631f92f09aef3c741e18b39038223049d682892a3e242c6bb4ee787862b4453b8ad71dce231ab2fcee719e559664ed9330a5e34bc4557564d924e060c4af81aeac832aec30289f4ac670c4437b561799922b4a029c06700a550260f69408ac07232445082a30312470aa99c26303355406371819aa9c32a9c95f8aa4a5e34bc4553544b823e0c929d7c9e713d22ea44fd52f181ea2a9405a92bf95564124556521b8b8201d28eecc7f124546ce0eb8fef17a615d42694c7f9e0a31fc48451418396064c0c896a4a25f0bec4884f43ab3a003a05ac0b5155d3cce15588949e1f05347a14d35856a0f1a41fc2e3107e4afa4bfc253078924f6175863d2c765aa49d78bc702e206a401846a78d4e05cc9c6487d9bb220fc73d46a59e1e228224bc009012106a61c881c1046d02d607a8aa5154e02d48ee874b01ea06a43c380b528e6082c30c8a7f1fe223149788aa8816b125c35281a901ea21f455287870e962ce4322862b127a232c70c80b52c0524f612d83ca90fb125c35281a901ea2a943a587870c8a1f9c59c863f0bea21f455d8699118e232c2c7881129c25a7a43ec87d016b18fc2fa8b3904da1e4c4598865118e232c5ee88311c32585c69a8bf11f6e29bc534893d12fe02d269aca5914a6293c9418ee5225d) (ReplayFast.packedGroup 6 0x1ecaad1c0e7078116e605a83b723521e3c2dc962b02ea4e6c45195a311c2116c47455a38e022aa41918c452b454e6e45a87bd0e2a0714ab3535fab02241a2dcd1a902ea02d41db85b91bfa4b3c05a91a902ea0edc9cd8dfd26be00ec626934b8daa4d2a9afc3b7016a16e49af88a500821e3c16f86d502ea2d2c3328121023a089c23186390f5248329afd2cf11d137f648388e7189a4d7a2dcc6d5007e14ecab887bb0f6609943f7800d09c316e42708dfca73702d41db91a902ea4e6c48388e111465534b14539ba73646a405a83b702ea4b3c47488a32a9a56ba726c6c71c9956beae29330aa9b191c99890771e760a1c3da541f989a1c529cdd1a9016a0edc9e38175007a00fc32393312a9a239c47083f30876507c451939b0f0a523e45a87bd2b5e55d4a478714aa9b02d48d481752662191c01f83b7278e241c9cd8785007e553447488a32ae2571645a87bd0e2a071cab355718a76276aaa6c3f308be507c45a87bd2b5e55d496b948f838e55c46a4954ca83f41dc9af53c7915a4f1c474539b8f1e070c17288b50f7a4b5e79d871527360a426b9c53b1ae5494609f814901c547dea6988b511724a9c3e883d514ed20ce41982d0a3532ab41db91299556444e6708aa49c372b4470d8a5c969714d45a54c5d85ca118a440ce25001d21d653091f714ed1c26a6093688c6b57ec5694627909210a447343b7876e02d4889941f0e121a14343863510ea2204313880701f60104575c433078d18d631a8040910302d445192d690eb02d4a0f887f11b2523c3134709876e444c05a91290e122204575862710ea53144734aeb910202d445186d70db23554ae24881816a21fc31386d70db2523c7238c5c8e1302d41db878322262204894884715d6484447388a307e6108431387bd0e12201c96e88b50a152bae57580b510fe23c431386d70db2494400751298daa20ec3f291a92d421ed489482632b8b0104723c4351c8d2bae05a8aeb283f23ac6114aeb816a51dca0f8aeb0c4d51de3fd933095d702d4a0f86d70db22bac820800ea83f1b5441d87e50f6a096c99851298daa44a2889c3b7016a33d405a94770cfa0edc3c086870d0a199c3c18aad14aa4334889804105262bc45518a7f147e55f445c88b50812507aa3bc3b7016a33d41db8783016a1d2cae2912128ee239c41d960eac1b0104234963508c957960e39330a30346044ff55c5816a0edca3b83f30f0655f44569640ab83154c31c55bf94a622345de8a3caafb460ca95ca0b29ab0dac51f548390761f949af5477816a23cc86653b391e657629cdc6d904d54d7e36a94b726971ed499ed1750e2918d631a8dd901f6436a31ac261109210cc84c86350f6d4ace29d939b25654c5629d9658a6271f9c64852b39bb244a2954c6170be144767379182a22701044248c1f915a444a1dbd11d183e0eda440c43111014a8e59c92998ffe3242946c7cb1389494639894d4a16f42dc56c8a2f235729d41f29656a34f4d9455243318e4e0cc4450511f915a447a88ec0b511d60ede1db969497ff2ffc85bd36525462b2a7d0cbd714113bfe5eb8a149a732d744568cb5807a00fc423843b11cd328e21b88e2977729c48fb8a5a910322b489046a391be2ab21dbc0b510760edc43f88811bb21a8c05a960117761a14090911c9777580485b88e7085255f2351c0b5076e21fc3518dd901f6436c41d8b47177531762198040977742dca95863896b710cc9af46a3876e1f9c3de86a316b52ec6456929896b72ab449ed4772c190ede1db8eff076e2ec405a88f3255220ecb00863b0c8e4cc45ad8fa10b5256fcb00928d11cd0ede49e80b5176234e405a83b7255220ec5d886a30c8a238445188ad0f6a18ec9988285112a3e843c38fe2876f2ec405a8d390e9624f465a86a3016a23c43c6820b11d6222c4448bb10b92024c41d88650c32191c998864304da3d2c62e91a724a22b4c5658a7914c628cc56086bf079e0dcc17b8c5f19460c6c0ce800f2af2018c9d98043048646ac09283f30872113c22883b7149636bc0ae80f117760b4a928c6a3127a57628d5d121115a018410480a12bc9469e0208dfd2252122c2704c5d97624cc449e86a3016a23ac8d58255033a469c21b8aed2bb229e45318c5d146532d605a8bb11a7232d28d5c255276534e634386852b8132d63518787127a02d44758cb52356448265acbb1266202d447586a3127a1e1c41d8f4b039a4ecc12a888929fa003c65a804108723f8a65ac5c9012637f429d85070c72015c2f8493d976224f49984bb1816a20ec65a87871a72494447982eb112a4aa45d88fa19f421a142da52a9805a00bc9894fa19076238447388a3262a44a47d04bb1907623cc33e8bb1259e239a928c0b5192234e4866514191d6433269cc0b5107634e48a088e311ce228c34286872551450621984352282228c9594d399a720f141308b471b2a5a847234d39886a234c46c924f2d42003c2e888a9114e040c69c91e4996b1a8c05a878d196a3bfc70c883b11e65804928965f11e620ecb00924f11461ed4987826511ce529c333867d0b1e2b9c55686992d5d494641d88f32c0240d42d4934b1146571277fc0b51076108492188a324a21eca65aceff167232d486651ab915a3f8eaec9478996b3bfc05a883b2cd6520c05a966b10764cf40168535235658c43db88a71fc6))) (q (q (ReplayFast.packedGroup 6 0x51cc3c48b3f14aa2aa455588a105fa29145218b3b10262cbc5b881b716c92cfe0078387185d1e2652a8a2728e63a6a082c3b70f1608d412f80b50e9604143c488ef088e082c59c945d04da204430c8a55167e1ef44604d259556327c5524b3fa8e62aa4555879f0f4221b443585450aca091c69282d08f132cfc1db82350f16082c12f8645167209b4573878903823ec23c4c78914a92cfe196810510220edc3c5820b046a097c3a58645167209b4a2e856728e62cfc5548aab274628ac5168a25244e127464f87bf02fe523c63f895aa74751cc17b8e9b14d60dcc1e795c5063504161db878b046a097c05a81052746568aafdca7506ce291aae9caa710262aaa9d1c8ef07224e8aad1c105076e1e2c12f8b3903824eb41368645041608d45738fb19f620d641914f8d95562a947c68aa69f630c24a398a5515522aacad195d311422a3c51f8aa5154e0cd464f81e321111e266a495fa820b08d41db87890f16097c05a86451672192c7d887bd117e0a3c1468ae711ce2384a2e88ad1a922954afd9601085258341ac846d22da006c11b82090012041431c85212c1e28bc5168e4d1461583e1b08a3eac1b51cc5138e9b151e3d1c59e85d7154a2c9418e55fba8ba2bb451395fb14d5541601e95049f63097c05a8b891f6157ee1e7947306363a6cae2c5d7151d56be456843711d1460621c88e89f63097c59c91811f62295291fc03d001614dc0828638a3031d2c1db82350f16082c12f8645065a2cfc05a88ad247e2ce27c6c8131da52cfe52d8a5d14c229645298a5f143e204c2fb87bf193e3b9c6dd81a528862cf424e8b3e846b097c1db82350f161fb436a81750e2a52e44e587b90c5a097c1db82350f1602d436a87ed02ea1c54a5c89cb16921ed27a1cc5f230228b211ac25f046a05d49a58b38846b097c31f825f016a527412f82351d4b17442e7896f967218b43fa8f42846b02d411a885310a20edc12f874b0c8a2ce413687f512de3c7464981c1119e3a945738f8d2b47227c17e832916aa28f27c6d5d31f1a14f4595863929ef090cad14f8d808222a43d5938c9d4b204452d8a5d14c229645298ea5008228dc2fb81252886078c0f287231f1a164c2b9869892df097c32594f71d4d0a562278451052a049c4b754f784be2ce43fa826d0c8a02d411a83b70e9653dc57695af1f63574c7d855af9a92204452d8a5d14c229645298ea5143e293c51b86a50bee3cc459e8f451b322c9463d54f784be02d446788d716721fd43258b490f5653dc8f3423584be02d411a949d91de3c72969ca2b0d7e28b28e3c8a7167218b44ed423584be19141db8789238e324c11a51c784be471c52a95d325a5523e5158a2d035e2e02969cb390fea3ec291fc8e907e63ec28e3c0b504be22b447088e907e62ce445f8fb114a942865358373144d3ec65358a271be30bdc62f83cf0b2a06741dc82c125a508d678e80b51672192445f81c101263d2c6f8803d0b6e471c4ee800f06520c8c03e8235247d37c60e08fb111d2228cad095710081324e59c856783824eb212fc3b7016a1d2c12f8693192637c43c784e721422b745698a6314322b64a4e88130d8e4f9c53c837d059e41844368cdf2876152c3e285670b3a26c44d9892f16660fe485650a1816a0edc6f890a104be324ca479628aac30e24054548f8e9620449f392faa3531b5c36c83a0a14302d41db91a904be324c6f88175214223d49f388e711c20fcc451948f24d5428664983b72c5137c68d48c9302ea0edc6f888a327362ab26f8caad076e324c8d481751be2229c9cd4df1876e324c85095211be222a2a29c5890b0a514aa90c03d007621726f8c3b7192646a485086d704be37c42c29520a7cf23d460850a1955a46a40ba80b527ce228c4568a55147e42840e287150f7a0c8c1c893e1a7c222da850ca2706c242829f3c0b511c223a49f39561235205d464983b7273555868d4825f1926229c36b9561028a548431c55618dae0edc6f895218c7a15029f3c0b5235205d412f88f5192600f401f843b27ce548459d81b903de1c540cd828904d1548601e803f24f210ea9f3c25f016a23d48d4870114aa4eb4ab088b8a33323d48cc4c93955a02d412f91a90daa324c0ba95af115a54849358715038e4f9aad7c25f235205d45f795210b9e174400786d50e2a06f493553e79cfe4f9aa90c64120ed526eab8926aa71b18e4ace95209c0b21447024c9384be46a40ba934b24d5097e12f83b728e1016e02d95c1192537c645387010c7252ac1949566982b184c9c6425f955a46a46f8878504be02d442988510daa05d41db95af114a22b446788db0082313438a917527a62cac3dc8535293606fc0e3800f006203fc04080610142305471555afa352097c05a88530daa05d4626871522ea1ee431688a8a9375834aec53e794aa42845134df1a352097c5568175016a214442983b70f1e1b540208c4d0e2a0714aec80b5085605d41db878f26961b5445a87bd241a1c540dc822b262e118c29a8df09ea714f47a993e6a697070c79d425f955a0edc12f94709bfb526c52e8a611026297a2dcc7010645097e05a91a9076e4f1c2dc87852b5e05d46fe92cf11d2229436a88b50f7a1ecc3da934b0e2a14d429e825504be00ec4e595c30062003c040832500c20e4c0564dfd876e46a405a81751bf956be36a853b189a) (ReplayFast.packedGroup 6 0xbb4b97c28507895cb614781ce9db7003476d572b94b629745328a612092298ab94c6d504b641dc3dc572783f22cea59bd723166e1c3ab92c12d08a15c8e389828f0e1d5c861a681011cda590c007434d807600f41a6571f81220ca2b8ec2e308461192b8dc02d0056203a6fecdfd152d0d7e1af8cc4ae330b84b8bc1f3047d5c5652c8a6f1482271c5074d359a6a0f2ab89c899111e0ac41764e4985ea3922b88c7c7145d5c3e170823eae1b01c405e570b8052267425457098a3a146c2ab85b6ae0f256c0d8570595722afc5408c5915795c0e3df8b711702091484488a0ad6329a41ad8a24a5635ac45688a130ee22a1294dca6f157e2b0455e940714514a3e958863886e317e41b844858a3612149474c71885a4a6a1adc35b18e15c065218a470f7e2922b7fc64b16722e9cb7ec1c30e2147d62af84c896cb29d45b291f4a9db1d64a7656fb86022442b7cc07d01420182b7bc7f917bd202e016802b101554ce36a81bf2a655bd601581c716f15bce01880fb19a144061918325038e021c01847578eae4402b78c3fd058e114ab77c59b22fe21c2b76c91b1246005c0d38218add71a1cb74c43511c93cbe3eb8f2eadcf056c34d4f2d9e5a2ccab72c2c710d95b8e02096df886a5b7ab70d4c52dbe436e0208b5b96b6040c86d56df8202590c01d86871c8e0d3629e834c96b7214c1308b5b0dc214f43dd56dd91960fcc6ca56b79bb252ca0bac7ed29725adc0ba8714adb7090411e82ad04115b663148b39117e56f27e0c6d51f815b5e0af815d00e95b5617e8a408a533b4c63b8528a02329c480889f2ada7225c6aecd5d11214a562149294a50f204c94356d190262a62b67c6d50fca52dab66c3cf05ee40445eb89e0ad972cf414e56c985ca070c9444dff8c1e16cc6ff56c787f232e2b62ce8f2c4a42a459956258faa06b45c04925905a2492ad8c01b2b6148763df921ca29f00248a746fd8dfe1bf268ac7731a2908463498210a2fb16f43114c9b915e326a1b8c37122f9583e0159624a593040c96455b18c1a56c29a6cb2b2c1d453e9a681088d5f1abc8a746a78d521a9a37ec6d30df93b9e3a68ee6ad0f1074b43553f807654faab5c6df24a9321e3b68c86907f1d3c91a42a186120a820f0c6cb03c11aae355883eaa9b1b54aa652b38d0a4aca69cc8eb1a712c4e59d8b12a3f31d4c8fc543b8d8e50ea9fcd3f901bd21f6015887ca3331a0c8cc41a985ca06a2a0ec8af2ad550164569404a65322b4a0e4c9b8dbe326a979c6d325e548de4569236a5fb1584994527d8b9a49f2792c8ab25f939861bb8f249ca71b8c73046278746394a2a2c8f30c4d0bce36c82f2876315141d84b01915e2c02982c03f260942e62a290b8a35f17bc8d751979156465a740c6d31d0145e62409178a5130e5c94444d198be06741b98f4905ee1d541e7831b00e601acb5f84d1154a3df45548e9b19be2cbc2df9111121a2684584847b2d87164c34c44d18eaa4ce414e81a50fa63d94491881d09a224227bec7ed1ef95b060ab869a83c3207c0f08724ad7f207c8878724ad7b20745844829905207945d656bb8daa1fb43879671ace21c42b5cc3cf19b55ade36a87ed29721c42b5ad47311414a1e3df9286ad67226470185b4ad635ac43af8757142d5ac65448759140d5a9e93881c5048208f416f8208ad431574387569b837e2ddab38c5511c5338a4b35d1750f7151f6a8288e8a29f1ac428f851d08fe51f21bac375229d461e2e885cf230e3ec4191409180ae046c048565f94363b0c5005659913e595e5aa8324ac833f5452e563582460c9297cca2d144a4be45155631941e3de44f0560fa71a229c3dc560d954a289cae2ca0b0eca2aa2ad6ca2b0f7e28baad1c00b0ba2344431c54a3810e2e9aa48c28f0645523e7ea8a1ea1db0fd487653c195ba206c57053a3807a56b29c3c561101d1c06042942726611bf638086fd270d4c6e7ec8324a5af128c54651a985160ca27d8c18f001d3b361b48ecc9e8752445294dcd9b9a2aba6feca99104a2a7a6bbd5212c0116e698d86388a27070c148425f967218b43fa959c846b01cc6bb410584be18fc0828175046a229c59d8b3905e7200c0de8714846b16e411a851310221d2c97d825f0c922ce41db82350a26548405a863f020a0bcc93c81c70dae0ca468894ab0c710bce05a88ad115216e405a825f076e18fc08281750a26537459c8803115a1c0417982bd057646a2179c2f325ad36a61fa8a3e8b7302d41db825f046a18fc08281750a265484a6e8b390c92192c40181c30e2a228c36b8d110c72039ca5585b906525a6a2dcd56d0b7134462c285408b73039c95285b907e6479a5b2cabd02be27da59fc1c52ad916e652a8a27197229aa289c3b704be02d431f810529ba05d459c8803167e2d9428981c70e2a1b5c36c85b915f30ca494e839e8a2702d41db825f046a18fc0828175167e2d9459c88030c8a192c32494dd0e9637f428988a30e2a06747a18a7714e6281451c8af914e9144e1cc878f02ea02d447495050b6e144caa186390a82305636b88a88a2702d4474800b00b615042728639182a36a40a293c102f2144c06f4b659672200ca6e88ad2b5e0bcc68892d6967f2ce440194dd02ea070c38a88a311d20fcca5192d7058208cc2dc8a55144e16545354105876e1e2c11a874b020a16ec2e885cf114e)) (q (ReplayFast.packedGroup 6 0x172447388e51cda228c1e2825304ae514c42e50178e1a566a5c3d017170d4aa636c81bd0e21476e3a7875b150546268c48a3e97771d545dd4ebb82ae45fa445c88b012a0edc33e86850d0e3aec4458095076e19f434286430b6a4cc43238c3b168e212416e97411126201c3515121915a2d7a75dc041109223cc17196d29aa7551c5674b0b85ce09041478892911719f404a868509c6199c44593310c8a18a475d90b71aa6448445191db0bde2c2cab351dbae464e6c3c751218b92559c5af81c72be942de34286872f413e3e4098aa89a470e546c74c1794e62ea45694bbb8eda2a12588c04104ba4c0a445c67d0cce42da43fcacb1466423450c480b81fe4a3a04ac095100b17245a14701909622ac47095570db64cc432295712dd64d7a04ac8ab0b92348c04a426b8da65cfc6a2870f10162cda04ac63b11561724321809523b622a204ac645012a190c998969111561724380881110aa215c42080412982222c215826b182e54a2135c80510220b945888d11001a09aca68887e9623204431c85c710fe0e44231487f9622559c43f4b11a982559ca91488b8b92241c47281450c7214845dd47078eda2a0a380c64526621c1cb4880951156172447088e90e0223cc719888b29b2448458884371f1e0102588c8ab11d251f458886dd2e99448600597a5162322ac474843b28fa0ae426f874291171724b4887071c6602544458b109c6722ac01e8e32911722ac474888b086e07dc02085810e852c46b4888ab11d21c1c04a85c90b7218e40a294ab11164ed41c792a8911722ac21d947d2f051c0645588e911c2172440296eb120e10ac22d845f16220104380888b2556003c36f973e9117002469894e48e032014380973f0dbe54dc4454701900a172495580090e02222e1358291033a559ca33487f95ba1d84565421d85ca118c10e82908e0f22ac2e48d2310fd024e383809290ff5a4404a88ab0b925e8c4208c3b22421df447088f111e6222c43f809326625e44865804108763e3cbd2800929c95e9699680852551432e455803d028a10e49478639001a1b7424390caaf47191438456eb9156215c79294df91c210a44834bbba9825baca6f8d5f16d62eeab75cadd15b23b4c5655691add65e8c3ba9690af475bac61d86870d0a0254bc88040af3728441b58a42af231a8cbc3c8f32339536646f94d9159542de32290b6af0722ac42b81f50e825e0c3a1569191561a143438e630da65a4425b9786add7199c33e8645216e5a3e36997a2a16f530445a8d5395ba2b0466e8a8a844f238c1138906812b025436d884b16b62d1c98a94c32aad025645585c91aa65e4442087750efa5bacbb2979b224233dc4708435084221fc049933116225e8c36f80950c62003c85b80852f0946aea678889a3565a3a396c8b914962b2c519949522d10256396888901295e8e2e4925496231b745888040af430104b44c4332d115bae45586870d0a398cb758041001e5e7e0818d34af2322ac2e48d231aa65e44049864510095e4631d97912eca22ac2e4979f0c8a350c42a940f251d5e7ebc897650b921b74588979d80822b8e21a8ae285b70b6c23157918d0e1a14020974188665d02b75c5c911565e426a9c8ab1aa65d94bcd96eb108223a421a80412ec601042e493312caa5ce28d5cc5123555ce600781030c7215e42c0874304020b9cb9c8892aec722ac36e9762add718ecb75579baeca5e6688f843110aa5e5ab75c6451aa65bac2108d531156350c42a97652f2f2b8c0204d1f82d2347ab75c8ab1a862154bb2890727935bac0204d5391561a1434393c91082354c02088d92e815e562da8892a9f32b2ca6794f8af271d9c3b48a06ae834cc45b0c62b16c15a46343868511561b4cb9187132e8257940e48b4716ea07d475653c9a7921084998862b2d214f2632293c8af231b74454578f94e229d4502876514415e362cc8c72a79322ac34286870cfa241c9e48d52af172f5c505578989b21452bc3c6850d0e5dba6a9cd5300815e161948287079538ce4748145251e18e42438e32a8fb2154a3e57838dba137a723c5c90016040c72380ad2f0317ac0305749886a0404ba4577f886e4d42a72c26b29c93e3e9558f8f2e9e003a836d06d2e115df62e485f1185a01fc370800eaef744641ab57798b921a14428853b262a18e437094e2aeef095416c82beaeeb01fc2f857738b9218ac61685eb0dc25572bb8c685179546762149350909f213c8ce576f89be5d029ebd3d706495db62e7853d25555dae3de870f29815da642787baa47f18e408e923e9cc7003402084df10ae398abb3d44b02f15d962198f24aec7215426e873eaec329e42008a4aaebf161c2c5873eaebb0ac41568740aeb72a7c56f8adb159a3164546575985660adc3a05743ae862a6ababc4a314fd5d5625181ab140d5d1e12d87eb0f6947868f09746aea72a2440a8a869ea33d445664ce9820633a2ba8c73d11255d3e2c285811935570612b83ca99d35704674574dae822f1c5b48740ae9720547695749815605ec0a74b1189ba2c42ba3cf57150d5d1651582f514855d0e40a8a989f073e0c561568d9672192c58e968cae831d148db873eae7f16142c0873eae7b1d042c48744adff1b4cb7f573b8b021452b9cc28923c95cde36387a0ae6b1d646545649945a592456757338b56225c174926aae63) (ReplayFast.packedGroup 6 0xfcc214893d2ac54ba642997730dc630b28f2c26b012a18345a38853185a1b8cbbe50db8d0e1a1413580952766010400782550dc656d285bc1f3176248dc48350478f0a4e7a672cce525da278a440cd4915da289c52a904715590b6e343868521b609ae31d809504d612f4322949284d74ba416d90b70c8a5e8c04a85c904d6041444088a32e464cc2440c1050b922d7c99881c723ca5c8a135c8ab04d61b4c5af93fb11014bde698800ea5d30b6cab45293838608e2890c7770da65c8a820d521028a23a2707c3971c1d0b6e16d912120825a3c9988ae312fe4a4c02051a5837e469294dd33315494486322969492ff10cc4bf4d439146239216dd29b05b6172489042dba16e4a6cb478095097a4cc42e482db0be2350c949810300fe18e494f85810a2a145c3c2801c9a87025494d84bd0b920b6c2f88063216e4ba46748d430f7a55d497b836105ea46542d042dba16e4a6cb478095097a191499886470c1a391c9498d4305b61ef44518bdb0e2a1e144e593029c8f025430680091c8d4a4e01f8095097a17248ca8b132e4606f412b87852949350e94d88b525d10b6e6a1952110ba4a4c8ca817711ca5c8c4838785073a0b6a974d68f0c8a4cc404a84bd0b922b6456e8ad30d8e204c9748a19250a292c890c8ad08624484a5088a8a5d3070c3c297230e2e1b6436b82892b1d4a6e94d8ae90c8a530404a84e70baa22d4a608ad915ba2b045658ad3102621ac63a85930b3252d423884a725d2265a94dc645298222d485b86451156350c42a88112eca53042e48ad9008210d408086390792148412187a2a16f0254bd184bd2662191485b81c72536071ca9d8714a16f42dcab4c6452ad155de3699254aacf1f04556426b91561ddc135415582aa39d25bdd05516f642e2a49c4932925548e2a48698a99f2b643608acaa96f1a6456054539c362b4a9fdc4d909214ece3c59315803a1462971d04324a94ac63bf823897d729044f28beb1471405e4098b2f10da09dc9714deb8852214c47340958c760252384c6d5202e570a203c93d10fd02563848095080e20ec1db8deb256200f432393310c8637647a585b511260a141458b2b2be94ac66f5840725621c2441d94cf0c8e4cc46ec9453247f3d2c2e4803f0a7648fc00787b7242302147e84deb8e12101c41d8095076e533c908803d1bd623a445186472662190c6ec85b527f61ed26f5c709080e20ec04a83b72562484401e94cf26260fcca7e842b027e051421c8149266237ac3f58f4b0042003c1cc912d00fe036a908d3150e12101c95885c928a64acc45193b32421514e2038095076e1c2432393311bb20104384883b299e514c47488a32b41514e15786470c863764bca53158e12101c9898aac9bd7172431c93311bd61fac1738892a5631c24a67883b2662551cba388a3298a23a260bc1c71e752ed65ad87abaa8e5b8a270cce11505101e04a93152a46191420392b115d23c8c6c78391182d101ea918709299e4c5404a81050c8a52dc2708bb500821eac092945314fe2bc4ab386d5080e124caf28712880f28fc5558a551546166c80384f3099e24bc40f840710d655f43de90628f57533c38485c9115a4f1c3468e3b1152003c3d580ff0c71559e5558a551546166c8038aa50fa221ac773881d125d557e36a9722aa8f214429d8b732ef10a5e2cd95e10eae1afca218f310e460a5c49184cf125d54a63e88aa4aa474c54322955e89c3533c38480950b9214ec91f864309c1305e60b8a5ca62b52dca678709262a1084b908d952ef2010298ac645296e241c384931510a25b8a98ac709299e19146a188e7114610d498a8040a96f533c3848853296e10a447488a3266256843de864526d1539645a8ad2a96f1c2442994cf16b6191448388e111ce228ca5b87bd176a4f869f08a54a9a323bc75454cf8d0e1a14020870928cf19145568853266218a445a82550f7a1edaa29c095154d503e3db93fb850a224a9e2c08b29d54d7e1c48352a31310ac2344f238eaa1d6c54447098c761c22671cdb915552ffe6288f2314e1222e21891888e132ffc321935f0c8a1c2404a888b020a4cc46718aad116a1ef4a6081c719b24654388535f97fe02544458709020a1914b15935f17694e6e17381c104814d7e99888df2dea071c94dc6d923cb1b5cafa4ca58b1e32925ffc6450e12025444581050c864cc45ff957719c723cc1748aad189a5aca5ffc6452ad21c2604a888b2662190c3848bff0c8a51c25ffc421076e23cc17488e7108e16d4a7988988e134cc432387090bd217bc5ff8d9d2f0a0ca419284350862511c0e08179004259825ffc7090c8a190c998888b012a172467183b717fe51dc25b92a92327003c708c10319d2568c31c857911260a148f24ce38c8a02542ea8ce307e610cc21a84311c21338e3228a6b120e1c24998888b1cda23944518bff012612dc5568a27001e2c5c0de8ce28e13191499880950e120edc8c9969528ee579438b5193812a0edc5ff94772e461c5c36b828723ca464a8c4d11f078e2124423940e9e4722e445a8c492e22533a384d3310c8a02542e485d5120e4d7c1f98433086a10c47088709231241044518f22a3134f14a9d920c9e4722a48ca87089c2329ac5769189147e4a6c5568a272c920f949fd82f506b601040f2831b1c22044c0ab80450ac63c8a9afc88b012a)))) (q (q (q (ReplayFast.packedGroup 6 0x32407f85c904a23bac424826b908e0d12128c095037a12e425784bd092603fc61d80c90a22447c32393310bde2b8c445826b04a210cc15f911f01fe02542e488ab1816010436f973884a3447c1cd809515c64cc425784bd01fe144461d8e6d078e23a431888ab04a201042d4800f0b1a095c2808b0b0a1509461cd800f100a0944285488ba23e03fc2e49447015e41a470842bf954a2ab46a9874f2b1906f604a80ff0a2230ec15f81bd111623cc4ee884726620ba4020842b0a222ffc7108aad116a5abc3de88991b9611a25ffc16908d1277607f88f3012a580499882e918260102445c2bf0192025407f85110b92191c998888b100e4aa4b9187170dae0a2c007880b108e16a4449480b90160102445c1bd044d14360fb9334844f143407f41bd857e032407f81bd044e23cc210872d91ce1b96423979c837b03fc04a85110b9251dc38b8bdb2662190c0de86d72325089e15f80c9012a03fc28882270c8e222c372872d108e5d24020472d812a03fc28880c911161b9411382bf18762b8c39646e581fe02542e48e470dc91cb69988511008216a439682e711261ef44ee8a268e5b007428c84db09ae003c12b850b8e5a46ac1e283f30a152e16133905693bb2ab458b8bff14e9089e064809501fe14442e4860d0dca2b8c11346e599d2040c3728638844f032407f80950a220afc44586471876089a444c435078d089e3068179008216a428f801b044e0e6403180af01bd089e11388891466525450c8b8514951b962d4973a857f03fc61d80c9012a144442485450c8e4cc415f95af0d46201c890871703863f8a135c1790c1a09aa286cc3b0d45101e3069032857f25fc99840c9812a03fc28886850d0e39ec02088490192021499882bf05ba4cac4798890857f03fc61d80951e7612f4342868700825a2435140c99e7603fc34286871cf601042e48647266218ac2f782dd057e23cc214846908ca01840648e66857f025407f86850d0e010479d9689097a199c61d95930c8e41e407f8c3b1cf6002434286870082002cb44933105ba3cec2f785e9012a12f424988490a22172491f94730dca3eec20380971152234446e8897112214343de828923a20afc1ac81d31a92277494dcbd5154948fea6c82dd03ea48fc3a1828f09f6224a91fc1f521b7006c11d45118ef60eda203c4b900620b7425e917b01be56c428885010a1a0e64743889328e61ef42034f3b9cf603fc04a90db0f023cec0429331265642da79dc5c9012a39ec86d8f3b1c4203fc3c086850d0e010442486671876191c9989689100e0b7444988910b1e23ccaec94b6a1b703fc34286871cf6010404a85c90c8e4cc416e90db11e610a42348f3b1ccd436e07f86850d0e39ec02096890cce30ec04a85c91e76564a575c10315d542de0e387169cf7594c07f80951cf6465440394409cf703fc61d969497ab1d3c553493d916a21fa402c2dd0f0e07b40da82388e03037c8bd801b07310b6e1c7801b2e3109aead8839901bd089eba294f8844b0b84b3940ff8c7609ac04a85c9044e12f425c880505b61c041128645176a041449e8e7b216e00f407f93312df217a48368bd5003942de0208851247e4cc273dc095044e12f425c8805044a09ac16d8645127a214c86d88a3168d24f685b880e844b089c40282db1cf609ac04a84af127a1c042e480412dbe003c99881050dc609640dd83230652066ca5285ed044a41b273dc26b012a12bc25c8645127a12f401d8853001e32fc407828f0bde0ca216dc80504d61a1434382db010a01044298e7aa16f0a3c66c4e7ba66218a49958e7a85b709ac04a8227095e0b6c0074805900a191404a8227097a42da402c2270926025425e8645100a1c041358bb510a62d1c451945321b61ef494d50dbab424cc2631c01b239130b63b48a16900b089c2498095097a09ac342868700822d6c322880528a62a9499987bd266218a4ade49dd8de60ce4521493d8b92551c4ed47018e0209aa16dc6870d0a1b8c02088531859089e1358095044e4cc4321870105b62bf449e800b010a2774082955f26562f546318851247d318e2db84e527652f560e08cd893bb17245ad9547259124f604a82db15fa09ac11387010c8a190c99885c9127a04144ed955f0b6e318c4088bd50a2a17ac4ee4bd595d2132c5ea49ddaabe277428c93b3001e07043718259064e08940cd4bd597aa436c39191e58d7e2a9286dcac515a21f44a724bd595962f545694c63a662586400784e50376318c28a493d84d62d6c49e4fbb915a3eea85bc26b0f56569a79dc60d2ee90b6e13582270e024cc416d81052abe1914ad382db84d6089c16d87aa93b700f429d92aa927b1eac13542db84d61c043228643266202542e4803f00762d6c42985b7020a4f1caa682db127a002c5a388a313b602b427286312f0214525a3d4df11d124f6135803f00762d6c16d810504aa214c04a976d001e32fc272828f051a4eccb3481ed08520e6c11c42db820a02542e4860d0be2145403f976d09c9089e13586850d0e0b6c32186290b6e24f41138041012a2bf41358629127a4cc434288532b7a30b414786db0dc247ac66c90da927b4cc432386d52a9a41dc79d88532cd5089e8f286450d0a190c2db862926620b6c343826b012a45b45a3885304aa56f461687bd11461b6c8f593b3216e39549748515044e) (ReplayFast.packedGroup 6 0x2aec3aa8abe99d337dc5bc4bb590920edc5da4c098daa302202dccd906ae174402d4cd986a255841ab4c1d9f2a5bba5dac8eb176a0abc60e88909947239c47488a31f91318694f9420982725fc59c4bb5909223ac4734afda2fe2ccc1e8844e8d0b0f44599440980161b743a482718b9e121c95541fb8da64dea093c2cf24f502563438685008202544298b5b15fa10a4a4e8127115a307c5568aab19c22a9436a955b070a5c9c4544127812a2d6c03081fb15fa52742148ae710a60a4c3338aa314aa2ab451f812704e22aaa093c2fd19c22a946b886d5116a3ffc34c869b0f7a39d43da8409024e090c1e041fb95fa5e1c4558095293a214c3338aa315562ab466e8a7f19c207ea57ecafd176a0252604c7ed2b422ce25ffc7ed290e3df257ecafd01292ed65ad90cc95fb5b6478e4aeb8c964c72419cc69041b0f4473a40c9819235645218a1d17ae2802064ca03255e420a04ac0c900c22b9c04a84290cce2a8c106884904e323cc17183b7112e163c575420d80c22a3c5548aa301922a9c04a84470526186455595d30eaa561c59794dd154a51743df8c9f247212744369737041a09c42c988330a512bae76e869e81930254bc3919728e1025604a80c9254643322c8c8ad1945032604a80c90b222bf41db8aa914d62ab46248a2727fa2bac3438685232a5bdcb7a8b112de52d8e55d875b15011646030809525462b9c1498667154629ac53f8aad11721a6c1f381570b212d868ed8a850ece2b12064c43301912bf604a8afd0eea22ac3698c312a052bf604a92a3219a2a945548095115610cc8a4936493bb3bfc51748d1af16289a319ca5f14b6175e52892af0d823272288ca6914a62a547d08a24812b02542eb806115ce199c2888aa7151e2a8c5548aab2ba629ac3aa8b2f19be3b940e986332b0e308c46c88d111020d441c4888b99ae27ba440ca7f154e1d543738a3f25f636640e288050f0a1764249952308e21c4c7508043232918ce772859b25061d5c2678632900b16fc7828f7f13422014b6184d2900b166c94195e11245144604a806115ce199c5748aa7151e2a8c5548aab2ba629ac552945d250e3b9466f92391e621efc24e859310da134c16693f6812b215c455809515561db43b08a7f03f707ec552409595522aac2eb809510ae22ac0308ae70d0e1a14333880b154629545358ee5100a1b4c0fd8510900b0c245528f4d28ba1efc64f8c77093a201451f81ff086e4f94a7792791416410c0219158900b0d9c17e83f52216228419a90fb22b2486484446339d761a7a0fdc6d325e607eca8145d795560184333863309ce175c4028ae711022a3c5538aa3155229545138a6b0d8e0dcc1e7925f18ae17042df8aad1dca134434c87850b323e745054881944e2aa42198a6b280e0324556480d8f863af2405c061151d20165738ae91556289c5548a8f154a31d43a38c77093a2a9c55195d314d6337c91c8ee50b2659e22ebc09510ae22ac31980610bae4bcc0e981ff1a922bb451f833526fa29522ebcaab10ae22ac5478a27155220143bf81f50e821af452a8a6b05ee3a6c1b983cf28ba175c18d4805a1c22a923d5caab0e031d84552409588660254bcf92e28d472af455c8a290eca283a319c66729d11446731950287372a2462a8ac8868b57bc54d41cd9e4603fe542876d15a103265b08b38812b18cc5b18b3a80ff5c1454940618c7603fc064883b012a144432393311bb20184479850a80c34cc407f80c91076191c6ec8f4b2c3207341a286430b9201fc1cd86a3001e55e40428061029223a445192110f690e6e06481cd0f5501fe99880ff019220ec3238dd91e9658640e68345012a14443218c3b176a1a8c0079579100a0e6c47483f3027e10e4956912d0c1a01fc380439b914622b43da820922ea0a14405839b04723f8a405c0a124f9201641d88ab2aae1b6c78b813f08724ab460487b5040245d414288930a0a09041cd807f057d1a8e064809501fe14440e6883b2662191c6ec80410b5214eca07426b91561b6c60541cd868a025407f85110192190c41d8c3b0b9200ec5ad85452b5e171c32393311bb205e4135961910fa095416e924f0d7a228c36a8631001e23a41f981cd010a01840568afd248e124ca3c934729a61bdc0ce8cd8839b0a440e686a30c1a01fc93e8df9012e0d646a483371496287462b8a368d4702b403080631101171e01d803f1156555c36d974c8a170ba444843458d0e1a140209467019109ae6ec95da84a3221415587b4844f1d3c630823a837b11a40698464819303fc61d80950b92144406482270a8a23cc0de84bd095e12e413583450c724cc41748c131016171caa18468837b032407f822711e630442a281bd012a144499882e9182627740208811108210ac472846511460e44b91934725f5089e0de9331012a094425785ef1a56089a128d3310c8e06f404a80ff0a22094440390b68a0355b400e425181fe30ec3518095037a2bf499880ff0a2230ec571897f0082211c4bf80410b520944194932b0516224a128c5eb0a3e0074173953b112506f6064809501fe144461d85c9037a12f425c82510a8a23cc1a2863926620ba460980410b8e38b4234434591e63bac6a285a91826223c174880c84d703fc47985450b92108447394af04d50afe00d917a84a3094404a81bd044f12f41134251837a)) (q (ReplayFast.packedGroup 6 0x10414193e506a602944f042839d061ad44f1420d952a28945048c9f033a4eb2064c06100fe18dc04a8cf71156016c30c8283008210e4474881114aa2a3c064820d157a2b1c3838a2f27ca285476089f7106702949af420d824a2a8c106876118ea48e47698b710b2642e41238f8a841b10e44198a2b27ca0832419c2f7079e3b1c80886b51421032621c812501922aa2383cbd72a1228544fb86b583ee500a064c8ab11d2204455180c927ca2c445528a0b0f7e32a2064caa5144e1d8417b8f4501910a0e030807f0c6e025467b88ab10aa23a41f98a55151e1ad46498aa9041b2c445528f4d28ba282c64f8c77093a0b3c14181a104191ad65548aa518b2234453f863383ee502a106d0ad23b901fe04a8cf7155601fc1068c0915ed08361068a6a8a131f14165886c841b202c0308ae70c6e22ac03f86d3041a227c6a488a9167606fc13bcb550651083651f863700fe025402d88ab28fa01042848da9024a35640e9827710223024551820d141514a635a8a268a1318dc52a4277915607ec2e78276841b0b3c76b81d920c242b410642779156016c04a88e91d5a432a03fc09519ee2aac0308637012a33dc5478aa900fe29aa078c2fd1d6101fe02d8095115651f4020812500fe0c2430c80f110222a943b087bf193e31d491c8aa310da35ec2c98277058e24cc48c895f135e06bc85c81810f4503c602d8095115651f402088e9154a016c04a86c118b2295451f8a7f05fa03c445085bb219501fe0308095115651f402d8a8f00fe20440208125144e29ac5768d491e8a142487e8aa915461c0455287bf247244d4436450998260e643b080c90813297c1fa8a4687332d1452140c98f7e48e43a3886d053239d203fc061151e22ac02d80950c3223a41f9843b024a01fc07890cb114e5e3c513839916222bb46a480c903a61d043a48e130a12494455296cd21c2297a078c8ab0efe38cc4538d17167501fe547870700fe102429480f104163b1c31945299446513c2518a2a881314a453a40f195522bb46a48f4521fa10244408595079e317c16383b9063639d4124806b1eca03c440b894f2472439a31bc09500b65e6404a8cf71156016c030883307e610d431b8c230da6235c02093750ac630246fb8c2d155537de03088a90b9e2cec0df8b7706520c8c049839f29461c52616cdcb0c220e645358c2d1551372e3b6876f140d30b65138aed004230b440c82c710e2114c0a891d11546166c0af89ea985b2bb40108aa314160b3c7608ed708a642b41f0815102ae474458489eb16661f0c75f4c098ef25bfa31bc833086a016c973809519ee18dc5554b138f9643ec37a4637954a18dc04a8cf7106610d46048c2d00c22a3ca628aa900c22b9c64f8c75033a124c194832300c60e7c03e8b132ad616ec2ed4637812a33dc4198435181230b402d8aa516220fcca618aa915da1efc63a84930c6e1b042e881030c720f2c29082430f4918de26d88ab16261b7c3a481d3032a55ac31b858d1b9628e4a2a8a208c6f18dc1e54dcb8b1e34fc5054b13a7b22c4a616c8ab00b60254030877f0082302cbb184db185a229c630834a9aa7067465fc063065130b636f81f12e793026030809519ee2a3ca2e8bb5aeae2a925a3c49f16692c565888c2d15912c463b7902495d7128ca2e483391560254474885500b65e5a384c70715921d9c544427195262c5455c422794a617dc52c405b84e22c4402d8095044d09c604a827110a656bc02d8b11007600fcb758b47020a228c4528aad14aa2aac62b8ba9144e33845358aa5116a378c3de8cbf2b421c3c4198f53259600c438480ad2a3109c6588805b012a09c22e3c6d325e909c6a3882278a8a433202dc09516222ed402d885300c2171c0828c0915d22b9c5478aa315562954a4e8a6b2b5e28fc5528aa706ce0fd417e833504e2074caa08a0b0d7e354c1578aeb1146238445f931118c229fc2cd8763094613e464e8721002206741134c61987e4a7c63092db0a292bae15a885315d5354e4299777167120ce01d976d001d09c601d803f04e213922e3c095176a016c42995af293a2c444558f250db6171c15c82b529fa1d2498e87b502161ef43a58293007e2a8c5558a5514d628fc26f83670efe282c4ef82cf106634fa5daccf7176909c600582709827296452083f514dd1c1e3b08706910310242948cb914463164515452994ce3164538440994a2316452d405b962200ec01f809500c22b9c5478aa315522aac52a8409020a2a9cae98755165e074c29488ad086e2df4535880500b6289a402c75519be1b1c26882f706e63d247a284cf183914a65538aa915561d540308a8f165e074c66f86c72ba6186451f92fb05fa366488588a11efe16fc4d08911135614a4a6e8a6b07ea0d9c6098a27038a05641608757215a11ec44041599efe268411c823b072a004400f89ef09ce056423d880498270bf445085bf09a2133c876452995562a9c3aa95d3154a3e3491c85650a51102652a8aa900c22a3c01d803f11563c9442b919707e610dc15c8a6b147e10241b382fd03f63d3455287610f7e327c63a88a121f6129424e85bb177a4a3c90c80e718fe0eec1e98922962300ec01f809516b65d942198c131aa621241db854511d229ac4518aa9155a31246288a27116a2a94b7a87bd0e1e2c442ae96f29aa7304c5ad94709a57) (ReplayFast.packedGroup 6 0x1fb47024175812a016c03f80930206097c428949d0a76328ca8283f3262601845738511020a2ba40ba8aa314aa2aac5358aa5144e2a9c35f83731e8e13442ca8f4918aa21a414b4511812a01fc049810310a2527429d8ca32a0a22b447088bf1c01097e428949d0a76328ca8288ad11c200f412f88a7117e18e43db94ab1fa1097e4289571167105d65348a5307e6289428885b902ea0dcc17b83cf0b2a06741c7831b08a20b0411c824100c605441a4801b0c224fe20baca9314d228947bc89ec820701fc04a809300b629540818b7d069a29ac082825f0daa05d47be8ee3144d097e0308a8f00fe02549898aab00b6040c1a68aa70eaa2df40208439115a23a44088093020a29ac5518aa50d7e489c39181d3099650142e7800f06ae0d4404b80a504be184c4f7929f187e407c28a8a27282e0e1c50545cf8b9e1b8493c41038126295403f8095147e0bf408194dd0daa29ac1b38d5903a6174408281751efa289c31bc19d2d7117464559557109653f40fd41038126295451f82fd00b601040928061151e01fc04a931315562a8c5738aa50e0e041455385d107e610ac83d94fd2afa29ac27283671ab21d8c53f8c610206235c78e45d1954a025403f80931546016c0208a3f00c22b9c9898aab0e0e2a9c0828a5505fa0494547949d14d60d9c1fa8d5923061cc4272876314fe31846518f1d119e174445388bf0c6d174645485d112dd1d8e3b184a3099e4cfc2ec47318b9e14f459c86390fea53dc9a647079156212c36d91c7115116e65298a6918be289212fc25f0b7118de9c68b38869b5034aab4103a38e18e2049c07f012a018404996e110a214ec5b98b3b0c721cc407d81030062003c3708b4a82b322b421891232e420102049c07f00b602540498041086a0d32049c15910a2024c470434d82b2448c4748041069a0404b21968d001e1eb45f041599e3a2ce44698dd4812714ec59c88bf04b61eda03fc09300fe02540ac8c1111e651c20acc159012601fc02d80950c6e04145568a3f15522a9c52a947105fa315c4798a27234e1c1c505875d2a820fccab7472da512063c104470785d60e44372cb970cf349c41044637812601fc02d8095084251c4479872c875728fc1b08a2682b305640498095019e515a0acc07f1559033e455884111e62382049c07f219a024c456807f00b6025488f843111ca1b94483409380fe024c86640cd838a1c5a049c09300c22b9c03f80cd15560edc02d88c30c322a3c5518aad147e29ac5548aa706ce1b1c88588b9228a22d41f387bd0f9a249c0148923128e270457180410ac6211c067892f0cf20ff40f28cd7013a0cea067c15718d244f4350409380fe4334455807f00b60254049884111d210d45568a6b155201046248a2718a22a943ba93752ec61b4c455806111523f4c5bb40cd80fe5652049c07f120e02544558bcb00b64f2203fc09300fe3864555407f80fe018404a8093019a5374a398b7d11de016c4328d770082158c5478a3f15522a9c552945d14aa18dc64f83611e8e442c59240cd91de108446094f31671024e0ac88ad00b602540498aab22562d74a06409382b222b4196807f00c22b9c02d80950c3221940498105151e2a8c5358aa92ba62a9c52a88050eaa289c1418b2f0756158c06680cf11d20fcc1d28a0b059e4184a1d837d0d6b42b495d40cd8eaa2aa414186c710ca2a94a2e87bf193e1274b9a9219211203321d5c8ad10ba460402040cd91420c141818fe9060a0c0c486800712c626bc637824707560332067c0611672192c32481c7297e0ca402b95a2819b3b5c0f3409390ca0564456807f00b60254030911f08622044a90885d0b1215fc35a8a27151e2a8c5358aa9154e1d545d681d324ca0d5c04b901f13de0e3c06680cf2c1a282ca0b851d0126145a35ac3c5078e03ec0818cd9297e0654319c28704cd05660ac92a315550566554886500fe018457380950c6604145478aa314aa28fc53595d3154e201417e83f506ce1d543638a272a824bec5c685bf1b32337c59797031efe074c55289a1038a0564160875710e2164c269463390ca01fc0308ae700b62a3c5518a3f14d6574c55383670eaa1b1c9428a0b165e0794bce85630c66289c31b81c506520c8c031839513de057c05b809b267e176a31bc75519be2194552945d0f7e327c62c849d25d6405a319ca6b10ca574c55387551546018454782831b320d9c17a8f451eca055c1ff8d2f026e1a6a141c2cd0f8a21b2134c1e5244d01fe02d8095115601fc47780c991ca2f2cac0407f812a33dc5558a6b00fe0324134828306fe0dcc741852913c509a603f86d31f7618dc02d8e150b9e003c369806103fa06fc0cd960f04d10a0e1418aa88a5322ac58081f7041a500c5ba428380c22b9c064807f0c6e025467b88ab00b614a40928439181223a440882830c66289c8c28a03079e32e4b18845101ce02940a8814e8c67289c505876f059e418465485090a96295417b83cf1e8e0fdc858891708aa39d49b042839526294c5128a0905060f3c1678f1120c20fdc22a8e750d2e3b92294c8ab0082215447483f3041a14a2141ca53144a3b1c504420d83ee3ab2064c07f00b60254064837f06e60df41418439041a28bc6498a14841b0d64030820d0c66324c5089223193d18ce7418041145618cc62c8a2285070d6445588e910aa))) (q (q (ReplayFast.packedGroup 6 0x5a426b8041213e0b7c245848909b206f4477946496b7006c1cb80a101c201f404581a90afe003c5ad8031038241125adc4ad0ab2145a242c5610cb906a61cb8087018b05bc6fc40bf835200c2050c01b072e031424280a101462d6c5b98087017e15fca5f8fd9038208ac0188463095a4fcc26b8e0896ef135c28b4b73a37a02860508b5b811656da050c0c5072e006c05091d1017e0c925a5c05b0169028624280c5072e02840b48df9010e0524231822b28c5295e547880ba85e176a2bfc1b728c5121624280c5072e006c2bf803d014a05a4b53924710160034948480b818a0e5c2bf81691bf2021c24280a5003600f48e496db03821564018457f872e0c9424280c5072e006c03e8087017e202c7ec857f0a36135c02080af13830b7cb8b457f9fb212b401882e514ad1216062839700361dfca168b451696010426d89c10a3a146c045807d1fb215fc2588485179e02ba5a5c77f072e006ca1680c5014205240b4800f1bf21364043851d0a36155c62e8030968b07d416f823e962f136c588c5a30a312b8e59f87852d4d0316062879094af276c11f8463069208224edc03f00760b7c11f8bc708c527061cb801b1bf2147428d816f0aae2356a138030820b34940824881a9c22aba405c0af100b06dc0f7823c8f230e5c1924763814205a46d2406586f20bec03246af8da61ddc38746878afe162c35d467d8b961734007467985da0aac15783c48c6b0c94191808d2611165646a88d7029d1596322864f14ae19ac52c450180e6045418d4129825604a419b43b78aca1e7a0acc05b155d04167278ada80c32a7c96b8acc80b70edc02d867d02b2018401f88510cf216544704061876e0564030805b0cfa10ecb708105155620ec47088a324d60a563f58e23112101861db81590ec6016c33e843b0a025b8408286190f220a5434388a3114a37ac357880511b6202c020926b04da018431a87551a92049440887930c3228fc1d58a27200e36641ed831b1b86252c4b48f97077d18d64328a45145a0d8431a406180b619f4935816d1bd610ec030846908ce0b941458285051a0ca41c994a516563f64048814e8c6b18d45168b871c3521260e38710900b016c33e86192dc21d8c28082951bd6580402046afadc22952343c61900b65b843b186870a020a5494a89da8d0f1d8cb7084470c320a54280cbb10d0d10ee4558d3a82b30edc02d88f111ea23b40ac867908762984adc8adc8877016c47a8a6b10922ea44e08755076e056433c805b0cfa23c44248881020a10ec50f8b170f7a4a9c36a8e048877018433c8a5300b623d401f803d0cfa21442ca9123087618f429d88ed11e220149538d7314b62e044538d21033a18e452894ab0d5e4fc428049c1876e0564553888180b6214436d949a900b016c42886d5293519e629d885100b619f45b98b3b24d618e4b0c94e282b3016c47a8a6b076e19e40ac8a55175221223d6c8532b5d0d36aab84370699056602d867d16b6056233cc05b11e20edc555805b11ea23b4b708619052b1e4c5568a3f14d619e41b38a5507aa0fd47ff8d5918f245141dc83bb030e013414a47318ef2418a33cc2fd14a90ede554888100b619f439889c12ee204141db8ae300b619f41db93e7147e1cc44e09771154e1b1c44081050f221eb455595d3100a4a1450583910cf10ede39889c12ee2220452a879114d60f541db8ce295c7211cb994679916649acaa482e50cf24a4a4e0caa90e621eb44e0868715c601045538a3f14d61b1c6bb960110222c449428a0a9623010402d816d08560bac2344ae38f5a270402d88ab13b701048cc8a6a93831e4444093888d0f1a1c020488195521eb43c88731188a2204571804115560ede02d83b70b56211c4478897051a49aa4b7c8ad08622392440cae311012346502838113d12206bb880409093016c4768aac8f5b016c33e87910f5a21249ac8545155521265548c450f212016aee8db88f5b1cc402d867d0866239c15b83c48f232ab43b1c63f00b51cc602d88ed11e251c2343c8ad0d0e352a383c8490b211b963c085b48ba33b1403a45cf8ff6224a2dcca9d0a232a6c268cce115290a5e39f81f10f21040e36987750e7d0256b588a3c81275c5455d407f94c2296c6708a6280b7024c03f805b012a040c14b88510b2a448c26884272199134614b807f012a016c04988510b2a448c1f988e102061344288810508b6117c4798aad14aa2a9c51f8aab05fa550462b8ce11416289c3728aa48b2b14ec45188a52ae21eec4ed800904c9144604a807f0126040c14b84d10a76214401e806115ce22acaab86db1c025dc406795710f76158422d84611ece4c3c6b987410e924bcc75680090e96132c3088021015e5734071955b1c81134642895052246239c45188a52566241a14bc103012601fc02d82970a2222b42688427155a0104aad8bef070a20cc8c344d1812a016c03f84d10a2301fc14b86d500c2040c0498ae700b602542888595020a2a3c5568a5500822a9c51f842b05fa315c0ca8a27155622e445a90070f7a1c3c83187110926282cabe819d0bb207741d3889b031a3c122cad5812aad14460818093219913464568103281a23a487988e4852f040c049805b219a560403f80930206433404a819504d344a4556425f903e09a20cac8f32bad05d60ca8200820701fc08181750daa) (ReplayFast.packedGroup 6 0x17ec53f40d181a2203c83b9257051e4e1a79dc3450d313c4620f83c4901f00b40158087287a203a068cf111e7603443f987f525953cee47c95a50ff9034645f80d09e4b0b94b4c40d181a21de41c893a106453c8e36e86df10134a7419240d19e22034414781c5101103461c8832b010e158401882e5048203442364f1187223c44791485f8e825cf442f4f2387220c9476e93dc9e230c94191808126153bfe4fe836d14993bae465961f14a93b8e524836d13f13b762b08ec69daf1df417582389d8f0e44739857e9d8b2ab45578a55272a2aaa75ec8b515c13aae41c86db0fd2224c2a7c54f0f653a0e20f84689cf722bc0fb877d1cd92db636d884311e622ac21d92430b06531c9d88b6c9cf3136c72d4e6d8db640a2733c05b15410dd64f78a0b14fe2a3c1ba8aa49cc723d48ce4e47952a1d8454d4e41850a0bba719ce3f14a938b6539875d140932e6307801b1971386e0c782009c27069400091530632045c755450d886e10e428680408f3322d43cc861c9c23231c15388ca97670e5c5d94e098f0a2f6a703c0410d024a5a702c8c10caa2e9a700d6d1153537dea8288e30b1623922f2cd690bca4e0a6f5c03f088536e68f9870e9b574de41e24da99cf25c226d3c8c117222e9c401811d25ba06fc6684d7b977e12243a24d7782be180c3504d7395061efc5434d5d9b562a526acc7cd1169352e8018b329a770c7418c8117050242ea693d5230bb113d600984f49a4b0774690cbdd105e15cc3944d1f91da230268bcf011141343e31185471169338e863849899b3249446488c7082219bc4974cb98b661e1c28e4cb385d61e1c6c24ca98efa457a651c427069d324e3bb8742990700ac12d931c98f323e470349959b4e265411b4ab794ae3f8455b4c698f225d744228d5c98c301bc2ed4c3f8fee30b647c88c09847157419492dd0bde1972607c0630116176c54f421d8a4a209c3cf42098b7a22e445a85d90502045c2a68923122e00a44a0899d13a2303c6118075061e082410e88a09847000c024920a981f16f42ec854d094612543ef820900ea012402388a10f3245f2104c5d90a9a2cf410489089813000c023917d180230162b7852a97c329146878a4c8cc300ac330468587a61a1202ac32500aa4f5a5efc58303792e5eb4b8a7a970f2abc5bfc05b16212dce51c91bb14952da61e583c5028a43725adc3f3078a1312588d42f151d13167bb862709892b8e5de8a5494af2a2c2518aca91ab27bc5518cb114d51e46bae8c248ec700fc176472d8aea5782347c1f3246d1a2e45a88b90a8e04449a1457faa6e00c22abc7d32441141e0e38030899b063c5df4461899a133c58642df85ea2dfa10ed0850d9a1f7a104d04b05f233e43ef41bd829604120d4c6d3179e2c042128b6881ab13642588518816b00c45d38bde8143006c1cb8b4500fa0baca1a928903e201040b480a1016a00ac1478287043a11b492888f911fa183433240b5803601f41758397286a4a240f880a102d200c40e780b51f621364258851908da220c35740b5872e01ec3b140a1805a00bc2d781cf0976201cba8851880fb2e1c05a803101420e5c00d877f285a15643c8807d001e13642568518816b02843bf868e814302d430680a1072e0c945a585f300c6295a050c1a9170e02d430680a1072e006c10482e505be00c43c8807d01aa15fc0078559095a32cc0de8519091258fc10d846128ca13f6212834e88c323bc215846684130e5c1928b872512070401881b7072e006c11f80b500fa03547d889db041206f6256804109ae2c420d4c1a900c61e420d4c0b50c1a17cc1cb801b0352132c0de8ae308c20bac8e081d3154e358c55241bd816a06a428184fd0a0e18342f98397003601f406a8557037a1a2c0db800f09ae0104104872d047d082610d88d504111a2e30685f30e5a4a220dec1c524e21c4c659800e8353348c05a879101aa01f45c38b73037a00fc306860f0be602841cb801b16b61cb411f868b2512063c5ec81a911fe320a5c3c0a1072e021c0b78da496e70e5c6c7803b016a18342f98b5b0e5a1a2c46ac4251a3d1cb617584608d170e5c00d872d047d06f605a860d0be60e5c00d81bd00fa010457188d505be1a2c5adcb4b14ad1a2e11f91b708c216bc449855f0a31118652b805b110106f60de8461169601042abc01b072e276a230c0b50c1a17cc52b41a9872e006c9cd81a9006106f600d8397037a02d430685f301aa235452b801b1696003c25685590a3106a600d85af0a3212b400740b581420e5c00d8c0f035202d43458b5b08c21a2c0508e0f02d2006c1cb877f168a0102230c4612392146cb848557273600c25adc0b508c20284707801b072e038403e81a9016a1a2c0b481bd001e1364020909f23925b6cb5381c1006216bc134468f83820b94944468b816a028400d839701c201f4230868b1a4609a2345c39700360bac2d4823f251214740c784d7001d11863c2878704d106f60db940900810416345805b0d1d02d600d83970142038403e808b035215fc0078e0f02d22d6c26c84d700820b7c84f80b5020a470415c8c04816b016c59c80b503825b6a082c0a100360e5c070807d011606a42bf800f1c1e05a426b8041213e0b7c60781bd08522f1c230841d1cfa349c11b8ea7033a04120dec0a11c1e006c1cb80e100fa022c0d4857f001e)) (q (ReplayFast.packedGroup 6 0x5c49cfc2e900614e5684f88e6a71b1dec2d4888e926323cc420842112614e1e45588410eea3cdc479915f8b8e457c70d53838cd633c29bed37d028600229bed6050286041a625c8f5189543960b691889fcf1a6434d854b18e53cb640e88671e5a361a5eec9230aae06b437d404b80963f9a417cbdd105e4392703ce0711c54dee9458350a6f31dfc5a5537189461d9c2fd889b0dee31540d581ad034a3c1448d89230a96178427c8071002905960968164a6cb0d8417a90c6a6c720bc5c9522d8efa0bac8dc889311fa37b28ccc67524592ece0b988fd1765398e47a8e63233146568a5842723294d862e6930ca6bf47cc1955353829202a2346c68d2b2d4d360c781c88eb31d6499acb4d113a330a990c19d06bd4c4636b95968e3f227438f8338a6170694352904aa333427c4558bcb23320102956c8ad25594c260fb88af06ad00d62de861f0c3a302407780350a554c0e17592f591e64bb6213838b08c94bae0e18652a2d745ac0df867ca5d31b0459152e7a28a3564491830725c7432446452e1a18a20fc59a505b8faa0f840d6905b16454b6e41192d98806232296bc67126a547b633891eca5931de40d49202a57742d4959c1170bc108261048c96a5630bec035831c8d4b226c44f86a4a55b23b47038bb1213e2392955c6dd0dbe3f62951d07717553f7e40997368f471e8c3d28819102e3f7a94bc1c709764b2a94ac72f03fa19f445452919582166c56e52399aee283a5a3c5fd168d1d363a696c4a0c71afc8315041828e41028d5c7612471406e2fd901aa06700348d54be78eba34ca10ec6c704390ac63008be684d7212c1354251856209422fcc5f92dcd3a963a6962484bf3a9481941098e9a097a03dc84b1975003e03d800e80bf017c007405980b2003a02bc057001d017602e800e8087010c007400b80160422083c00b020d02ae00580aa8013002408340a9801202a2057c009015d2fde56e8bf714314a3e50c8d1515152fde5fb8a8aa01b17fc806501b8b7a406a943c5bd0a921762941c03f007604143d650fd91ea2ec487e4b0380362c0a93ec91107fa24ca93dd76115c145b68b68a1ca4bf2a9c3ac8a0aa3af475c0554e07976210e4703524f947e2a9c52a8a0b138e29aa923c1bf0335389671294faa3e711b48f98466a47f429478d8dc5200936ae57093c11191213e4278daaa46f33243378f1b1fc540f6463903d1191489e93880810649488e25897889b5701044268c0a810b048c6b48645010a0a1c6d55221913e45c2156c8ad06a20ab487e52118ac22302466c4111b922332905c8a306aa065c8d851f3855e4f4a8eec08b072623049908d68a3b73b7439850338b96195c6b487f52b3a0964819853e9de7022c9f8435d85ea1afc1ae87531de52ad6210846690172a6c55a8add0412202a4b4c14d2e9909be4cb899d12d224bc484802904de19b42e28f6aa087022c8404f8595763e145614d319a62410a8e8cb6f0e8545b6510840114693ce62368465027e45b2751ca7f154a2a8c554967d155521767518d68857310c44b788e30b16217415b9056840f0ae41034b47858a2d1c79c51c990a2571a8e3cab9157a1efc55f49a9946226a451551bb8b061eca8d5c6d92851469e2929370a33b1b6c15a8e8724765da28cac6db2296212c21d814d020a37dc72e8587193538e61a983511c7200241014d619ac201027a1cf43153d464e1ba8a26a30f3c1c4f75185807a00ec431518191c60534470517b94ca0bdc51a40a7814e003a8afc2bb055a224208dc3290796015c08d8daa9353288c62c8a248adf15bc1258971135200e433a83b0a2b305cc47e846ca2931e04b7b513d8e0e43f289ac2e3085211aa7f4c5611fd144b683d88e2a247118cb9782ef05560f12883c2e3286d43f64568c1123324d8a879c6cb1142062439343f987ee0fe41e893dea1db1b6c8e64bff8daa3dcc5ff8c22a1d71c4438b86d71851055634d81550d31439e6668c830b0a45e2242c48511813ebe0438fae9b73003436c969a8147028c8ca8db9001d43860a6810499f71b4c67d50dd85da224a702c8ed1c09432e0438389064942ee02d88ed0cb90206040800ea16f200c4244c3398665c4a859c4fb2899427e34090b2a11302441925083aa4241ee2c581049617141c191450588ce11b415782ee839f07dc3be8d7d276a05249458b6f20861b7c3a180a30a0a4f4400f8b0b039e08f2282c1f70efa1d0c99b804105c25c6495885052e5a224a83cc38f280141a600686df177d01e605d80bd008a01e276dd73d0e8a2efca7a8edaa0c71d3440e96a310d5411e97091451a9537ae01e8dea8937243424d8b32a067229c814c7b50b0a1ee22aac7b50f76155429f502587162f4280fc42d21d5405e01e803f08813cee79d8a92828b0f2c1e281450885404621f88c09aef166c6bb4fe9878e53cc08e803086bf0bd41af4fe38ce240127e9d44b02ed3f462de85fd192e176480d806f00ce441a7e4c26307953eee418840d11913ec65208cf114b13bb63648eec9f4323c445292d88b9b17342e5800f114e3e7625e90469f2f13642578514984330843bb902a9843577c2f98c21283640aa5d5c7110e1e071c5d54c218b9a172c007902b037e30827c6c9fd102a27da7bcc9f90bfe2a6a7bbc0410402531a7a9d3ef0f66453429780409e970a3c0e5480f951e) (ReplayFast.packedGroup 6 0x5cc30786bb0ac21934017815900fa119c20f80410b164e3444788b10f020e4c82281cb0ba638c2149c8fb22e1037e307948b02b205cc03e8393052616cc34886632202021c06f42938726440413441598d2628fc955829329aa05641a5ce33218d0a4e33d8293255628fc349863d0c7e2d3c1c9910106962ab206fc32b01be5974a2383ca869749ac02088b50f7a599429d8e0b2b2653341a54b4f824a2d3ca6aca550c320bf4557909b08164352149ca3f255605cc3498aaf07265354149861914aa0bf4ae7c40b2b87431c86a43b987720f040888faa8cf70e4c33d867f008205cc3338a3f155e33c452a94d5883a0f141558462a2e301f41c9817329a944d62de9170921f23d40b99135121d535647b9508a5575354955550991825116236828d0a091a46307817311fa5114aa18467213e55140a68690a55701f4505527d9e1e1aea644c76d191148364578e1716de4f52804c8f52011467638987170db21b5cae78806984b3e7c0e18d68976b1b6436b94aa95db0bfcb7d499988e626644be84a90f8e14aa1d4c6730cea22d445c82810b7a24cc584899b12fa2bb401283e91b86045c08883a90bbe188c2fd84730a5631442544aed929a16f4a8443a9850216f42ec85db0a9a045c59990b5075219d43398b088753187c1d488ca92431dec61282af1749110680b8441057a4672116c1f727ca0e1c9f1928b25560c920a1c435078a096c1e380f30062150c6ca80fd0dc211bcae481431bc2555c02d8125163a1ecc4608811107623b447788cf1ad215642ae8aa7151e57346ca88a915ce16ec1e2825b0bb2176c0318aed06520c94490822d06ae0e1c871422d8c260e7c0e2822d17692486031832506b20674ae680b12b8653ac0e586e7241a139c254899d1242005c505821503ba28fa576cae72bae570c5518aed154229ac5138a3f15562cf417a8d9929ca2c3c93e8334abaf289c65e89eeab9b1d2c3878ae8ab93098c12d80fd01e614cc01855c7807600f4a338144ab870d5c1a9838f21c556f60b492c51c1d56e633383f32aad56de0178f66ab6b1f4455c4feb9fd60062a02c8ab1aa92d5e3aa8b56a7af1b7ca554d7b914e35ea6a8c7870b66354465982eb108e43940204d5591e24f5c6aa8847280947061758397238134be04b8d2eab4f3fa446054b981ee00c2818c397206152860b9838b0c1e1e1400d8df92d925284091803097831e0c5e0525ba4b60704811549385ca07bcae45275915a49d260dc66b28dd17f603885fd183550b636d87e5285942de7be94b9216e1fb43878e29292635a42a855a58aa61ee2ad1cefb05a1212636a8848a213442434d55a187264562acecac30bee2a7aacdca6518ae28d2ac9c6e10a7a33349354b4b8daa4db45a58bdaab1b22e445a83e90fb624aaac3c0a7008156061b98a6aaaf323d4455884b1d1144d689a909eaae3011c48851e5a3ca2a9a89ec8f1227955be47888e7259e3474ab4c2e920453a264718e8911c116464568590988f1b546235563970e2282ab0c783237109063c182eb07160902aafc59b0955553625f96b292d35d7c4b4554b8db650b2aa4c77d23713db623a8f6caa8f23ec754554385c64562a8cc02f0056198aa84cb330a8e1534a81d0c30bbd53f62fb8b3d0bb242a483e54fb8eba286aa7cc2872b1d53de526836b143553ce9378328a9d30c3c9104b4f82022d3aa72c5930cd21a62a6fc99b09512d2e3bb8b4aa9bb0c0c07454d98cda5b022b6c4d30ada15cc30e54c38d8a468aa5fcb871d6152de2c9881723550aa6163910f07ee206412382a881eb03d46dd54b58d8224ac4938971122211cc76987a51032092aa57c917124e25444888473218526360d5876f06ee049ca038279210a5bb2093c92b124e263448f812707e15066457941d28320d4aa55c44b0be1529600686e328ed4f663e693d8a947404424254a18b5a527625d851e9a6f34dc505549ba2ea00fc8bc54938daa3df43f68e290e1e45e425d84b1007e45d4a3b548789263dca1bdc15f06f602ea741c16d1d0551f637195f4a8f33f2471254778f6a1ee42c2853ea8cf422c1e25465a4be4beaa31c03f29e9515601f803b020a5d92a29c50d27c9513e36e86df2b2d51365e89119135950de6b4828d1e714f069e08ad2a85f29045618f83163550b641c87b4a853127437b54218102557261ac77f1869402621390089e33100c78c5417a3322e6649790c91731503e3bf8bcea81b5d649608892a6231b6498854099ad2071ca048328a81712dc38a54099ad2071c32c8ba70bde5022611c85d1ad2191445f81c718460ca4a04c71505e64c42a03c7d51645501684f96e90081500e38987170db21b5c40387fb01ee3342a00c1c304754ff640f96bc991f017c64753fb857a552a219c8e311c210cc84f459191c2164484f4edba15646042c880409d973b2c76d4c4385fa310a821c395208537fe00d88050b66183c6ff851f08fe4fe694e952d01c116262c48862a7ef1c9c1528722a7bf1014b9253dd8896038296ac8fd05d64b529ecc7cf19e62e2c8268c8ca5ab16cc96a4d1d8b5634729ebc8f11aaa427c4704f8b9f1614aa9e4c77d03ee1d0a9dacb6f178e1d0a68ec8f31a394ec64488e0310c544de47e8b6f226e2dbc02082e3112133e617f8cf89daf06dc76b53adacca2ab26c6cd8d15494e8647e846708ca)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x37546b4412786fa38840588af109ce2b9c031808b144e2c640d58bd720b60c7418f889d07c6049c3e9908c81872bc42738e2115ce17cc1c7801b0a361e1c3bf878515562a9c55280c3024a4944052907901c2074c0f7844b08de510c6b1881d103e2e3a061c9c115ce05f42f985f113822bc428d8785154a1e1c555877f154e1d2c2d182d915ce05f47108ae50be6022c51380c3036a338455641b580360e3c32b8d69036a524ca5541b595562a84273846f020e145c4d689cd036a2aa45c68d3d170239342e281a509aa4152061c08b00c62a945518aab1542006c2738a6b02f20dcc581937d1d4a33848a98aad0cae35a4061952d08de145c69e8ee720c609bc55481b58fea06d2137c8131c9a5cdc798886d04de415228bcaab0f7a1efc55481b58dc2580c28b84d7260e55fa061ca6b071e07bc0da8237132a0a340cd88a32b82030c52a83f31be12706578851b0f0e2aac3c28aa50b460b64710801b071e2b9c2f98493097212bc01889c1089607bc0da8237050a0a34a52945a93830e3c0709081292654b228dc5a315ce388457885f30a3607ca2d1ce2115e22b9c2f98089024258aa0f9c01b071e168c02081f3265e00c425c85590a3d146e7108af100360e3c57385f324a20294984907901c22a9c4e781d303de2a9422584af2272146a16cce2115e2006c1c78ae70be6191c9bc82d90b46270402093dd814a2c0a2d1c01b071e168c0189281095e4cbc0f7952d27b94cbe11e828b047d168e25c85a30a3d0b660f9823f05b24cba4e0caf126f22b9c710864700360e3cb188041138205e2b18c5f315e2388400d8ae70c8e05a453590430c8a54c2b15c38f1bf137fe3c38dfe92431dec420892127d958966d69394ac3f4ff483054b3a96616ac7418040ac332084584560f802a247c499560d87d22ccab02d0f71ce9580636c86d32bb157be36b86d91b06201a157c2af2da5579621d89692295577601f803b02094ad65d68aa882d705ac96280dc83f722ac01f885703f5133636984cd0e2141be1b48b4c983b053495a49cf897a146c28f857b23d641bc98648d9a5ca235c46c858c8d6b47a435a47e39256273c3f1415782ba055c60e4c258f0a19645d38c248bcb179433e55db9e960ca2aecc6d72a5a482aaebc03f108e4372330c02f0cc14a8e36a92a2ab4b06dcab65427872a509aac9c4312ef62f32aa1c6db2a85563e0458e1507124f3433e5543909a1eeaa8cc03f00765dbaa80d2c52ab948765528a6b141648745544c9593de29ac64a8a7ea9ab17c46b482f30cf93ce66b482e91e715336457867d03fa35eaa51c08b072a07141954763ae265acc3b185b4a8032294834867ca6a729fc3af8aa6a62b0a34a00506983e241a2955c02b0b9e0a2c5bc526b915e1d02283c507271d3f6e38a8fdb0e2d2bfe4538aff0cf93e7e0e287851f3d495e36a8e290e291b4649786d0a3071e047cf51718dc61ee27adc81b1df621b278ec6d70db24a72778c81107860836457820c97d300fc1c593f317d13b160d383eb22d139c60db92568f931f2469d4e4196be36f2718c81f2dc938be13195009c3306ec1c488089c1723cc21388e69c0f22d48008de98f9e1f344914db3837e41126bcc8ef0842569a607c25900612ce66bb89ee965736cc54b468b8c3e1874678868a956b128c5c186f304fe4faa558c2c108c92a46bc98ef11421064e0c981912b4a52924b8c60f2629213e1aa935306a1202e456883b1c0d1e6eae58ad48d23016c47794a2890b1dfc36d884e82ef00ac0bb43a98eba2b42139c2fd163633c42058ec32136431c2bb8f610072013c0268971114235e41e082730f350a4e0c9929d0dae072a06fc07d0726037c02d948b07520a4c4778a91090a23040b7944487534aac51f80df291601f41c980b109ce0ea4405890f0d220fcc214842b008229545de81d3266e460a0ecc1d903ca284a348c0b100b623cc4328ae708ce11940a8816905c6010442388e70cce2ab434d8690921f23cc02d83931742108455a8de902d2041c004880890172b9c02d880b121e2ac2588c2ab1c812ac6573805b16220c242238aad151e176c45c88b5022e400c9a1490fa6920bf45738b11155a22d47ff83df0fae2a3c014899d15610ea6a45807d072605cc47a890f00b6546428240dfa916037c51f92ab00fa0e4c05884e7155e0ea45738a8f2cb22a8c84d90c71eb224bc4998b09132e251c5058aad116a2ac42e08f7f013a38ba558c5d9212a3db42a684a887534aac51f80df07522abc5588f1d117e2ce45958a8f1c322b9c30c83932cb2431c84d8a5508162c6c76194bb176e204479189290f6a254412183b89657411412d81bb1656563a558caa925560ea470c80df147e2abc55886191136227c5518aab218e426c85288151c1a3c54547891907e629542df89af078a090c6374ab181be0e4c558806306492ac657385db151d2a4647c931f09091a465498209156116b67088d711eb50ea606f8a3f29160e4c5888ae707520c940318c0f1546176c85e8a90875339f4738415987e6119206fc5ad11fa0a4c06f854302b228fc18484470c9a3b141d183a88cf7282c3b78aaa87532abc55688b5151e22e45508aab2686481c08883a9180116b614980df005e05cc03e83930a0a0e4c0ac829301be16b433d8690969f003498b467b8726550c14980df0b5a) (ReplayFast.packedGroup 6 0xd7697f8fd8863f24bc6f4411b9d5219146b4825b1baa046c22d808506490bcea688c3d15562abc55395471546206c16ccd07018b191455040898112031215fc38b03ee4fd211ec6571ad219148a795c0832712f4a2088a71769035e32b8d690c8a0964a5240c5872e0312061d52d06a9030635f8cb6814338845728ae715e217cc0be80c10142289c06f808b0be2124c25e84b9095e030c5568127141641cc06b412780360e547d7904281af2a94535820b0ed21bdc37d8ba90d7a47947a687bd14aa2d0c93683292cba0512061caa502fa022c2f884930c8a35a419494eb265606741438a0b0ed21bdc35e94771e99028651f817d06120bd41b080c3154a02845058769035645a406b8aad0c8a049c6698d690cb21af47a68b1d21ce29547ea83cf29a229aa06bc0b1147e2a8c17a8361018602845058aa50326035c3b481ab22d205f462b8a6d07ca338452a8aa914d62aac36d88391262334cba38aaf2662226c17940d7954a2a9c8f281dd057d02860938a3f05ea0d840618aa5063e0b6455587610926006c05880a101ae2a9c8f293330dee0afc3e8819d03a62ab46b4823d072e45ca18fc06301410b663c38493147e0bd41b080c3154a02c406b8aa723ca1d3c37b819d01420c5c15f81d321b60b9c6b49348857f0d843a782f50e4e510c19a923d1b9215d409a8e951fb9035e25c80d7006235a416c40d78efe006c51f802b01ae4cbc1cb823d94d628fc18f82bf012e511c1ad90ef07e608f218fca6b005605440bc813f0276319411ec3c714a9035e00d84af09260bd41b080c3154a05f40e981f101ae2aac63a83771551035e0fa81f10efe006c2038041258a037409d955c8143006c25784b9092628fc17a836101862a9418f80d7154e0284555876118ea0d7418d8aa900621b6c8e5819d0bde08f40e981f106ef0cd491e83f3012e56c406e95bd028229acaab9097155d08f600d823d21b60e5c1468a6b23aa0f3c5568a551bba439a050c4b9147e0bd41b0835d0062035c5538aa301860c7c25783770ffe377455080a114d632448788aae880f136c2d4851c814302842d4919086ef0b9c1848aad0cc254c445c8a6b07b647049448a5503e253e21aec0890cb20b660908aad1bf222e41f2835c81af0bd41b080c3063e12e406b82d90062022432c8121155a37e48ea835d872e29aa06bc2f506c2030c552874f0d7e1c6418f801b092605f4555906d007a158c18d8cd326724ccc0ce87bd0fa61f4455686590bde35a4ad880d7012e2f745998917066e41744c5943f07e10c7e2498aa506c20bd40be874b0f0e1dfc9bc8aab154e4794550831b19a64ce49998ce122a606743de87d3155a35a406b8d17124d035e1f183d914d6295406b9468824f2a8c51f82f506c2030c552817d09ce17c40318193024e228c18f835d0f0e1dfc9bc8aab154e2a8499c915302120ddc71d86e329550dde5558aa5155251743df8eef20c609ba1aec01b080e4a0424593d723d50c7e0be874b0e9e101c553848b27ad049e51f82f506c2030c552817d0be2018c0c9801b1c4e049c28f92810ab200c42db82d985ce006c1b082f506360c740ce9289047629ac0e983e524a62ab494c8aae83273464505412782fa28fc17a836101862a9409387870ef6282c1ae8aa6824f1d2c0be85f100c62a8c51f82f506c2030c55284e715560c6c8a9831d035a06ac505877f26f22a9c550810919c22ab46b481270f7a1fd469e906315523bbc13741278efe049a06bc24304b6035c5544127954e2aac45488b111822d2446988ef14d60f3c52a8c83078a2aa412180d78f7e3f7a061c17d097a17c47138063176a4c343c08aab0a2e1682060cae702fa38840588af109ce17cc061831f144e049c0c984bd28361e042f89323261a273c36c80d7018246c20c9c86514162a940c98c3d14d62f5c52a8c3b154a06ac3b4837702fa2a8c55782d921da4794669889f0c8a0bce85e8aa085b32abc55281ab0ed20ddc0be8aa91e9a4234669889f0c8a2a8473e879483272a940d5876906ee05f455690d718922aa48768aa723ca3ed47d38cd305f20bec6e1849b2039049e55580c31416146c5358af115ce38840be831f144e0b6433d85f30b4617c47138127154a145c0c986451ad20bcc22581070dae1c540ce89cb18be0f2c52a45a39556030c505851b14d62bc45738e21063e289c33d8493097a12bca2e8aa5163206ac5eb8f27155a1bdc52a87bd1bba35a435e90e68a372b9c710851b2916289a28dc51b154a0b6455580c30cf62b9c2f98a0b06ee1d9455481ab0612111c0be85a309263e9c37b86fb154e22743e987d116863f5469d45a3861205f42f88e2700c60c744e68ce1083626b46ca8aad0c8a041c02b451b9c420e3416c8aab0186282c573817d15e217cc25e941b231e17c47138a2700c60ddc28b81930c8a35a4179844b2bb2041c38a89ad033a273418e4193897a2ab46228aa916961b5433087150326072228bcba720ee565216cc0c30cf6282c5738e210be6029416c838d02d210940718e1f069e004451381d306ee085c160846285b3030c573817d1c422bc42f98a6b05b212f42f88e270116289ca73808b1ad22e9c179844b0dae1c540ce8c5f14aa10bc93342d994d6388455580c314162b9c55282d9144e0c7e82c918e85b32c643b28bd7155a2aa452a842f036b)) (q (ReplayFast.packedGroup 6 0x2a3a99dc8ad04062104081911f0b0e4cea9bec431078e016c08e937cacf31b5c2418714ace70f1c133802b26f908be45695928443088411792649997228c45386e30dc203f46655117902222b488b566d8f6a156c3d9530791c64c1c474566ba2964c1caab5131915a44c24ecc9d9106910b64789624844b09842168224acd317fc2ec85db00de41f2b30d3c519a9594e30689ceab8b57145524fe38cde3f8a6b9cd73151116562ca91c89d77057475d4e91a15a114c5db91991d213cf637093168c670644319424b9e7a092a9a9d353141559266cc821c9997332c45454158ac2154c3db4b8580562e12301ca0b14fe5054555437b8c060dea39bc4890e6e01741ab4dd19ba200c2b1fd02f131549b62938523164d161693687b90f6a05142c29466a13b0dcc84e563390325b92b0fc1ab211a473c18c81170aad418e16787552d7e1154831815d1cea587ab18d65d20ad2d5e2cd8b56ac571f9436a87b528821ecc6f69430a49b1b8c926418783ce061c0028c6ea427484c87ac69b2c360cee91988b4854b0a9449d804500ea045c87a404580920112152c943125e3f74152833aabf317dc2ed92210b823d822bfd0cb0afd2c2e1c490cb161509ce5db82fd04e600047b055e5a6221c1419445a38db21b4c4518f1d2a5a0e242d155d98ede0862376c89b0dd93b4645683890862432c5e6937d06a53b067b89109002e113410c43f98c0a057c7608ed107f21a82ad7d523094d502e36b940aa2575774ad745b5886222b4475912b24de238a2a7c83b11d6238c4738895114659b42a785b4ab9326e46de55bd83565a72492c925118d56c6233846311f22c428b1d16307710326477919711560322acac7250e521b2426940f58946180435f874f193a06b40d280f4aaff23bc5c842d1abc20b42aacc8ef10b9551e1518bf4a9f338448ea4d878f660f142ad83c6979320746c349c988222f223efc281130e26c44e483ef004a045c08a94f90fbd54ee19483250722072aa7cc5e1094644227fcc7cf1ff1539e1c28350847b196411e54b9a0a24b82444c147111152ae4758ba4818722aca5580c29947109c4778ca3029644b2a55c8ab0dba4b9426e8748a94b17ec1b98f459e8a01cc44f85daa927128c9b88d0a82a7054c04d80b6a8ef3c14a15c8a128370bec83e96330bb930663038c18a22f445ca21540d87125c7c1e353f5871a50629eec3f31c192f061758bc0a7af0bd484d538b8b661e0444753058eba50ec363882f1a662e2c679813917e9156e130825b2b92010429793052971153e2ad854e9db722b476d442991fa16ac020854508520b8cafc5379884a4e829b6c2eb072211929b0c7db16654d46a5981711bb14d2604889ac985723ec8ad88c1051e30aa7e9c38527e6118c7e9813d007645dc1a788af0ab1401678d9004936f26dc8845339822a1a82998c6bf105e4b820f9c07d024f183409340898c1a02240f9816927b94c8e15191c286271bd418988b6a61b0bac8ac43ff87fe2c22983d09f120d4bf690c82ff06694bae08b90b4a5731e1436a9360a53323b445692ad08660ae44728857213d34e6456912b1a724b92937cde120f543969ca90e52ab12ace559805b1599003e1cb800f01b5494654e8c4914d1448652a938b144d2f6e3bb86d317b64db425e87770da644845ed925125f908a6233822908d149463bb86d324a22f6a73ed3311cf949463fb953aa4770d24945520f8f721ed49d18585236d3e7636c8f9c837306e43bc92b8a3f720e4449416b889605aa8ead2d71eb22fd22d6d2d70b5946c61758eab1d8d46461758465173646e409f8b6e883300e420c424591420c14122517390322c228afd351213d393645585c684df1b6c45595e4843b393410e852704dd3ece6b88699116a22e47d9854b2685064e3068192a25b22b48968c10a29f59b469c4b5d915a4b94b368b5ca273253457250e799ee21045d293c90b0e4b9286dc7751e6e2104455915e91a30d1c4684a0d941a016c50d400380065c2a86bc8b51172451414090738a9a4632836c1e507fa0cd2831c44f0256115205fc5ab0b6223f4b1d8b9b027e05c45e380bea0b310ac0ca50438da650b441c940ca03b07749074f4187023d027d7c1730712106c23388fd22450c9e78e83268c4b3c043124e9585ea40e270fc5b30c12529c84f90230d760ba40b68d1d008137c63c084bd0c1216cc811851f038600726eed2eb1ef934f61c285b10b564fcc9d04d199136527c2ec85db1eda127c1bb86cf0d962b3a68bc2eb2d312216231888508cd334e3a791e921f62e0265bd199205e24ba632c40114792ed6517807113ed0cdeb9f923a808b011419b4b198f6a4b0444a49a9935228ba077c94d01dd081e5138aa5163229aa102c205040e36525c7c52b21852d2e98f8e5e969347ec2ec4b398cd6232c708925d0c3e04c45fa4b29944601c44f54b03892649ba572c047021e03ba536c69b02be08224e0cc49147126561598202823f047c0bd424591421e7c3d083030a4e148c1228b26931746647088b088fff07bc7174741a10a1bda322c4a70ded168e59f91b08b43016c36d884b0e821cfc26d84d90aaa05d615981748ab3063c101451b886236521bdc01306f5145eb78892e8973003426e88ab2855120636b84810e1d12be3fc96a089372ce453f43e59212256a1bbc06b1651) (ReplayFast.packedGroup 6 0x14215ac43b262600cc0578865056a11bc37085cb155a2a94553805b1542230c3c986bf11720fa41f388b52b1a1f6c93c89d7124e28fc1b38aed0bd90ad615a93132a6200ca15ac0af012a4c4c01982b5107619849e2805b154220ec04a9313015e00cc15a843b154e21943308683061217545568aa3154a47944f7874f06fe057c66b88b922ae19b433483e907ce249c49186a1127e24bc76a807909da4fda341ce2103e62bc2330caad088e016c3309389249a565c715963106511a0633e95970d01198699696612cba1ed4371866103951a066c985f08bdb1d3c450906d1e02078c6cc8d630aea20d22a7ca6329ae2b2a21dc54f056a10ec8a6883b249a1b6c4558e790ef6396c13584d9298a36f22aad29d1b49153e15a883b0876493436d966d229a01ec45583370efa2fec8b28bcd04010cde19b873e88774c4c0198447219910b65fd9164867b22847768b4d0b8a242484342b58f7a4c4c9b44033a62629ac019883b0842490c4518d95155a22d43de8d86840f22840cac2f5147d00ce5358a55019e20ec60f80af00b62a84461879310ca065444f85c50b8628fc5568aa7154a1d3c45a900111721f6c14089231666250c4e9890903c636645e98575287e20d419e8bbd00660db404e4195819e20ec60f80af147e0bf406d40cf91e6025441d88ab019e2db49dc8104812b20ec0ca8207012a10b4866420791e2165a04ac095040e50145534207812a20ec4788195040e5414553814d80b61b6c21d814d213e2f1c15a91652ed2121c2aa409591e206541f98095298a165c86642b38f0e318a115ca3f06ce29aa111ce331141025641d8195040e23c43408cb511c2228cba388f70b563e8401e80af1186408c5c382230246048408e86bb1f9202543d9858d0f7a08ac60684d72b3d08ae0918615045653ac978422b8e324be411589c1149508ae38c82f501b502562d5868111e206541038cb511ee20ec47088a32e8e408c11181210d7617cc08e83cb1f92048c7d0803f007a02bc02d8aa110ca14e43d4955d112a223c58c8097015a1e1c1159259016202541048ab6844720ec02d86630aa6397a0cac8f1044606549ce8e1e832b23c40ca883b1d1223747318aa7259e088c62982b30b561084057820711862e1caef83f3268e39bcadf85db00c6153c2f68329064a067462d948c8bdb296c4f98a431d9a28422a7cd491d1a2a92111c2b3032a398c96785ab107623c47448421015e228c10388c30f1a223c44b82951bb2115cb1a90231a92088a159c195259e16ac41d88f11d1223746a882eb1a3a37643f581710d76408c68b8614832b23c441d8195272a1aacb404223970e036e8f288a0815f20ec3f280af11e2036c1118195272a1a0c21494a6844720ec05788f101b63a242f686d50fca1ecc9c5948311ba55bc2a840db815e23c436a883b0fca1ecc111805b286216ac8bc80db2d9e010421a948281b702bc478883b0fca088c36a87b300b64e2c1598207085a036c3c1924e815f02bc2a785ed844620ec3f2924d0daa1ecc2ad8ba08a9f4c4c05086e711861e4c432854f170e2ab45478a6b21ae17622a7c54f044620ec3f280af249a1b543d9855b2c56234c1e3454f90761f94057924d0a9e19f45f7454fa626016c32d40af815e1cec36a883b0fca1ecc111805b01b61dd43c1854f032a307c1f9911c8a9f1b5441d87e50f66016c111854f22ea1c5406d87810aa21e0c3ba80af21a622b40be950e8a9f1b5441d87e50f66016c11180db0f0237b415a82ab294e153c86640db8fca1b5406d40af8daa20ec3f287b30446016c057878101b71c44a4d8fc0815f1b5441d87e50f66088c6f680af11260aac8ba8710815f1b5441d87e50f6637b439d82230f06008443f819511e6307ca539059206a523444a917504ca117438a80af01c615442f680da90ff20ec36a87e50f6637b411191412861202e1048a8e8e771b5441d87e50f66088c02d85832bba45e499e42b39156040c3ba833684471f94623420791e2202a0ccd09f27cd065e21888ad032e0664b3b8356833322b40cb803f28ce0acc93281990712564a0ccc197115a10c40cc953f078d0666456819704463904aa8803f28ce0adc88f95dd1aaa53040cc88f528d6081c43f42239c8222b401f843128ce0adc88f95dd1aaa0acc932918b29de0e3c8d64199807e44c415b9466832f016c2188197044622b41e28199115205f42e9472fa8e61e8450a8ac7211a28ba111d6730789065e7208431115a016c1ab819703ee07bc1e382232082323c5c28106844710c4456835306ae07bc397822323ce355439d8de124de5a24082473b915a10c41ab81f71c82447cb498acb222e2b4a0cbc431115a0d5c6d1819708621cbe6e783c4832f22b421883571c82367caa888a9032e0f1c101872f0dba1cec6de8057223e01042be8e5129824c1c8de893c9ca324c4b9888929b3f22b421883571b3e368c1014d9f886226e41e3867d00be367c21888ad06a6390402d802b020e222488f88411ca246b6a6088b528d939460158389235a3672720c431115a4df41ab8da320ae2f341598dcf0c66390410186d324aa1c54241805e9c834df421888ad06ae368c82b82b31b9e099c017802b050a39041a98aad070e40947284e41886222b41ab933b23ce33a445386d71c820104423911f2d1315f4449567d8bb2))) (q (q (ReplayFast.packedGroup 6 0x230447788eb1c0a38548b58ae71cce174c36993e5115a06f43a580970e6e23a4a1286672316074c1a9835903fe299c5408cb113d507fe0ff8a6f141e2afc65589f083ff32544fc8cd714ed025e51388ad0f7a030c70a86d31cce45ac2e981bd118223bc4758e0527ca215c42a80410e660d5c04b80a72cf206744f78a7f03fe281491c8a1683ff29ac1bd91fd157d06f68b5870f090630a2061c1fb0f7a22b45138197018607fc5d287f311ca238c9f294c110aa41ec70a86d3037a20cca778bd9137200740e987330e7a19f43888613033a5c2467541ffaefe065c3de88ad084e4b9421c88551796161c2c88c9b275a385434186d326ea19f4a6386b90042184419f83491f95030e0fd87bd144e07fc32d93ad071210e446b843725ca109c4568e671c2a1a0cac793750ba6030c1a493c300b2123426e967911b2040c0e389070b4a4eda32dc8d70cb610e421b92e5084e065c3de88ad275a385461093750d721a0c24484cb0af639443d69629177e29e44fd8a1915161d2c5fb8f5d1a25394634187752dea575a3d6c489067e07f402c83248d731d240e981f7067e040c191819d19d51ade1c48f2283ff07ec0ff865b8da64eb20ffca2703f622b473387ad03fa07fc47888a90cfa196a0ffc7ad03fa07fc73394c11c2a19f435b909f0cb51ade3d681fd298238540e993e5032e1ef445688e910aa1ccc39e91b72ed61c444198483033a0074053805f17b2053c48386b70d721474675d629251e27ea3d6caad115a539c0cb9665106a58a20fdc7bd115a289c01986db109601ec3da8e5103fe1eb421b8bb11d0e0984a7395dd11da121c52a81fb155a33ac45c4e518f7a212c36d8f41069a10c45efce4d078d0d3636d884b0f6a01ec01988ad1cce39445ef88a9091a3e84972834d0a7e56dca774fa18db6212c3da807b115a160c9ed852f2e9e4c3c712802b21752f7e48393c717be2f627a0c7bd0db6212c3da807b006622b4731814d2652427cb358041223e16048ba8749067e0c8a675c3d514ee338453847f39156457c472414d909622ac47690ab029a452a3d2c17504021ed43dd800d0fe6160c29f41578f8a1f0c0ae8157166645ca1dac89f113a1e941da862280d31d3c89a85f70bb21274a6c84d3094e26944cf80691232155c77344a789a626844d2890d03c2246219ec333114217142de8eed0e9e0cd40f18909132e0cf45c086f70fa6155c253815d0c0233aa19ec33503c643ec19e4edb8d8e443ca1c4df18d8e209c5c947fb8ff6194440381928ff737c481187fb23053b463c287169d9b0f9c5994ebb8e1e1c543c289ca9d5b166c300906110e20b1c76684cf1d5a19b4499891f0d423aec0af8fe52d593b362cd95e120c2180427b84f31fca43a43504ead8b361a7c76f8eba9d1b569c6a4435586120de4b428c5713f50d063bd8e89115e0d541a883410dba4c6a744c8af0dbe07f49bd4e7990da152c438477185961dc216bd5a305ad37fe3a98dfe855b0e141564e1385f2384a5b2d3a716c9014644f80509b4b1dd46d24da38efa368a72dc6e128f90ae645682b89b27106c6c948d59c422352677c64f19dd394645591949c9b4934b364e1f91d6439a1a0c341247512e642a84b88b471b5c2d14b8588622e125a3c8ef2421198e01597288c331864331465d8c321972005c6190015002630c8008820f1864083465b8c32196a2e9c6190ba514fe30c853e8d1318643444aa1a9c62a8207cc0f9154118a63148aa08a6f14dc55046438c862a82323c6471541192e3258aa08c6318c4550462b8c562a8207dc0fb154104060808aa08c5f18bc550462d8c5a2a82298c531154119263248aa08cff19fc55046418c822a8231fc63f154118f631e8aa08c7718ec550453b8a762a8229ec53d154114d629a8aa096772cec55045c98b922a823b8c771168d32568158c949bff00148d9436186c24f5a6d2c7e52085368e1c89190899b00342664d9f9f82500a6c9c38d224531a601f8c6897d74eac5f54d87a82654726bec8eb229d35ee3c391b09ac30f74b554d51884e44b2677c8bf286d33a61d195ec996b1dec9064c8f915e4a521b9c37320b531f61c68d6098c717fc6304c5b9cd231f2623c78319d1016e02d8ed098331dcc7a04365870230620a9c36502a512e601f84b88b4322ac2d049cf97b6273a4ccc54d133130d63b9903a92e33c44ae3451592e21452608c3891bfd108e21192bc8aff0e242bf4bd3a7e64fd25c2c8f72531101e3bd840696db1b4c8ed4ab78efe514a15fc77f057d29b64798c1093af1b5485b49d3914a35ea4e0c8f31aa1250e1c29176927b210c9c64805870e201246ec7772445234e47791dc90ff22bc95b4849908639e2286c77f0a1920ee3c296c881ab1ddc06a41a98ef206a216dc78705b5122e5be848a8ab7098c2ad4835908239323f8c7f110911cee4768eda84bf097c33e47318db2491a355c033155d1a0e36987308cc311fc8594639896240da2f6cb6f08dd0bc600d877f05e1172e31c8aa0891723ac4b78d3885e307dc61a932f05e235f2237c77d03ee22bc9e48ead179e122c0e7443b8eaa1c9215ad61715b902be449888f05c6240a04ac031010254ea019c0af012a4c4c01982b511862e1c02d8aa110ca2ab45738a8f154629b45528669194e22e42ec83e907ce12941048ed519dd014630e86230266) (ReplayFast.packedGroup 6 0x41c01d8dcf12e147c655791e7955228fc8f88aaa90b319ac42c4d899b120f1219bc07b10960cda346ce3b0d1a0ca2042cd691dea33540428e2aa36746cc8eeca6b23b70dfc4f751b3a65a08aa5c9ca7b06fa286a427c1ef109d207635f881d17250b660fe884e8423193c61e8abd04220f0c16c4211888e30f40958abd15ae1ef48dc8ac70faa03148d98211236e297a8dcccb11ad146de17b831b07b2155c6e28f1b214a24ba108c44702562af456b87bd22aa03146b48a470cd609b465882f5158e1f4c18d88c710ce1a7486b8115166504ae55e8ad7042228540628d69272e19ac1368cdd118e1d7ca378e11150e219c5ed869d158e04ac8d981ab17462fd28d9cabd0cd62b5c3e99397118e208c433875f0d3a044c0958b3480ef011403b51b19fce0ffe3368b0887fb0ff41ff43b3913e0ecc30f5071a24a0f1a3afcb9f01890d4620d88af03fa0d441ab838d015113be0ee875f20e250ec10a821309da13bc16491ad98e61a82066c7830199468e006803f10b6099a8cac08d0d061de468284bf096e00c4acb81f12629464636a86e3245111760b8845d2d6d11b67a082e90fd61acc2364239846e08e43c3801ea31730bcacb51838dc61b8497b5179985e19f28bbc5350f7145ce773914d224a01048b5c101078d394e07d914f1ca62a8265dd22d1975457e5878933258e251c04e514f8a7a1b843d95141a572416a896c5352c5d44ae89190291999448e3708aa10795333612d8ccd224a18c41e4511d9fca178267ec6d319f9214e13088530f6907966cc87250e460794230503da40e40f2289c2e504b6144a88bc173222e449462e8f40a22f14ec3318f40a1f700dc33b50e9a29a1b6c92687b30a7614f48928dc0a1cf208cb0c50d7a40e371cb0c88c6a1a7481c6e388c710423a5a773c6db109a3b9a6fccdf90f6506e60b9860f03713c9674b92329c1f1eccba38df98a6a00c2168c59b05a21d5a652c8c7194a1a6231cc8fb1e4a194a0dcc01b1bf2383c0dc8fd909b218e2442c80702de2212819d0331675433647982eb2372380ca3a4d818ce219bc46288712bc23bec6c082d6a17719ac2d650b7902a21b2859c811277942ae30689cea10f206c3aa8723114233242df85c10ae619c42534ee78a761eca10ecc9f266606940d68ee7043941ae82c8a26a0b73094a38505986f227ba821c78517b6006cb2950419676385281dc59d122226d281bcc970c7d2fce5f985b30f025bd4b894fcb8eea1b4c457913f02065cc4330889298171dd436988af16de44fc081887f181653d426e93ce9f43468c63f4f5d805e00ac30c4f418c7a19040184f2382da2dba5e0c8fd17810ade17182b711293b660838056913318f4320939f11310da60098369042d226647e8e03113244949b74e87873a119a366c6cd1d0d0a1614282dd028934062d98d009d0723f41758e829d0f1b3c1bb4c958f063252728c49319f508ee47e8d170f060bacab0801f27620aec11d4de59c361d0a6e5d1492dea4eda5bad4410f060bacaa6870e84374aac449821b2699083636988ab0ef2344c10681f716021c3c42a847f16ea4b9405383569b7f19f4abb41578d061b4c45587751e6e20d4420870f037e508c100810302ae5d7444984fb1db1360e388870f13961574835865c9abb12c405a800f82de003a422c8af03ee217a170c7790da621140fa82e10e86224c330870e9a231e0c6898d1101f62a8436b870f0aba311a688c7830b96192c32484810a82344401885790b9f0b9c2e748d991b2228c1e387110e2a040455086310f0a11fca92804091b323641e34d578dae37922bdd23d06be0272266c4bb0962489c283445f8eea1b4c6238d131b0503f65ed8e810eea33ac07e8f37099a107c20e8b6f1c3647449e88d6f08be223a266c7751e6e36fc67586d324ce0f1c07b8baa81fb3cdc3ba86d3083622bca8c84cd0c660f2407e80f716de5dbc01881030af64aaa689c6d91aad092e14f824a99d71b5c25b870e99631b4c3bc96fc88b3116479f4cab860e2e2a64ac1c517e6579438b4c238c961eb260acc2317ef0c941918bcb81221cf21a9c8ad08620d4c454823d0cf90d4e45686d30dae1b64a96835306ae0e3c10182bb22552efe369885d120a1dd4a6691cc96cf167c34c49b9a816565a472c66b1f6516be2d7949c91b32a843178c1490af232441687368fe7047400481bb0f5b19240184753820e002494e473d879634d43194737a45e1cce5db8b088e5700ec31989708d730f141e38091064a0ca41c3965c8cb72c244be86c116ce31bc0028479191a1cac3a991c28b233c0449344398872149c30e4439914253746004437892e5692061c0c315550dee815932d101d055e42a8157020507ee6e58a170ee62a220abc5870af64fa472840c3aace2aa204bc7bd0186324455581fb1552025c97288550f7e055c1068aa482af07ec06187bd19220cfc0618097084e22b49728855215610dc2b1843907e6399c9ba8af11b96282c5358aa314fe0df416794d902ae114a1a4c8ed0fe5025e06181fb012e52ac19fcaab03ff2aa43df8aa4837b357454d4097944e4f9406187bd115a385470285bb22d62b9c46088eb11de025c1c48833283a5d9c9e588e926ea199c010861101ca018c2ed8f3a812f030c51387bd1c0a38548b585bb012e1abc2498ae72cf9025e0618a270f7a)) (q (ReplayFast.packedGroup 6 0x6942e28f01121a25b44b183bf03ce03ac9fe9442926f51cc5518a55103b289c1e78f2905ee399c2ea88a1213a317c18d85c50b86069478089131282012c4bb83cf1e92491422883f71266164c334869c8213042453544a18b36128440e91ac809705740254109849e002c6a482a90cae289c73389370f2600cc5558a55079e317c06d81a51e022a9c51f896d02120fd481349378016195c513824f0c9e42847338c3b161d245648a893699ef00cc55542a98552195c0be8b428b03160429f42a9954a33dc005824f0cae289c1548e1f14d65e2c52a42a98016193c1278657144e399c8508a6b154629544e68aab1e9a2aa462f8f49079e228415494b71c6133de0058657144e193c850824f1cce32045878aa4990322ac4758ba519ee37dc8704b0f94d62a8c52a8aab155228fca5b8f49161d0a5e8b2884b052d093e0be824e968319b43348c80843b0874542424f8cae30ec0058a270c9e4284050824f154629ac5528b4116862a9c61d8aab1cce332c51f84310369332e1b982f520da1a6c34c94e52f192d065558aa50ec20dcc554945d03fe52dca91963318e61a6a26acaab154a3d34554945d1142327c77795af0b8a069426a424f8c9e002c850824f0cae30ec5138e670cce29ac5558aa30cda19a455284e71cce17545a08aa723ca320451f8431223e49e46b18ccb2391358e5528761155207fc10e4c818ec20bd477688a10b8a129c6b14b41954a1d841b983a31cce230c5a18aa903fe2c3cb198a3f083258147154b0f85ea2a943b08f4d155207fc4508c9f1dde428c2e281a5161912863e98c80849f29ac3278657049e2a8c61d8a7f19ba2aaa127c00b2142195c61d87090746289c7338667155634a4336866914fe2a941b984a123ca2a9c756881127fa574c40f911f12d624cc51f824f05ea3bb445085c51e022c3c87c44a1955629fc2cd8aa50cce1c244558e2b147e12841f99557168223a2250d0f7094138ae876911f16832aa440891aa894322ac55283730746399c17a8b41154a2aa4a2e81ff1d62128497e85c5296934a63278aa28caf2abc3278657252a031232bc17d0cae2aba485c90b1195195e062800b0c9e42840509381258e2a8c32b8d29054e23145138a6b15522a946e6919910562a9c5848933239a1b7436f80431c56227c78081a50d36112418c4e2ba09638ac30e4e5381f60f1a71acab90ece2a02718c933034a3c02715c527121911be505838f871e11ba694c0c50c9e2fae9c0890b87e606d2428ca6f17f229023a4c6e10a661eca32cce530202377a32bc64f0bd74e0496388c50bd329ac5fc8a3e8b6f33cc55345958c9e2abc48285951d5257f22cac64f120a2abc46080c51ad24e04144890a85e30e3c1784487902257da19ecb95154d092e0058a2683e740a429f41d9a3e229aa0bdc24b16e105e655c8a59148203c455e40dd962a2adc57440d7abd22aba055d397155d021636d8aa6801746cc0ec81f30016022c996860d28120ca49e2819d2cba48b461d864f1ad219642f285f11686124caea8b1502860f2c5ad8179288e1af406e86f700222b24508916f2bb1002e0f98ea903b2193c6b486570bca502445f800b0ace43b400e9243187622b493c878b0d1a0a1c0558085276617a428e4085a3d6160404240ab8b6e4a7c042c8510f6d002e6b48e2b03e63aa445f80d70c9e19640bd94090cae35a406281d923660c2403185eb2b2e1b840428c3b2c061d245ad800b0dc238840558aa515462aac5538a550b2a1afc3d984871c6a00445f58a6b05fa0cf25adc1432392320a3a4c6e11156212c26c8f97263a1d243bf8174810b07cc75488bf01ae0214acb43f994e62b4455d8a5d14260fe44fa46f3ae9e550a0f9c1d916b630eca04864f0de6022c30681f3249606742f295510be2124c58a96368de72d6ca048c3b0de634a419f8329064a06741c38b150bca5544a304d29a48e1bce5ad940903b235a432b85e50bde17ac379864f1876159c93c801d289e4ae2379cb5b0c9e35a413685e5281230ec73381d909ce175451f8e6928e62ba45528aa314d62aa469486f315562a9c71888132c9139a6a27925496b70764921808b265a183432793c524965024b2e819d018a17942f884931cd22d6c9c04e6995b62b34734945ea58f231c95ec66b15454ae63c58fc4a56f2c3c19a529984ae57044b88008a52b57ac9c0526fa3ce29aa578cc6b1575126eafe8aae83b346cc916926f1ad2126c0459427265a17945a195d51ad2126c9258287033a1794916926f168646cca048c3b0e12193c3fa8af10116509c99680b101ae09b432c80c5028637544bf9785239201041f980e7020e320c3db856300861af42908a3f154a1bd4551928f066a07645358fe70cda3d84301528f913e188a042c64f018a1a246b486591d522414947817b010a02ac21e800b029d4a3e3708ddf1cbe4c7429c9598a4df50249168c3b0936022c6b494270c9e2a8c5548aa514fe29ac5558a0b0f7e3afa19ecd5b067a322a24dc49b245908f66b4823d045e25fc101449b9876193c5558aa3093629aa92cc435020d48b66b480c50c9e490c045932d245a36741f99222a48f38ac6b44d63961e358a715c329038238aa921c64f018a48ee55188d5247319ac557522d898a488e9c08aaea4230674a399460a41b2aa45558aa729da282a6e7c00d20ca) (ReplayFast.packedGroup 6 0x2054240820b102a16f4196919925b6232446383f30ce624cc4b284cf154e1b1c3aa8b8d03121c92267ce1516024c242e984d900b9120633d84cf1415076604280d703b2207c2408a7b149a18dc3bb87851b3518de53289d71efa18dc51a4481903e131404281d90daa1fb406b84c310221ecc3da863f29761ddc7be8de3090245d401f853e93531b546418652903f207c0ec4861a1a22a9a40fc0850daa1fb443046fb8272551a368c45324621142042c085155d16567d0892283ff1b6c457877f03ee4dea042c0852bee2a945359399102202140ff80d700161b6c5558a8f0b2a0df41b38a0b281e28fa2caca5507f6208c41088110d26165487386b50d0a17fc1398e91147e0b3ca078a0a8b2b29541fd834b025a503c69b43b79cf21b42042c08514d506260c481e6810b02140ff881f1191021655581ff01ae021440e8aa510362a9c3b088231042206c40886db0c7e16f48cc90e70072259c513958120960edc50581ab25623e24a14890c876f082ca0781e924a628fa042caa51556206c40e81ff0c7e035c2738693076e021443043b78f7a2c7408588231042466449787610b7a165425286fb1aa6177a0ffc1ff00160edcafe8adb159a2e1c8bd8eb0876f07fc06b84e70d26002c18489a914f62b6c54f8adf159a2e1c53287bf0ec21b0464f8eb1060652f463b849d18fe256c4d88aeb0b3a205c1db4aeb90e634fc16681ae935307fcafe4935a61605ea0ffc1ff067e10ce1d1843289e7412c3a3817a88672abc5548aab154a3d34513876109e507fe49a8aaf00160f0c5358aab155207fc219497b86520c8c1ca810888672a945fe8433147d24de1e293e50d725974a564935955e24d47a78a7514ee29c449b897787e636224b6c6530c7e4cac94c8dcf253a042249bcf4f119124d606b8aab126a48722cac9b10b2924d63bf822d23cd24865fe8a3c90c3374c2c2485d91423c7c5c1459386ce356a06bcaaf01ae29aa2bdc6e70f26124c24a8f7312f60674000818b0af5035e06b859307f6295440fc3f31baa194a40ec00b151d164e06b800b0b2623243f686d510221ed43d985511ee60a1c32945938b262322368d01910e11ad634990d48d0b16f432b868515fa114408985da8b2b155c2ca46578b7a3a3a2cac59d22fe21ca2c9caab0016164c5474441a7ca4f8c0a484408b27002c2c9434b947e0d9c1a54593954a164c8cc863e8b27203c411869314fe128c7f090d48a1b2c746fc424f84c636f206bcaa9155e093c5558a6b01ae3832097cb3b11510136026812f0f4513ce59181ad034a05ea267c2cf272e231c33a8e7920c24b6c36844338d822c8c0ce832327ba5032127caaf049e2aac1dfc76d14fd093e005824f0c7e289c5478aab015629ac53f8aa9203632847068139102a0efa1a9ce53174d093e005880f049e002c5478653206e071c65f424f8746002c127835287f31c2437a8c9d1ae50d4ebad8aa513520d4c3608a75150e2a64a529492877f4b6ca52828316690d4e1a98d7315d606f21a9c7090dea06b40d2835302f62a1c62a8a9882f7328470688150ad204e40bd435387362a6a127c00b101e5174030926f151e40dc0318325070e068e90e8aaa8213125c048906481ff52ac640850d25ca16a4490404b9156531442a8432801729ac005804b144e230c32790a10212068c07f84bd17b633d412787ed0daa3dcc7048ebb2b9a06743da88112392049462f8a5d14b2298450182cf2e6a4184109859303b6077420c86b4849f0424005864f2142012c7338a27034603fc67a8aab1546416c5ed84bd0dce295417b83cf18be0c6c03194d50c1a2d9477783f910261d5459786c7171a0a0c88885c5049d03fe0d1800b0096289c32790a1021203fc69483530b2a2eec0198e67014229541e78c5f077e0aa40ce8f7d1ee61e3c249820b14fe166c27c84f3154e133c6bb960e8b2b042407f87ed00960cde36a884b0f6a01ec455833717f61de48b28c8f02e90d4e07f8cf70095092e7338f8f1d59068e02581090496068a11ed44906ad068e084804b1876068c82d8bdb0c9e2aa433d95d325f60d4c11e41a38212012c12580ff94fe068c0258c3b0b2a1d6c07f45958096068c6948d6904da30ec73386010aca2a9c5558aa90f863cb47564565954e2aac5ab8aa88347012c0d18108849705f436a885d1ad2320c4678bee843733f443041a382fa55da0c9c77920d1012e53581090c9e002c2ca87f70cae012c0c98c252a163f542b2964e8097195c12581090b2a1fdc432821b0016193c85085d5018a20745618a8d14ca542c8bd8ad50eb60f3c10587831a260c6c67580431dda317c1df819d1efa2b6c5c68edb1be224cc01c893f122225e402581a305a6115240ec64f2529195e062821b1a5248e432b890b155d195e5538aa91b2e2aba1fbc2f9225d086e005864f02122f6c2ca87f71d023ee40ce824b07ee031462f87750da6299452c866b118e35d440888af24d61cfc75b821a87ef04243ba87f719d63ee45ed864f00162efc6b48cb105160a1c93389711ade37ac9da43bf81d65b1a154c3f72025093e486890920c65c1a084caa514d6042419682a90016193c850824f0cae289c73389370f2600cc57483bf103e479440e481f849e2952250c6bf0c023ab440f84a0877f24d452c8abb157e42741e78bd718be1afc77696bf1d36)))) (q (q (q (ReplayFast.packedGroup 6 0x9641438255087a0ca4020929d1fb2047c0a74039810a002c57380cd025e03bc01c87f7010a002c11e84ef14f62a7c56d8ac30b7a29942ed85d929b2018c2498cfb15aa1b1c5c68e9b22f60c1459f8a1b0eba50ec91c8cd70c3a3dac03a85251e4113be11e812f010a4a52164cd1500e908f6277823d15aa04bc0058a9f010a2b0c2de8adb14f603341d18039171a53641648a352472207e2de861d105a149c1fb894e859316f42ed806329b22b6c5c683a3065a0e94b2c832914361cf41c4875d01ce27f4a1d8c010c4631848d38669059210647f9423d825e002c277823d153d13be1d1812f10ae13bc42c881f14ea2b3c4eac66b2c7e4664490c94d105b16f4416481f8cd6365c4638e1114e620ac8cc8b09226a253440f485989de04bc0428f85010a4b1a277c08509de2a8a42bc12f010a002c54984ef1bfa341a277c12f0cd6033407780390fee002c3ba86d319f62e7c46383f3102221fc7e540cd810a002c573812f01de00e43fb8085001603342778a9f15b6293453285bd05fa2e340d38ad489df13149c040cd825e02140668adb14ea2af48788a46819b00e409780ef0fee1b9c042800b10ae29ec54f8ac3149a16f411e836719f22b542ec85db0d8e2e34249806322160bd451a80cd06521cf408e8a1b033a039c32e86230a86149c29284ef1d41215e0978085001616dc11e885910ad08f62de80ef047a00e22dbca9314d243c451e412f810a002c573812e86df2a642fb8abc86c729a46fe89208323057c4b986d0825f2aa40c8812f0d8e207401c836315aa58845394191825e1b1c077803906de2a9c3fb81911f710dbe557812f0d8e207407780390fee0dbc67d8493113617621b1c36301dd0dbe5728a7286c7226c11ec7f7034f33ec24985d8825f2abc1b1881d007203bc042812f047a428453596210b6e199c5138aa706de20945c591ff07e604e422c8aa3141619bc7a2875d161224cc5998c8d1fde247c0d3423d94d60d8c01c812f2c4200e4042800b0c9619245858031182a071ca0683f3290104be07787f7115e3ee4369812f033a44840c8ccfb0da61dd445791cd167607f49548191193249ac6058d6d04790d8e1b18aae86df1fdc68887831a262cea1b1c36315e1069e1f0836f034e0b2417d821913aa118400b4af194d62b9651f8c6b154d215e5378af114810d8e40e80ef00723ee40ce8b0f06c629ac85085e9245e19bc51f8a270802442c17a835f1ec223221b1cb0f01de1fdc67d84930d0629ac51f8a0b08020d8c7cd8856825f06fc0974937a4722b0a1b8c3710e8e1b049858f0511420bec83e85dd0622517a01cc039155d20b62ed881f95ca3002237c5f71a9e2d9a01cc03908de584a37ccee1157911be5358aa500722c3c40e85e900722aa42fb8ee517e203bc00588cb118e48bc1f9881121921be440f8a2706e21da4237481f998e27ba37cc93714a900e604292bd0071196e7bf88a0871f4cfc58f437198ee207a01ccb0f0ce219bc5358aa9154a3d341b88aa7104a1d3c5fe8723175a2e2c8ff8d03207e00e432d896b12fa259c833928d030d0dc60058a8f154a021453580a10ce219bc0778bd72142289c7a283711a06232452a83f3080624cc4978459124642743e5889f07ee127437c437194d6428451380a10ce219bc4328811105a2314864892912922c4c3b3876906e2282c4f78b3d013a0d6c1c78a3e97af002c5478aa5010a29ac0778c2514aa340c535881118760dfc115935517ae27ba61dc671219225cc337882d14d60fec050886516261d9c3b48a7f14161b440af89ef04e60e5451f81f7068130960058aa514d630ec61288c907e610041e38a3f0d721adc31791cc987703bc11593550efa08b2612c66f0ce220b4864897312762314184800b151e021453580a101de2194589874b0ed2282c368815d02be30941168a3e984b442c03a95f8962726c463b8b13124646b4639859f08a2128c9594bd78d6e44fa5e7d43318452efe07a8d7f0d7e0cbe338866f1192421c19782a305ee2fd25ddcfad1a0d262e3f687b50f66272c2a88f72920b3c1c869869a81df29ac4c58b0f01de02144828aaf1a0e2d924c5cb0f103a2aac0778085120a2abc4108b65245e4e143359135180244e44c54b658c963a9a5abc74b179e2c52587c08515452c0653485f714dd10fe21f8c7481df03bc24d443fa1725d2a219ca2f1b6e28a20d1c935157903be1d18085120a2abc050881d086616f40d18da70bb64b1c513938114d63e0c4628b3d00e610147ac898b01de30020d1c085120a230421f8561034510ce042890520420214482864b0c9223040d1caaf0f7a10cc018828f001625ec0d146f991423c7c37c43cf85ee0f3c8138c5e8b2b127c24a859495fb0fdc49349a98e4a195c40fc74712451c962de90a88c6f194c81b85d904da12741bb45d78bae297a267d1990903426c9a740c18b7a03021a5c4c3176e29ac6a483ab0696310414d909b089e28741e78a3688e31df458c433d95321b0454a42df944e2a3c7a682df147d021647b808483b3297467f8a2c81af11c42534085955e076404280d7099e120431f8aab0c6e57ac19e46378daa1fb43bb88af0d5e3df425d84b11c525cfc29f4481810a133c06b84e70d2618fc4d48811155629ac24087851bb9133e53581d9010a035c273869300162074555863f1552) (ReplayFast.packedGroup 6 0xc14181852709d23a82042c73b06922154972402390220c2473380850b7a530c32b80230ec221ac06c8a751d62316463a8ed3060a1274292903a81b31d844368e670b7a0c248f782cd01b2285406e819d16aa55b206ec76116463d5ca398ab7150d036664f8eb118ea06bc182849d07c9008e73385bd29862b5c360824511420e6c011830501ba176cb3486f500c627e40ce93f0810b20447338a99153629a47238e9f193e46ac63a8ed30f4247bc14196330a92149c2928249035e4fac074895b07a624bc8868908809b00e447b88ed2022024c52a8d1f0f7a399c04285bd01b229c45648ac714860e641b382fd171a33e47778593191603bc1e983d1206e01149368623075e0132077c2fd0552277c1dd80ed21fd036601c8e67010a23dc476901101262aa42de8e331d61034e3b094c30d82327c7d0895b1362167457540939a3e399c329828926560f141e5843500123b62042c03911ee23b480888c300162a6454d8e47147a2a5464f819d010a295417e94be810b00e4042909f12fe194a042c00b14d200e447b8a9b1a3e1ef44bd83290646282408480d901a634fc2c78d08809f2cf41694039810a002c573811f010a024c02780ef00721f9c005814f153e16f42ec8493066a1b543878f730f06272ca85902928cd0cd654f8ac3146a16f42ec913500d629eca6c8acd046a317c49b82d38b7a176424e904b1d3220b20a7c03900160214077804f0f262194551814f058629a20a7d38510ca1e4c0a78a8e858719ac2de92d70ae2349c2ec861d1c2240bc2398f8a842b2c842cf414f8cd616f496b835a823f02140058ae700162a3c02785bd010a024c2ed8063064a0e2491d4093812600e40a786d5009e03bc042800b05a62a7cace85bd0bb2124c7e087810f06047c4c5409381de00e40a78bed15ee013c3f3879310ca0214005809314f62a7c5618a4d2b3a286c2de85d929b2124c7b98cfb1f82067456a874b0f0207745468215042613ac27882c30e52064434c4093809e02140058093066a29a45378a4f079f16f485e4093809e03bc01c814f17da02141d1862713ae1dd4465866b01250cd6042800b15ce03bc01c804f0f262194042800b0b6e46642de8335148219ac1adc9d50ae10cd6027808505c310049c0414f809e03bc01c808500160b840a7862724450b86557879310ca0b8419a812f17f22c0219ac5b72cea21442de91a125ae15c2170c3ab0f2621943358a6f15262ae45208a290b7a0bd420088a10d7e133a0a7c04f010a053c2628a65173e29620a7c04f00720214005814f05a629ec54f8ac32b3a16f466b85db13fa018c19494eb2cba0f2c5b4811d282a1972169c5e9029f013c0428937009e021495e411f90f62e42027c00b01de00e4027811f029e021452a8fd50f060a1e7be81c318450956a1682e122e9053e36a8b9113ae1e0471e85350aa2305c0a7411f8072047c077404f809e29aa0c8c57713b1013e55780ef0072013c1fd811f14a9013e0778039023e1e4c40e8b0f0322013c85082871b8a3eec0668bb70e6e25ac1e78a2b19a60952143ca5b143e334c87b874f26162edc91791ff1ec9013e0c8881d161e03bc01c804f050e0df41bf82d306b200e407787e71a0620448a7864b0c9200c419181c11c322342169c11f1406279c324857e850f0c2408f8a551b8a03347dd8bb70c961924018826d154a0956497893b0bee3da44918e8f22ae486a0c8c0ef0072013c55387e710721b6c3d9862d21d9053e3258030809f02140058ae7009d04be51e85f71481013e0278aae819b05741e98450809f00e43c980ef10ca021400580cd21420b4c02784c51a9204bc0a78a6f14e228e45108a4f14e61afc19a8e9b1b8a497499f414fa142053c6a484c3245e2edc0c88831161209544b58287079e228450e933f0669013e169800b010a0334850803901de013c5348a6f14e228e45108a7305ea0d6c2088413087b1afc3a7925d2616433c450434b8ce23f742ed404f807203bc169800b010a0334850834b245e013c1ad964b080610048b6925d12662c245218f450e9e1afc9858f7f1eca22840d6942907ed0d6e3f388c91022493432586490062383c12d9122809f48bc54a8a3d152e2cac512840123fe334c92e82f506b643dc45088c90e6e013c59991571ec10d2e5208abb145210048ff936521a90b4e06680ef00721e4c432871905a613141a542d3807203bc3f388390db6192c70740cd807203bc43280850016033408f812f098a0b4c5378a711472293c53986bf05fa272446588a10cde19c42df85c1267e457c9d4927285a703bc01c811f1aea021400580ef10ca033401c811f025e13140a7879303220954261828723fe1cdc719866f0ce224644d2892f12e62284324864b006209b41698a431efe114c50081c115de10f2229cdff0342327221ec26d0416070436894f3094a31ca169c6710cde47fc497897306ce5504169845302be09ca143c6bf0e3a164c5214255946e296c1b386bf1392232c3378671126608f4450933f212d08f644f910315d906465228a5d06ce0bf467886710901053e5208a5915760d9c17e89c92b8504be5498a69147a2a5c200836714a658e467889c71f7637142bb8273125e064208fc7e70cb20f2c32586491bb5033607780390fce021441c86db1dce41fc8a787b50c9618a4318850d1c1e)) (q (ReplayFast.packedGroup 6 0xc7206bcf4d001600e44618b870046081c5134085835a0f8466d40458072008c5138045255a2e1452a82f7010a51cc461800b2ac5011601c80d7008a008c01c8a271186002c5c38a3f05ea4e42073cb2b1141012e025872511422ba4ba282f505f65c0414e8a4480972a6451e91d9152d011601c8e67008a16f40a6804b004603766a4805a808b00e402580231a92230c0058b87001600e40a68044812723b447b90110125012e476804b0691036633483fe80bf0e7c5fb402380be008c01c800b15ce29acaef88f71c0a035c042833f241a15fc017865280bf008c01c800b00be2b9c06bc8ed0b2d033654b8a09293e3804942405f804600e4461800b15ce28fc5c388ed11ee3814808809314aa0bf402dcf4d1141011654c8eb11529008e01c8e670016008c7028045115a017c3f686d517222fbc2e99283019a035c871805b13ae03643858bfe81b322b45f786d524ae305c246826500ba1ed446b835680b7016c11740d7967e0714b3c8058819b212c1a6807b223e160c6f0810480bf29ac00580391cce011406688c3170e207402f8aa70046176c0318b3f0bb203644568e0529b22aa452a8a0b171a1d7418280d7155623ac24587070fee50cc33382ed11aa35f45ae88330081035e55480391cce337c12594e501ad036601c88ad1c0a002c218805b20ae3054a0686332bba4c62066c0450072008c70286e70612399c461800b012e2e1c066881d074a034c5518a5514d617645558aa9141619ec75f8d3f29ca036494382771dde537a069c7f701a5033601c8e05001610c402d945520ae3054319940c808b00e4733881d0b7a008c02287ed00d203342ec84931ee6071492740cd8072399c40e85bd004601143f68e050daa0c241d1885316b6050c5ff91c9008206fc2ed87b30a7214bc02180630a4200c4673810b016201d449d894b218501a636a88ab109601ec34187b502ea45949798bfa808b017c022881d004600e47338cf515e644d40318329033a0714553806915ae291c50a875503ba084c1678a7480d32aac026d5d328c9011653580390046381440e805f009a320473387190b7a1b9c2ec84931a0a2bdc51f85bd0bb6176452a83f505fa356c066804511422aac7b6818b00d22452026c0391cce0134031913480bf00e40118e05154501363698e0528aa495419492010e7a18cc02f804d078901a617e8eef19f2228407783d100d203b407580e9075e49b43e187a280d3188c3ce83c0809b12e4a624023954a053c40e80391cce013401980690046039c06e8ae91556295453585bd298653942ec849d236a536455386bf11420c144868b09094e4fda06ec0392506039c733800b10961b6c876834d0ba61fd458e82650f76123402e808127c6576a034c0230072013401987931cce002c034817914e22ae45648a9514860e6452d85bd06ce0bf489a88a1008a17645de94d929ca03747b6818b122905e60348023009a002c5478a6b147e00e4733803302f20d9c2de94d915561d84a728a551c660fd411e41798b7a2afc5208a5918260d9c17e85d90bb62284252849d0d7e1b142c9804501de42141e983d1124501a60348aa481bb227423b92b680d329ac40e8039009a00cc73385bd236a053c2ed80630652067406e8ae90b7a176432b91b502f21ba45538aab29ca1f540348f2d0e4505e657491e50de9037606e8a7e829f008c55140dd8072050c733800b11561b6c5a1848516b6174c0e5404d809a2a92069cc91007101365548023009a039c005803901a6207453580390016230c5c38d390cce0c247338a550d822284a6186570bb2176c30f861d07660c1421c849d021e03ac1d68525121a244c3e582451612250414d807506fe113a069c0d315490366a728305076a0c0c29185271d4224443b6827681a70cfc73388c3151e16f40698a7515ae2af452f876129b2530c89a94e501b2018c194819d01ba490450a883706fa3dba069ca8f14d6399c2de86c111420c2419f832d029e530c18280d329b20ed42938525121a2c2412387a110322aaa069ce670b7a530c184833f0d82315432b8abf18ea036424e881701a5053e5308a590ec24ba4a5b913504ee060c024892c81cf00e4005843100b61ae2026c0230072399c00580e711d6047c0268a5b152a053c521404d8072039c475811f0046399c005804d1532291c52f814f8b7a0bf44508c8128e5013601180391cce1b04184881d0b7a013451c8b07149d013601c8e6710ca013473385bd0d8238fc450404d8b7a46d43608a59146e01342ed411f91821ff496e811d0e79039e552800b004600e47338309023e1d8440e85bd01ce0e8ca61817929ca053c53a8a472bf61024a6c82fd047b1a1484890a31611053e3b085bd0bb21274a7287bf1d620bf41828a39122209da073c00b0072399c0118309023e1d8440e86570b7a053c53a8abd148e57ec52f913529b2018c2ec94e50652127439e80e70c4614ac4d789ab123208f484890a284ef58cca6c8932829f008c00580391cce0c2408f881d0b7a327c0ce8276823f2afc53b8a9b15ae29242de86c1226a46d4026ccf92216228432b85d9047a12744da891322122504b6b4023807223b42cb80391a3e1ef447b88ed0d26399c005901101262954026873b1022008c5648a95158e16f4042947315d22b1412288a10f3e21ac66f80250bb2) (ReplayFast.packedGroup 6 0x2b5c51889f915122afc9b2874706c203147ac866b16125b9c76f8b32848b50bc52c423d800e08d6b2d8d68810b001c4e1808481b32a6c2fd8a88810b03643278235010a001c47d95df02e60e34a844235841a0212110d5a9141503660a180d884370e4c0b9950881b30214003864f101e28fcaef80df01b218fa106c0070c72577a042c00713860212103c3c315ea2a6454b949f144a332417b86730cea228430d8b2f1e361e9c12491c283bf298450f8a5f14ba294c3aa86c7199216f445086730cea0be459793232a3d03b6676800680a70bf42de80ed0132014a0decf63126506e61cb81b883230a8c60c418d945a28749698f9308762e546648139071d01ae2518f7517ba01ac8424183988629920bcc007088e22cc03592b1063609f41f8414d95323d0c70640d38836569a042caaf000e456c552864f010a2aac31f80ff144e1d84069945d2096129431b4143a2b6001a069ca99037a034c51240ff8b7a2a3a078cf1b2b9d03665478a270b7a016e17a805a81a71b0474d84f2810b001c069800722b6193c0428a5501ae2b6c5268b8701e22b3206bcaab008b29540228aa881a730ac9c740858caa001c8ad88fb12da2302027caab1552295455780459e2a28fa005ca97171a2a62003c0070016013c5734039905a2cf474c4007800e034c02240238eb629f2003ca6b004600e451380451cce20742de85d90926001c04287ed0daa3dcc387819d18be295421881de810b00e40118a272b020214733881d0b7a176489a806b29b23d1407f80d9008a1b9caf394e5030603645534007804600e45139581010a399c40e85bd0bb2124c89a806b29b23d1407f80d9008a1b9c46180d70f261fb436a8f732b9a067418c83e10286539400394e50b7a176489a806b1e0e29140a6809d1fca2cca0a1c0390046289c07f9581010a0114733881d0b7a176424986e701b2035c7b9819d06320f8462f87ed0daa57343c9913500d653647a288c314922b44530906d10a605e46cc8f7b0ac6050c02041798322349c34d86990ad631ca06bc5bd0bb244d403594d91e8a05e4a7280d703071d54003c0071141035e56780d7148905e652480d715ad03fe0118039144e560404280d91cce230c44e889f05ea0bdc17c881d1e8a44d4a6c830f0bb2124c0c1818d040e539407f82c7221e113c1538178840f00e4022802314c22b5c21887ed0daa3dcc38781df8442499a0c6d4d914922914a7280ff0eaa5afa0c1c0390046289c0428e672b02036440e9135061e53647a282f905ee0bd444e88c3103e19a455580ff1032443c0bcc43b154d03ae5c38b8c81b3011401c8cf514d603ac06c8039065a399c0118a272b02207439285bd008a230c04291351e0e53640358aab155227bca7285290cf6282c0bc88a11dde1b3c4888909101a09da0bcc2cf05ee0be4a74831101fe443c10940d9808a008c01c800b0fda212c06c820d00f63ef42a840eb8072399c0118a272b02013c40e85bd01d629bc51c8a771e0e2cf42ec82f529ca124c06c8a7519f23bbc486809d025319b4094869a813b2514584809d1d2903ae01c8e670046289cac0881d0e4a16f402286e7010a44d4a6c806b0bb2124c06c80eb1492291ca7281791dde2284367890d12122c2440682c71032321c43785991d4105e601c8e670046289cac094e50b7a176489a806b29b21c94461889d1a920bdc17c94e9103e03fc163881908aa113c34b83f310de11643e294ae81ff3d9420c92de81d744d403580d71551036602286d3004600e43f6884b04363dca06bc2f529b23c1c2de8eef19f224344888945129e0274877903901b220b2042caa3009f01147028038808b01140058ae7010a008c02290a10072289c73388b301ae20742de8725009e29c45398e8f167a176407586bf0e9e5b2c592849d14ee3a6ca038afd1a75013e0278aa4800f1b24365890d000e4ff44ce8fe52dde12a2027c81d008a008c85080d7010a00e45138e67009e03ae01c80231cce16f40198d470b6a2734450404f8e4a16f457480ff226a536459e85d9164a317c082804f213a03aa027c5bd0bb2127432b872507ee013c4a789ab0cd22e3a082c72506e103fe2de8105157d035e552881d001600e40428023008a42845138e6701ae23ac01988411c3e44c407f8a910e4a0dc453a8a910bae0dc44ee40d796fe428451380d714d6212c36d8b57144e399c8508aab020b0dcc075c72501d6412ca1540d796fe399c555876101ae44d42ec823501df327c55440d78e4a0dc455e40858046011401c800b1166035c57380332142289c73380ef010a16f40828a7115725d145218ac9158a5364a72906d167a24cc0a7ceed224e2282082c0850e4a16f45748657020a29bc51c8a73226a176417a86bf2d9608d474d8d3a820b16f4082408595d22a4c5348a3d152a2cac54b8a9b010a12845a08cca81df42840198a271cce230c38c884b0db603bc2de8a9314d228f454a8e471536053c0ae90f72b721a6a0a7c5c30b8a16f444f889b0f2653940a785991e621a64336814c829f02144918b330052242482e83fd13a2384c0d2809b029e4bf2077ca271cce03bc547414f8f261ef43f087b529ca090c49781df031903be85080ee829b372441b4105a09603ac45082f5148229241b994fc81df081c5528a6b01d7227432b909d20961b0c074c3770dda))) (q (q (ReplayFast.packedGroup 6 0x28f451d8f1b1b8a128c2cd892f09f2246c00a820f1ee108660788085004e01ac003804501be06b42fa90a5046a1d84058818d06d6371c903892f1236005410c8f0b16362044123829d1415091e19a8be3150908d60788007008a01ac06f8761004e02140d685f5214a08d451b8a3d14763c6c6e284a30b3624bc6dd85e10d42044c2ab4235800e037c85280b1031a371c90382351612091c20582731635091e5298a511ee246d40d08f7e846b1d848528dc7240e2c244978933129a246c4b28235002a08665298be314a106b6a458006829b3d1c1b8406b810a009c1d58761154605340358a37143a28f47a38f1b1b8a42949858f6507ae06b46a0406b829a021402280b1004e0eac6a48761116608647ea92af2ae6280c50f822722d21a949588e8f21522284035898c8433021401383ab1a922a8c0a6818d04161d848529207218e24bc5848933130e25344b28235143e089c1ab8a52831b19ac5cf8cf1069a3d0a0a6c0850496009e55580271549046e2cd8d80804f046c02280b1010a001c0c6802701be0e4c822948b0bea0c940ce8063193e2a1c54c82471939009e1d183ab0d46009c54782790432053213cc5f707561d84219834d020b04145234027874617540d180c5075610cc9cb8765004e291a0c6c11b008a02140038397031a037c822948b0bea0c940ce8a8f00c6327c54383f9048f226c7ba418d8ec2046c1d18085075606340628a8f048e291c1698a1c848f02141d1817b031a031454782198bee1d8485292071b8e24bc48c8b09130e26bc1ab843f145d06362f1817b8ec22af47c191c714521d1c5b892e9030205ea08dcaa5008a0214166818d0756091c08d418d859a01140428219048e063451f4247800e4c7c8228b1d2cba0f1478883cb07e644943f98b9f224640a20c6c085008a0b3410c83a30162091c062864b06b61d8485292071b8e09e44978b090bee06344c3835686b72c7400386db1dce1924666803086af0bd49858f7f215222840bc8f88848f0e8c0589397069a091c13cca09004e289210cc761074602c4003844711662904507811b14520bd40d5802710422f0c43587d31a75046e507800701be046c82285f515022a4c0ce8f70804f481c3b08007088e22cc17a93650356473c4979169022e261c1f882790aae009c10c88731e4e13c4b7642cd947e09dc1d180f1069a0b34547434d8bee0b1e33582c6859b0314123c66b121503c60428aa2808b2aac5528a3f008a39bc04280f1048e2a8c52a960b24e63b0c17e840b1b8a09cc8738a8f0132282c7c481d50cb50b1e6e3892121ad091e04280f1048e2a8a078caab154a03c45548e0d102a25da0d1ca0f142a328440a974b18ea1efc852866b19122dea0a6ca4728fe2872078c08501e205340d192bd058d068e0428045029a068c1668a43147a28744f28a0100e20d2691091ce859b01140a68a27154a2a3c5058e4913dd05360788085257a0312078c0451216053416380f11592292450b8a9b146239244fc42c7800e2d9432586490062096c6ea83cb08b64222078c085121601147378b1503460b1c07889ef1416289c7248aa4858f39bc5218a3d143a27945008071035617e48e7915300ca472c44e940720f90aa6562881b1be503c68e98a95144a28244f6967b05ea019486390a501e2435a0d1cab914822a4c4f88a291c92283a0a6c045010a242c3c983a32dba232c1f981a3059a053454d41a3800e0f1c6ea80912a75053673793971c22232c16682c7152a28f45128a0913da59ec86b841305ea0194078c92f1f12587a022caab01e2053402240f19556068c0a680f1010a4af41544335947a294c7858a968493062484342359e1649cc76182fd0816458a0f4ca4114b23c2c55d41a3810a03c40a6824914aa582c67488110539053600380f10722021411a8bf7064a02441e383f3270209da078c085046a03c40d18e4f048a19c4337814d008a0cd20a6c14d1535068e0788235010a51641d583a3151e068c0f486710cde0cd45138aa9154a1eac169433587562b245248ad7146227e436082f500e222841b09153219d0b4e3df8747126907a61d581551592292456b8a3113f20bd44668071216242fc66285f9118e09f44158f6882ab0eac6508a4713ee28bc17a88cd216233142fc827d02a9068e55c8abf157a471c51487610e8e068a078c235010a0eac10582d31a9209240788aab14aa3c6cb058dc5214a206c49989651dd6289c55287ab147e23145478ae3261607a218dc007088e296c5308a1f14ba206c5df43118a7a172a163d459152616f416342d38f2608d404283a3151e09dc166d4590b7a0b1c33592d7058620b4463894d21cd0b1e1d58ab9148227c45148b5905ea424c66242a994aa582c408881b154e0a7600383910db6192ca9b850c8537296c5298c5514a10a267d88cf119ba28ea141ca552c16541c67440f1957e29040788a5884ef001c3258649163a00c412d82e527fe44aa138d45904e22d642f04235810a028411a42478506295211ac0c5046a0214124423d9c9e19ac1224235800e08d411e8247018a021427385d5258e4e045138f83118a06560ca84d4847b09dc11e428388161d7a13bc085048e092e0628249a58e4e044628eea848f02145f580c4847b08f41238a7f010a031496393811f063e344628f02848f02143848ac91492) (ReplayFast.packedGroup 6 0x256c4d781b10bc21b3c0c083b10f4d068e01380850756082c0008007088e416c53f876d035a0f0c7f881a31546046c65041ad80024dfc8dc4027810a0004013824b035a09dc141424b848e1fb46588c230daa1fb433592c701fe20443d985210c39091e3f6800723720bca11ac007088e1ef45d3886d02160a646eb8db084232a1451d8f0b14a1083e22d92928347001c51782112c5905560aa8a8e81df19ac68381552e8501ae1d5806b1a920bd45f0827680d7001c2238319063a045c6118d070cd62f844828fac804f00040428a4113e228a403580271a5501ae0428a4105ea27c400087ed000e481c9b2802703d22aec789851304ee36649cb8eed1ad224cca2c8f631525009e3f6877923723df49908a9280032aac5528027000e00049c7806b033a03ba035c00100d6009c003938f237a0214865932d163a068cb2e820f037645c42a992ca841f597494e81cb0dc200bc3dc865d0a79061e0c381ffa7e650620d1c007004e432c58e938f237a02142bf81b70c924a743a4818990224b1a035c027000e00041c2938f237a0214035818901e252ec1f981ad018a068c3258496834759747a580552416483c1a74189870a061c9f98fd3283a4f4a0c3c6db2cba40a43798f4a80d7001c0138001237a4e3c2b381b700d603c40d68c2282f7554c003406ba7ca4f8c212835c80032a94078806b004e0cb4042800700023f5410580f5078651cc6838f1b1b8a42944998919154e25944d78aa9030e35fa07acf5507e6480a000c06b0002009c003817b0346106c0c483c5078603d20d1c20f2c0d06264578007071a26b46c98bd327764d5c70b816f03fa54b436e810709ba14dc59d84910926516a0bdc007004e027c52a806b0786009c003841b078a03d61218b711551027e8aa8a5480d72a940008027010a001c078809f00d63f540bd820b088e062455391e5144e0bdc07a9086831328948528f1b1b8a24cc4d1892f12e61d847d68a971656231c4df82d108f63a6a0bdc20b0ec20e3405881ff01423c6c6e290a5125e246c00a8a8f17c629fa05cc81b065e231a04fc085004e03c4003875f07e601ac7ea81a305e501ae04280f1004e2954022c32d000e111c1d1841b135a05341e280a11a0e19ac34482610ab6204441188211036232c5fa8125025a0104158869f14fe163c55384db0b190006013832d010a001c223804528b201ac55c89f314562a5403891350002296c0a68f51158e328470690a50ce22fd477d82a304922c54508911d0a12398460c8b3d189e31ec2df8ea080030de403882a11e36371463382f7214a2c244978933216233144ae891b128e0f5c0d88b350002178404f849f01710536003841b135a3754125406b810a0114013800700d605340bd8fd5048e106c54783c5048606247c88b71145d06263b0822105a62ed41a48a1482f70214022806b029a009c003817b18360924852951f03125a147db897d046a10fc1bc89f683130214022945900d6001c013814d02f6306c124946f2a3e42941398fb7031225f411a4249800e0e2c20d89ad1b1603ec62e87ac82f7082ca2c8761065a111c38c9155214a05ec78d8dc5161224bc4be8235031209241bc89f7135210fa0c4c7611b8a429478d8b0912fa06247a3827906e227da11aca2f086610fa0c4ca992e86341c21f417bad0a297c9df82d3143d0536a2c8761157a27c45148a9302f60de40a6406b810a0114013800700d63f540c48247083626b46ea823504960f3c5dd424b81f61eb2123c221255e55cc4f38a1f2266331211ac08528b2001c4d682470cd608d2123c0fb06b508d6003832d088e0866a7c88ca83131d8411089f114522a4c50781ab0d4a32f2035c007010a009c022838b0432091c12584e7046a082c19690a500d65a1478d8dc512662594124818906f20bdc4fa86bf210d062651692d3210e06246bf424993da0de4512406b810a009c022800707160864a2c90a5048e092c273823504160cb4138867104e63c6c499896500d6092417b843d04f227d2124cf93145a4b4c124944284f30bdc7a3807121620f5c7b4406b93da289454b8c6700d509ce18d8a5284e31d848528235118e232c6648f931f5a29547db89f526163e02125c38b043208d4125867114aa289c5538a8f13de273478d83790879092e11a88c71992092c7c9837913e9092e11a88c719923e4c7d68a5513ea2a1403891b72209091e13b83cf151d08d61c581ff22aa289c52a8a7f151e27bc038910506f246da10cc20b0ec20cb44f88a2915260de4985827103fe2aec78986bf172a510c664882f054604e48e14045808a2a92107d2af193d01168358045010a525c078875f07e6011401380070346082c2238a5513de3c6c6e2876126ba231c5138d81154e319c7528e74835b4d7468341a3a406001a095c67117e901ae78d87611d4a1afc5ca8d7f105e3acc20791c30fa64862022c027010a001c4d68d8b008a06b41104045810a009c003841b078a090c4d6804500d6362c0d68027000e106c1e2824302fa04ac1e1872f16e20844ad6412b810a17540d18007135a111c8e686bd0dbe1b7455084331b6e04ac84641ad800e106c1c58c5d1ad101ae55e8f8316e10116003841b0369009e5558aa5008a0214003806b01be3a8c003804500d6037c3b08027016202140788235035a17d48528219146e)) (q (ReplayFast.packedGroup 6 0x116054800b000202140358fd5008a02d40aa80ef0172001c1c696011b2605ec0b789cb174e1c5425d865c816b0114054808500d63f5405a80d71b6e0dba06bc66b1942291c1638a98816b0634022c0a900d6000405a80f10cd6035c0768cc901e2021402281d8816b02a4042806b1faa000405a80d701da19ac6648a45069a2a5a076c6d50fda1ddc7de86af1efa213425d84b1139614fc3dc40d78daa035c4c540b58756000436a87ed015202140358fd5148228a4a098a5905ea481c9cb8d83218e24bc4998919130e268c05a84e70eee2aeca4c8f132b2902d617a8085152616f445080010bea03b4540406b80d6178c0c6806b8152002c00080070fda1b5403592c9016a03c43358d0719923eb46608a84816b001c41d87850036344c3878d5d096254b2035c0010daa1fb4003800b072e02a4078806b10761e1400d8d130e1e02d46ae84b102de4b144ed80ff008240a485e826480d703c433580010daa1fb405480850bea231c40887b30aa23dcc9a58cfd033a01ac7c940ed928e1c942de82f5074605e40a7857b0bb102a65558085015205340aa40a981da02a40c6814d800209cc077c66b01de341a054c0a9000202143f686d5258e4e0440888c507e61ed44e58f73097a06d47d88fd519ba2942079d4cd1c2902a6054866b0002091c82d88c701df3374ba940a98002091c0c6402782b603ca005caab004e0004003800b271e071c6118027000e03bc00591bd012226b4000938f038e06fc0318385010a02a40a68d07226a5d0a0a6d459192e2a4a054c7ed0daa4c5cb1a85530cb9002e04280270002002c7ea80a9029a29540adc007135a05ec0808c230c6218bc129825700822a8426b8d56829b02a404280ef00163f540a68027000207ec07996072ae6287c52c89e71406294440a8ca1214a17f42cd867102b61dc443840f3800e26b40bd80fb13962e9c8758fdb0c5e1bfca4240a9810a002c7ea814d015202e6b038db714b102a6077814d0152341c1e797428153021407781768017053404280ef004e0cb40008007088e082c77880f3035a139c96480a9037a002c57d8a25145e28b450f86c71992421c338866f06062eb478d91c2801702e417b800b03460de4858951f07ae0f641d3840f081a33148528f651d6606148438f3f159d068e4fb81a313e9002e17b8a99152e2bd4a8f800b1992103c206866f12522eb47cc91c28173297c5298a5d0eaa1b1c05c8bac837b2af46958abb14b21b1c6648b95081e1034b1141ad81e60004013814d1de2082c04280ef000e111c00f81bd039a06b4124951f137a077e6c0859b1d9e0d145118a51150a0bdc0d1c6c7210d03ce0008027029a082c04280ef065a001c0d192c90152077c10385bd1836578a054c785000e0e2c20d89ad02f6362c5f48c5d1b42099c05a81ef01e602a48a841a39de20cb4223801f037a07346838abd14522a4c55d8ca11c1a16f4363902f175a19d474d9546829b02140779459004e000437381a3029a09f41108fd52ae6287c52c89e7140601c43b78e610506139c14381d9103644742f08b3d197a11d475042878fda1ddc3578f7d09260674b52900c8507280c3b78a1f00e21b543c986e71166262c52888110bfa166c644911d02b657843f1427d829a001c964827d0f0a0a1a13ec7ed0daa308c32586492696070c2a884c12cf207ce3d9962f2746162c93085ca834702140779459004e0cb4003844703e63f540d182198cd608620f9c0010daa1fb4013800704fa1e147be870f038612ec25880b5023a04844d68be91c5245d40f9427d800e000401392c9010a03bc0bb866b1992504213cd0a7152503be000940901de0312138c5c91c2906b655e8a8115762e5446381392ba237c4b0a40ef81de00040d6827104e72f6c60d427184e206b433580ef004e0cb40428007088e1d7c65090a5086638445438cff17ea04b41584271835a19ac07780270002097e77888c6837b0e2c3698779168a21120d6c0ef031b02140aacf83258d03be01380ed800e0bcc12f90ec804f009c55540d79022341a013c001010a03b407780271872035c0038da717ee116c1e380911b3a308a013c0ef010a00040138c23038e2ffa013c00101de1b543f680ed004e19ac5cf88c7199233741f9881117be275c0c695cb0eee28ea013c0010fda02140769459004e39bc52089f1141e2a4ca0992070b7a4e5c2ec85db0926019c0378f73033a05543578a81203639ac68a849505960754593415594824c9455d8f1304262e546cc82cb08263dea077c08501da516401380011faa06b407780f102aa19c43378a3f1eaa289c52a89ef14162a3c17a83f3082201c41af8e6106a62c240ce8f7f1ebd03be0d6808501da5164013843301de51647378a41157a27c45078a9305ea42fc9038071272e3bbc73081bc835b009c0428fd50002001c3f681ad18462954125c6d5199a14ec33141ad80021b540768027010a3f540d1866b118e20444c58fbd17c20d347d641a3810a05dea2c89f114522a4c0388c9681db0004a0480ed010a30e406240ed804e00040428aa30ebe0fcc06286d50fda0e7400392c710221ed43d989cb1ee6502c25f853f1ad256c401e8176804f0004076820b00021b9c04280a1004e068c55181550cd619c43378a3f144e2aa44f78a8f1eaa104440a80712cc60d7c497891904fa) (ReplayFast.packedGroup 6 0x12e02d8007000201145a38e671186012c32e8123237a2e1c039806b01520134af340a9800e00040258045168e399c32e811d1742048c8de8e3280d70114000800717122d1c733804b0cba01cc348806b024648048de802b00b623bc8cb80c911560bbc7878f7680e7011402d800700022d1c733804b0cba230c5c38123237a2e243de87ed00e62c5406d889d25ba0674a30406b8e064b72025c05b000e0004022940929a2012c1c2806b162a021655495d325f501ae003804b070a2e246b4828f051a17944779197019222acb2a8f0f1eee513c194405b800e00040228b4717120e4402d94910061016e0038045072258d2025c0071712234c677404580020114035805b00962aaa02dc007138623bc21388ad1aa2238c5c89520809701ac02d804b009b0134554404b8002012c022405b8002011400389c300b60214aac88c3170e01ac0259390810b001c4778d4908423a32035c001000e01144e19559144e23bc73380c900d6109c6a8814108ce0e340bb9187151d01ae555800700020114aac919701921b4c035809d0856021204ec8ab1cce3ddc2e9956a810b00047338a27000e0114aac89c30192199c0258aa301421a642cc869b11de22ac03580850162111c471881120f6049454787251d26282c554867b0a11021633380a10da60e745518cdd14fe1a6c3bb815112d2119a035c00700020324022955911862e1c4e180a10da622ac8cb88ef0ef225a4baf8041028208a438984932cf9012eabf8006808b00040038a2711de230c025806b008a51cc15c8a5505ee558c3278045000e0004477806b009622b421388e32a4241ec5be4045808a01ac003800100962df445688ef084e238c2c58811144e230c87e94d117622e1c63e808515722a5462789f2810b0214309801d0f164a842658da906e9021655d8a97189e27d2035caab0002289c0228007009623bc213914b2b89012e00380010096398c0a18045199d012e0008a27008a02140258ac9142e2b440038eaf1711012e0258a27008a5712025c0850002001ca688d7900d63524564804b0d7e2b42042c001144e011403995c5155501ce45580070192465c4778e6710961b6c8c087a5298e0102022c0070002011402d868f0331016e0038b7d115a23bc21388e300b6420c00388ef0716109c5be88ad11c647240a0846680b7001c1c58b7d03ee328a025c001000e230ca689562808b2aac022805b00d60834000806b028651cc5138e6711862e1c025406b800201ac1d58007144e399c46180a1170e35e46a480e7154a28fca728b3d1e0e04a4553874d013901ae0008a271cce2ae45208a9301822aea02dc045075600040038a271cce230c7318b8700d61c04050805b1486041451e406b9156001c064919711de212c13786db1af246043bf80410b0e0a5c72e40458c9e000400394d1008a17545138e67154601ac2738d63154d01ae0008e67000e53445748b890f7a289c47785650baa2a0c10e8eb8808b000451380071cc6028473394d11546032433385d5008a139c0ca40458002001c7318aa30192199c9684011872605bc04380e480171dbc2cd8013186a1dc4249887316a25762000caaf010a001c000800b0022502402291bd271e2c2c03181bf038e4a740358649151e4b1c89a8f8280d720043a4818918450116000800b00220214022806b000e0e4c324910080d7001c1c9823d1b664114880873d064a1cac0168ed8808b002c003801101be0e4c0588001010a111c3c994090bea01146118c17038e124c19580630bc22a3a022c5f5007219ac96b8f3b1c221a6c600810d0586539474b40399526009e2de965680232aac008803900020214013815b292e000401c8027001602a4003402781e200441968045007200040428007088e01ac7ea802703f62944501859b1d6a02e452f8ca11c1a4294095406b808a02140788011007200040038447041601ac7788073118e232407a81cd03bd01ce003841b135a455407d817b0cbe2e9c61186490c56070caf8825711b101ae00387ed0daa02d49648c230c964d2c17293ff0aa230a459d81f280232aac0788045010a00447ea806b0072002c003844718462b9c13683ab15522a3c513867b25ae429470680b114162cf40628a3f214a481c04e8e7500e642a47308f7e818b3ad435091d51d2e0bd428040118072002c003800101520314105806b0072000400384470022035c61188031961035e72781cd0422046ca8f40118756011404285f5018a001c005839700d600e40009021151e308c3258649117e32c40e182e52d06197ca34900f04ae08dc00880ed145e2cf406b40ed9942383433383f311b1035e0e683c3148e2a1c7678acf05ea337443884f71b3219c46d78460818b00e40058001000e02a40428a2914820bd40228a9300d63e0c55e820b075600e400085f515021db47ca8e0d218e08d46118b3d04da32c455d8d1903c901ae555800100720114005808500d63f5405cca55016b1fb4003824b184501ae003839700d602a641d8c2280d709dc00387ed0bea5aec3bc821103d2166c0358c2303860b949ff95f3242901ae3a580110462521c27c4045818a00e600080850152011455f8a9b0cd616f40358ad70072097c85e9608807316f42fb866b1462292467882f525ae33e4777803880d702140228abf01522a6c2fb87930585))))) (q (q (q (q (ReplayFast.packedGroup 6 0x466477c8923032b432496c9416821b289c38c806b0baa111c06b819500e6043450581998fba370c3ed892b12f20b54493899b12ce2ccc3e381ab031a084c9b281d516123c043398570832b0cb42238a270e3201ac2ea80731b861f743ed892b124e259c4bc899b141606360d5969d05aa084c0f580051c261b147358644831323f43bd85b31f46408a0c2c3f31b69060e7558897006205c62d5804b82e2012a0bdc115268505be20590c70901036e06d804c82ab16cc3bd888e829b16f40a741418eae5652095d13500e2082208fc307166620bc5e18d2112c61b2c83081e681df365413186f3211503a646485fb1df60a8c438843b08fa1ca2072c0371df60eda06ec001110101ae552800100d64d9c556404d8716013206dc38b028101ae5478aa500d642841d583590256289c7df80dd009b013400f81f70bda109483c406b800201ac09585f510ca036c5658ab914562a0c6248c5714e2296c6e19693117222d43c9803307d61ef48c68acd093e48cc96b8f590586178432c8071135a3a5c1b08a4281b701ac09585f5144e03a473380330b7a0394077815501b61df4455884111e60bacb6988970afa2382072c0011516295ca6780e481d30004035812b0bea289c0aa814d01d22d84251811f15c22b4c56086bf246a217444f816e82ab055408f87671892299a0aac0011516295c53c87671e8a4c2c9b88f751d1e217444e86c3213a0dda0a6c06b025617d4513886500e6315c08f8e350ece31445468a512d2622d4161814c82572a3c552806b025642841d58a271f7e0bac57392f500d604ac1ac90a10756289c7df814100e605545618ad502861afcab14155825601ac51390a107563efc1ac814115462a9c3a78dc325ae5b2c3ee925d25c1050e185922082830afc36e81ce82572a3c55280012b1201ac51384e702862b9c074c86501d2399c01985bd01b751cc4508e670066055400085bd15a62b643a7904b0e8e1c9406d85d881d3111c0a090531b860554074812b0e9e2aec56a88b5218a4b5c7ac908f1daa01c40bcce930d4105566e19053113e0be417d8154828300045708ad315821d3c91a814102df4b5c21e41418e9e05020a1c06b15ce289c0a1807318ae414c0b780e991361b14074416f914229542de815b916a5a4c0a6c7bd107243a2074c6c31d1e03a20a1ca27113e0bdc17a82f905f6050c0a690531b86055683e85d8829b000453191551495050e51380d70283000444f889d155a4c2c45090531b86506a035c06b151d048e019969281a703ec6ec865880d72a940358a2701a603764078073154e1afc5b08dc301ba412c9b88a7e81a7289c091814100d6034c0394141ab023efc6298cb9238230745d9412ba6160372069c60f0b66034c6248a6b141623f40b98cb30d0e0aca091ca2700d6577c0398bd520b2047e98580dd1136227484a40dda0a6370cabd9477124503267d488ca81831bdc999827f2c9901ae54780010192289c03580c11072203c5568aa501a6282c659958881a71da40d5930b20a6370c86292b1124641f43a040c9954a03240398a2700d60374a9e88fd1a2e414c54880d326163a3c5058a7f03561dac89d8376821b0d84ade8a00820b19046ec40c980e6289c06080dd0162219410480c92a7903d6773914f09be326c59d90ec80d701acac040f1872e4c32077d66515224784baa8e4280d70eac0358fbe81cb1d9c42e40dd951e2a940008a27018227bc038958911fa577c41c8c970192464caa487bd220a29fa064c8fd10721b6c3bd82951e810306b4980728153249c89d8910813b5994a8a407380022ab2035c8fd05d60e2c02d85ec809b0bac3be8c36800f1dec47e82eb03ee0afc1c58cb300b61ce48e84001800e0002022c6b308d1001e47b806b015201cc0228001000e31e4072804d19ea230c5c38a3f14aa0bf4b5a9197019252ac2158b2d013901360038001187e0132049c5bd034d01360038073008a03b400080e518f2024c4328447009a2b345268a9f03062b6a026c0dd009a03bc3358b9f19e239140608f4281df2a4c55e8c4314b103b6a2c80df0be903960038c7911f2047a06eca41148e04bc5218a3d0cd616f46838e8f25ae20ac86489b108dd036e59e907c817350fc5a640b5941e290455e8ac317ce2aea022c045016a01140038c3d017101360268acc8173011405c809281af1da450540d3941606ac35240c58cde20ac46340b9808a01cc00380ff017235e401980dc81732abc55180a1008a01cc00380b9074631e40228865018a0b0c54c40c5875602a40038447116603045128a95141228f419e82f52cf61f2484640c18cd6231c4158e11173e16f489a91d51802187496b8cf9008e149c5864073800201cc00383850182001c47c8bcf185a58d42b0865c8183001c47c948b1e7101ce0008073016b30fc0034073800e000447c80d3016a01cc003800111f202e42138c3d174a03fc3c440b9a92e02a60038001187e01cc0548001000e02e405a8c3d05bd02e600382eb0722301a05ac093000102a6000800707160bac60380068127001c47c8bce80e7000463c800680d7001c61e800080b705b4212846a809b2ae4521938314b5012e89284688003001c00088c311de011402d804b1cc6270c61585970126193c3299473271e29541368b870436228417e83050606290c51e966913c9) (ReplayFast.packedGroup 6 0x8fc321824b057f191c018423d847a34cc168424d9b862b3c52282419fea356415f8922847f19ac3f286d5173e231c1f9881117bd010e51380732a7a010c513420f83c60932047cff91ab22cca021c07305d604343c1808f2a9e08fc45880a1041e12fc25b82d3155e010c1208647100d0b4e3c187e517de344c33e420f8142023c11f810d2a9e0bac3c18fc1155e09047f883f305a657bc36b86430085079645a8129063d010e17587831a265acc02181e515420f2c69a83c7201e083c13341e582262aec7c286f916c62af45408a410cea1b1c0f242e58c8e190c01842d3821a3134387423f955e0434047954f11621e0c25e8fc11f3a0bac120823f0dae367c55081c31cfa562c46542418142044c7c292c6847f1734454418f9fea248a047c447021a1e0c62b954f05aa023c05084bd1b3e070c73e82d3155d023e16f82d508360e2c1758783003e185c11f97190482063c319867d011e1c1425f84b7188e03dc1e4408f8f0617c47138807011e477c38742df88360e2c3c188851a2633ac33e952d0896477caae870f01ee12fc62342d58f061b543f28fc11a2633ac25f8c4701ee26b2169c32d119638448ea86f885a32e2c67986fb19090b36ba38dd0859700fc41e94b282e320e447e82eb0efa552444b81711bb1011647e902305d201120c1c8390db645343d981831bda11c2123c2471cb10b1e8648dfb125d0afe6e38cd8800300047ae42b98002186215ac00106a9030e00080c28567000415a40af800202ba158c0012e55065e00081968557000472042a1800259aa14ec00124a10a66000971a852f00049d6428f80024f02146c0011b550a1e00092908507000493d427f80023af213ec00114ad09de0008b7284e700042dc407f800201fa137c00129c109b600093ae84d300049e3425f800252a212bc00129e1094e000945084a300047254249800241d2123c0011c3908f60008ad8846f000447f42358002240a118c001149508a60008a32844b0004483421d800227ea10dc001153908560008adc84270004569421180022b02106c00115c1081e0008a8a83e7000433241eb80022b2a0f4c0011431079e3ee93608283249c77d82a313460502086c10d1549075e06983c6822719ac089410d800209a4000810d00665a520d5c00104d104360248aa7000206ac08681d7079a2b820ebc0010e9e1afc0f38a33145228843a8922f03ad079e0008aad0e9e1afc3a88dc326622a8c9178a6a835701cc0d58a27155e1d3c62b86bf0ea2043441f8aa31b864cc43388dc71196111c05091d483bf034c4d641d98cce172a0dec66b0b8618846b8869d0a56180410a41a58a76172a00bc601002d04360399367021a06940398033144e29ac6368aa8834b04340248a2700e606f44e080332cca2a9c35f8e67155229fc0d280f113dd06f601981bc821b012408680dc835b000495f410d80e601ac08681ab155e06b431d412d8e9e48d486286bf0ea207640968405228a2cc436841d98e9e075e8a29330835b1d3c35f9235218a1d440e88a6a821b2abc0d581ad021a01cc035863b0e9e1afc3a8882f03aa289c6e192e1024a19d49b28ddf11960fcc17588fd14aa28fc1c5822526a211aa0ead00120a21d3c35f882f218a4b847599142834b1d3c5c081a50e8e466c0ea830d117507565c6806d0b2106b68cf807283570124553410d955e00040248073035a289c440804900d60434a9e413191fa377c44788910b563c32086ca0b268e2a9c86286bf105e111c43287930baa06ac0988a7f227618ec0d590531b86248c59989a712ea14ac086900a826306ac7d390c520a61754273863b1b864cc449189270cea267c4cd88cb1bfe4154098862483a332dc8a28922839f142c01841ad80e601240d681bdacca51cc8468c51142906b6b328049146a28b451789ff25de510c463872f03b6075c99989c5116e2dac46483a70add0626304877b0b660624811828d112e2dbc0b6927c80932a940d680730092048c55541b5908223ccaa441ad99c201ca0d3d03d10e1063652a9155147d0126024911300e50126000818d144e01246868adc813b3b9cb1e4049831a0124513806b013a01ca0c1c183111d027662b8a55013a069c3238dd8834f20e436d86471c1d068e3de96650db620e43da87b303321dec6f68f33163106663da829511220aac17641958db620e43da877b0b6605544498251258106360248a2700e62aac62b88b50f7a599441c90e914a901265528aaf00e6289c024953c830737b43d9410fa58e02849c088c524d22142024c073144e012455582eb0efa043c96380a1270223145518113916a1ef4652410f98ae3144555877d05d623f45548a550db620e4ba3818280932a940248aae821b43148298dc3122e25444938c57035644ec00983f71c26473c78090c28093012445a807281af46640ca4049944e01ac2ea810d0092035c38c8c490fba1f6c6e18927133624ac4bc8967140a06341b08198809300040868a2715ba4d1450c949514f2153c1d181130092000453c91e9021e49ea089c0250a9a151c37b91cb11361b1436190c30c4655c44a7410f800222bc53c8a19268a1ef413687cb23d2451c0e88ad907e6074c71786db1072459c8e283a0809346640d183e30dd632bc18c86f70092043c089889f05f24a3c228861f08e6100c3398b0c8347)) (q (ReplayFast.packedGroup 6 0x1cc18b88112bfe566a18dcbdb0eea33ac79b84df1bc9073e40381ce82d723f468b860b17b61dd40108ee9204633ac954816a81e71dd40794319821a011418c804281e72f6c079431996de0c5e47e877520463ba4285430f80e2177493b8cc4808b011411f43058a9a0f9c8c642d1860a0cb4168430594ce281451c8a750eb634ca179c1d1161215342a3894d2a0506163ae89e0808b0114557413189ea004c0ed8ffb0e51011651382d501aa010c432818500e604c4022880f038709345474045821a3a0c22383a305ee107c3f28044826303540c2807305aa010c0e18aa7026202c4169c0730477203c432880a8387061416a8043021a070c086844707460bdc36a8ddf03935d1c81141c385a619445e088070062070c11d4131a68204340e488fd10ca0bcc36a81311bbe0c143f2874b1c9a0b2c12689ad058229f45048a3d111a0da44f643059bbe23f4020912505c6012c403947a85e7111c1d18a8f060a325a0e4c865151e03c42de9341047906160398043021a0b540c28043083e0434741816d0f0223f445a87bd08d24e2c17491851b2a36f40e484b10e2d061655387810262111c1d182f311fa4b541758cb3100e20440c288c8861b0f741ef918c861722d445c83df1f764f6216ed3d91169095612a820c849722bc9ea40d5821a092c3ba86d300860b5418682dd0cfe040406a83170b9618ec18740d5820219fc01e810d061616cc31e86411e82201cae08b3b0b960c6400e819501aa150218cc77505ce070c8fd8d450e2d0c5e3ba88a516761724618831683eb07d4b87430d86161dd4369863b05ba00ec33f8101061a0c5c2e5830f8c820c3a18bd033062d0c36080867f007a1dd42d9860f11ba1904403863d1e820f1c217828523f615042e592a916750b763ba8b6f061a01043208f41100e0b7444886b111250c363ba86d30b560c3218bc6d3114a2cec4e981fd1d950c3e2a88b36861b4aac7a0430b8616107c8b5430b91fa1dd45b78641100e223c44885b1273d0bee25d84b1135a554c07d96451541092e557824b144d0b4653382d114e9092e125953d00e5092e553810d00860b5412582fb07460c2a125c7e504963d02168c75b0d8e20bc16842fb8f060a7e320880711310a763f286d52ce23f02130c75d0eb6281a12fd54f00e5095662b8a6482631f94098418d84122892095c8390331010e021823e81d70d849b28b98809b37a445a4043954601cc22380430e3221940c6804d15ce044c54f812b146901360868043009a03ac041818d15ce095454f8a3515b62e1c2ed88b9116a1f3418782810d9a228212aca271552043412a8241147d09563ba86d3115e106c4d683c502025d645b783510082040c26e8aa0831b01340868043010603ac45a87bd01f9044e33588c71c224b5c7ac8c41124a3eca075c04d2a9e523a041d42d13963cd2026c043009a2abc0868ae705d61dd408980832ab60e8c554818d0482289a041c8390fca43a412a8f34809b0bac08680430eea1b4c7408bdb188e500402680a101d628d45268c5714ca22d43de8ceb1a26020c22f80f707e634bcaae40eb821a1dd408986468167111c19681df0b7a2ce2021c0b300860f3410640439546010c14e80b381d6010c08686e710ca111c0598ad5153e08345618a351436542cace875d1b8622d445c828129d20bec56d8d59171a50ec6f48b331e0a3c244ba902c816702cc551424d8b7a08f665e82088167010c0758fd50166111c086824d04be08a410981e924ba1d7411e875d0bee497422388650f261b543f2829f058608c417a81dd2a824d9484d923d07e624bc5848919125209844b989a5129220447fb8fef118e1ca4aca8f7f09d640341a5424d808603ac7ea80b3088e04343738865116a093451388b9050217dc3738dc305f62a9c185c44705e50c160388bb506074c144f0424d8bee22e445a82811eb24b5c7ea8a032c82287c3ae93051b8646342a692330bb2178444d8071062e457474b40b3888e2194512821b15262a5c5298a090eba370c982925d15322b9c1268a3d111a27249b28ec5247a24bc49184ff12a6085c45a923301660582126c447065a08640ef40eb80860434373824d15aa2a7c1068ac3146a567462b8c4914ca29ec6e1827f11720a04a7482fb01d62b6a17dc8650f2646342a5854d0d32176433385bb0b7a0be2126caa30086093414ecae7053a01cc08686e710ca22d496b88b91eb20a04a9e8a2d144245148ff92e7125e463449d854d246617642f0815f24350a7614e8a24849b2a8c0218ae705aa2a3c1d182eb088e04343c186e710ca0bec181807302260934513430395ce21943c987e50586034c65286671f922cec17c42fb80860b545478ae70746111c432832d08360a7c03988b511723d641408a27154e2aa41f682d11ab253fc014875b02a226da14fc8650f260b0c0ef426181a6590c3da87b3229e098429d8dc0849b22d445c82810bee3d6496b8dc329d2093417d86c7104a2e2c5c68241031e2fd42df89a7053e31ba17dc5f7231a291c2a69233139217840388e9685f3034c2e5853b20e10b5652a8a2718ae01ca169c2d511620b4a0c7cdc31ab2063a120cdc30481010e021823f94d62f9403941d7846a58ac40888c7119219ac1f981d680872abc0218fd5154604342238a55047e0bde55382f394164c14554423f8fca) (ReplayFast.packedGroup 6 0x46c5998bf513420a8caca401580e60054058800f088e010c73f80171186399c51380eb15762afc6958a41141e52648018ec505ea550462b8dc31dda24ac01483391326269409a8991082e1ca401b8daf1fae134c079c4ed10e103ae5538447002a010c0588017144e022473388c31cfe01ae45a88b920061f641f683db014224ac0148b33132626945e494e50eaa28fc50582f503ba55040949595082e36bc3ab4017801e3f54557801714523c4c55d8abf1a5629045079499118e2e5476284111b861ca4801904c802f003c00b8f9315f628b450e8a3113fe231c5ca81dd0ce219bc20889331612268c7e68f2f00d65654599859b267222e200bc01701ab03545228a13240e370c7628dc701c7429406dd003166903563aa881b172a231c338866f1b864304797806b02823e92035c66f0ce2206c3008695242e36044998bf503ba268caca40179cfe003c5688a49142e1d7417a81dd2a823b146e18413082234844998e97161213fc48f8b33042e005c19d4043802a010caad8427071a065c93292831b2a080a021caa3155e289c0508dc3002a02248608aa7214a1d5440d8cc91e5e19c45058fa500523ad40ed89a50b36565200ac07315460b541d1806b144e399c02183ab021a1b9c10580b1001e02240508dc3116a446c45c8c4529ca1f5c0148917124e26744d78951123e00540598a8f20860734aaf8a7e816716f489a94e90bb2430c7b6852a8113003c555406b80860eac086820b001e111c557806b051e08a41088213042a02cc1188755172a081c17a84130822231c3c2801b0cde42ac5848d811b322a3c34a8b3d210e1b24486406b944e111c021800f046e2abc1cb820b00d63c4c55d8abf1a5629045ca841107e6370c8608083156239e2041cb331b62069a035c4470162010c55783ab00d6370c45a8083147e1f5c96b90c1240e3e92041c3ab11720fac7ac92d7116a370c08686e7001e2b44524824113923c948c6406b821a082c223800f0be617dc3008a8f228207345428a8910362e5446386951b01010e1cb800f0086289c45684272492097c0cb8c712776385ca9691c900821b8447485390f661ef4041936b00d5020e370867d048d010e5138aa300e6553c05083a30106010c0078aaf065a082c22380d5039a0224a5d82a723a9035605084e720862a3c0a1800f15562a9c45c9087062a498a059c213001e08543aa8211155e0a1c1468d810565020e00780dc8087003c021945700e5010e086800f155e082c22386d500e6553c04181cd011220440214089a976231c5558a7f02362a8a041c00f2a9e0284a5d83a30daa0cb422384e71b862a8c0218aab23aa2044860900305462ccc4d08aa71eb21d54aca4043916a1ef472689ac801f010c850800f00860eac74292c901b5003e02190a1001e010c1d588f3144e3efc17592ec801f289c00780431f7e560407888fd05d60eac1ac82b508361192007ca2700860de44f7808300863efc85083ab10ca022400780d50166097c20d8a8f154601cc0508aa7049a0f1445c8243062a176c2f08aa914fe373444d85bf093e063c3d3925d1be903560218359075642847df8083001e0224308825f0fca1b543c182eb083637bc6ef80a502d241e4071821f0e2102ce56a8ac3153e2e1c0598ada801f01cc0218fbf07560b6c85091c103de020c41d800f04ce554caa740b382862e32007cfbf0f0602240508865001e083454f80d504a9003e3f286d51f7e1e0c17592890036470441d8089014203ac10882130436003c1d180b2801f086c3c981ef10ca3d9c161800e81d73efc0448fbf0f060284432954f151e035612682fb1f81003e8bb8e29006214f4a96800e81130b7c12f408380863efc1bc90a1075601ac044808313dd02265578b6100e60224552966528e60c4a044cc570142111c1968a5503be086455140838f0e0222022d0011b8a4cc2021c23f00e6020c0218e63008a010c51380d5154e399c07f937700662aa206ac083008a010c51380331cce04343fd80d5155203ac553902b04c229fc51f89ef141637c417a882903ba2e3483780131dde34542e28fa9033e2c32075c083021a010c77495691a3a05cc47992cf08d10356041810d0086289caa7878308423a0c7f490cc810701cc04188650086399c51380ff014208f4547408380e6010c51380831262553a041c10d0086399c0198a271552011422388c30106553c06a8c4d0f0610844798b75219a22246a140d5aa9e0e8c55380a104c22a8c6ac911b1b862ccc51f8a0b131e0bd44148129082e2d32041ca272a9e2a9c08680431cce00cc5138aa9014201143638083147e370c17a8aa314161d74a1d81dd19861c9c2ba81e481073e742108781116a1ef48668ceb1b7901160398043144e00cc0cb954e808708fc55780f301aa070c0c680d501e60114021810d01e2020c03980b110ca092c1048a25153228f46e180eb0099092e07f880f147e2aa46298667144e0bd43cc88a0831b03cc06a818d038703fc51389ef197a2a3a0c6c2d5008a03cc08680d5008602c41258865101e01cc0e1818c84971dd436985b30c1e23740b580a5085e57220b5cb6f0495048645787750da62dbc125887f0206185402084dd0b0e4f4435d888f0242201a079c23f008a043402188fd063205b40b580f3062e3a0c20f8e86862f0434021804501e6))) (q (q (ReplayFast.packedGroup 6 0x1240078bdb03f609c40448077a05643044f78a3f14fe282c17a90bf240e370c03b406da1ce2c244648efb032101ae5138aaf017a0224036806a817b289c557808900da00dc51f80bd001e481c9b2801500921b4c04d867b02fa439c81e8b0910d6158c3de80c3199a3d0205ec00f2a3501b600780370136546c0b98d92806f289c5578037002a003c036809f00d62aaa036c0150092026c04492c9017a18ec03640bd802a026c024808904161a4c22384e717b6577c8608a8f02fa400c6e189551fd60594b8689ee806f289c55780150092026c0b980bd011200dc035c0cb147d00de04480150092026c0b981b9017a082c223800f18ae0394860817d1b8601ac80183bf12ea0b5c0749365240e00da074d575216e291a072ca510eda039205ec7790da622bc0fb81a920f25cf45f4804080ef004c6a590e716124054463406da682430404d8693088e082c03b876d147627ac53e8b2905ea01b40be900312aa3fac0b280bc80ef082c2238a8f02fa370c0749365240e01da074cdc312aa05944dd8c5713ca01c405b80c7031a04dc5db867681cb28dc9b292071b8601da06dcc050069032e9cb817d240e4d9458440c98cea0322063c95502ca231c46580b7026a439a05dd55f132e2674497872d005102ce6e490ae813701cc00a809b144e031c05d83ab016638dc06d40b387560124733800f17b6516462b8aab016609e44f840bb818e026c51380150176032c7df91550569032e0508e670092315c04480cb14b227c415590a71526146c6df40bb8136109c513801501d20284063809b144e399c007801500922f6c05d8c57016605da063c09b144e005406380e50756028406d40e5802a026c513842701ca03a69018fbe81cb005404d80a1018e289c06dc00f15562a8c065ce6718ae012445a87bd0166311419b8aa8818f026c5138e67001e005406383ab00922f6c0508c57017602cc55140c78136289c733800f002a4e947df804917b61ddc0508c57017602cc52c945505562f4c01e826a8167370c88d88b511723114a7287d70052248c4d7894b01662a3a05dc24d1535026e513801501360eac7df809fa2aa553a04dca2701362a8c0078aaf01762aaa04dcaa3018e00540078aaf0092028462b809f003a0cb42238219019607ec55589ef23da026c287921681971b4c5ed87772a9e184c17d8fc6818f2abc0638aa3011202ee05d8a3e818f2a8c0078015046e01240638c5714aa003c0508089071a08dc20d846702a2143c35040c7871a22bc3bb954f08362f445e98e892a5a119c25880cb018e2c5c7e240bba40e4d9404dd0c11b86038a041d39701b501de860817d200600de8738082802b01cc5538a27006e0eac00a954f00ee2abc87e819680ef00dc1d5954f01d60de47df8089002a01dc4f7832d294231145548a7f2092206c1d18755088e231c464902f0cea2fd47ad87bd0a2603a48118a8e80ef003c1374037944e00dc553404384b63d0201bd55b021a1b9c044801501d6026c09c90c10eaa400c6e18b33131e249c2238693074602ec5578a3f05ea36647768f01171a046c55491c9024a010c0ee87590e52105c01b8daf1fae03cc0724043924e244417a8917128224ac4b08b33131e25140d8804317464ac47ee80772072105a09cc0eb002a556c22386930112043437383a301762044409811b955e2aa447a84212c49026e2238693021a1b9c1d180bb01362aba072cb09058a0eda05dcdc30eaa400c8608c4510362e549cb88c702722ccc491892b124e263c584894b134e258490381e105460394780843b0362227436480ba81d7399c55780892ab60e8c00a8693088e03aa021c2f516661d5408d804281d72e543aa881b118e04e486090031b86063420884991a4a03aa0c6c14302fb43048018dc31665050e09c898f137643ec20a40e58eaa206c5ca88c70cea105490b81db01ca3f5c276872881d71d5440d9207010503563049140813743f4155406b872e445a032c5f313f23de430391411511010e495892712c2019200bc8ad17de065a00ac073002a003c223804319ca005c0358a2915762afc6958a41141e52644f882f518ae3b14aa08dc30672026c04c89911986366436489112006249a035ca27154e111c00a8043002e035473388c30112339403540d581122abc7ea80d4802f00540218ce5021a1b9c007820b002e399c51380eb15762afc6958a4113e2400c17a8eed1b86430449589271666258408d806583620194488411b83c6366419c809b27f903ae00b8a271cce082c00a804319ca043437380891c42315c6e190c1116a3114a7287d7125600a448b8927166625844d78951154e28fc3aa8bc905ea36647768f01036202ee29590c3063900664148df103c9005e1058015008633940078447155e005c7c98afb145228b450e969f13c628c44638b9508261044337892f1266246c4d1811b1b020064aca8697066602ea00bcaaf0416111c5518c571b8602248608aa70eaa206c5ca80171e5e10440414043802a010c0758221021a22b4733800f1556311455481c3028305f45f740eb8086289c00a954f115a409488c8bcc8087289c55780431faa02245518447065a2a9c3aa881b172a231c338866f2182370c797814117e9010e1058aaf01122a8c00794bb2182111c62b832d1b862a9c00bd0a50eaa206c6648f2f0ce2) (ReplayFast.packedGroup 6 0x3c022807d1a4647da0f1c00f072a16cc3c3860f1972006c28f847f2736408c613404580e601149ac41e19fc2294a0efd32d03bb203c40541919b1e003a022c04503221d745534191801e06446768a0a82ef003c0bb80de838716f467c8ff91fa101160228aa6836308244f64045801e06c40c88ced006e00cc0e18a5520022aa4abe8a0b147e077402241c3801e23cc6768033070a22b421392752e3a074c71c8e0b10224ad20d8c00f006e00cc0e1948b15521b1c0d841c3801e0e4c0588191006e070c06f918f006e00cc4328e670bea077c2fa8209153228f45498a7d05fa400400c41df8412294a0e1c00f072633b4733927514da05dc1bd95dd040615649e68ef30385076e996800e836300dc89e8e6701fe088a0c8c123006f00dc039408faa82407499a889d113e0bfc1808331106246642304037a6b200dc0394045811e5a2ca448bac806f2abc0228037027329549c98aaa826f00bc811404594aa04dc09c81370c82003c022819f026d063600781c51da104de01b8a55088e0284a5d840b147e04dc963810d1e2504de0078037046e295402281350a0e027c83b8190813f2a9c5558c45246e2af201bc00f14aa0114373886519da027c0c781b101fe06340ed880f006e57fc09b9001116a22e42ec83dd0a9a4634415814283b7011452a809f031e063447e95ff102222d43de938a831b003c0c78ced070a06e40e793530319073eb1a800e8387018c0decc97151d063600785070dce06342a188650f2622e418688b48373003c69e838519da1e040bb801d037200b491393a109624fcc26b85188373003c6768177003a1e0469e88fd100e141c9c58d0109760b8c28c8fc10b1106c602281a9116257fc4088651001e23f40d884bf039e1c2c19485e72a1d06c6007880711fa2bfc0d893110be2408c35690348363003c4038aff115106a600783851ce61934283418f8142111c0868aa2813f011452a809f031e1a4c04481a78c82069a0c7c00f008a33b49a9818f022a582c553875d0e3649cc500418f801e33b49a9874b02ca12f4b058aa71f821d74b33409f94aa063c04f81398d26022205ac00f096e1c2cafa409f801e063c458804514aa582c4088aa7104a027c55486d50fca1ecc3da853511522cec2e491a504b202d204fc00f031e2a9c458804519da29543c080df013e1b543f2871123ae51040df8b3b0271063e0078045031e19040cf41a7801e067e31e8506831f003c1c2804519da29540c786fd031a1f94938811b00564c5c8de853d0101046e007811b0a0d064608d855d2349063e007804502ca33b408a8a55053a0636554830b154d05f6007838524e2168c00888070a0e1c3c25a93f8822b1e040bb8613003a16bc0078177003a1e041c28507271e489c36b84b10a3e4a0408a870e82ef003c1c287810b46372a0b2c00f070a39cc321850682a30ea450b414387ba248c8c68d6125c504e600786d50fca3f048a48711096207cc0df808101f2557209bca971e8656fa09ac00f070a00aca2583a50a09046e01786d520ee14d498b40b58aa22d3c260409f9f7602d48008dc524ba2c244a6896b011e587404f4115910e3f4a086c06b11c903a6676800e813f597c5008fab05fa102c93983c104ea083a03bc81b240901160398aaf00ee534c55380770e9e1afc41f875114aa07540228a6b15460f541fd93df0d6901de0398aa5155e2a9c0758aa700ee03a4223809f0d26026a04fc74f0d7e1d4404f80f3808a2a8a03bcaa700ee03ae0ea8a5480ef01dc34980e901372954044c0e5147d01de00780e9088e026c1c88089154e582c82885c911621d3c4128077008a2af2074caa5154e2abc52a80dd001e1d3c35f8751008a2a8c0ea88b52cca0e1447e846c81cb102c17e8cf121362edc67140cb801e23f4b32839108d9032603588b925d6325a063c5ff0b7a325ca6180672cd102f60078d3d11fa0e1402d87bd2cca377c44a40b7916a296452782272c363f9a04fc06b056229745298a5914b6089c432883f116a497445c8c510fbe4b5c497409ba68e027c04d8ad5149a2acc50d8c5b0d7e0bf486290011f6a330c5a68b332911026e9a3809b158a28447648a42813741440558abb148a1e6c86290011b8a0bf404d40aba0a201145078ec91481027e00782b114ba28dc5328a0314b2296c43289c91f6a43146e3925d25c224bc4d888b907d2045408b8a4f2916279c3028365221101de03b800e813719bc84d8b34811301ac1588a4f14ba28dc5328a5914b6219435f874f218a1d444178dc725c2042c45c969318a204540888dd9011219ac0de868a8113003c1c8918306463b1c29a8e2880ef460c454407194e629c45278a7b14de1d3c036d051008901ae184800e80934b6c041400f80e6289c624800f14d5005655e87c1157d003e007809b1cc60052007c073144e003c1d58fbf013e005201bc40f2285003e5578a2700d600540248071001e2f6c0e1400f80e200dc035800f2056370c55580ab2006430459989ef141629fc00980c900d901c600a809b0d2600dc0358447017a022405b95df001e01244f78a3f141619ec54782f526ca481c6e1807702fa01c41af90030eee2c240638f09061e1ef42b440b78112026c3498447065a577c0078cff13de2a3c0be80711b8625540638165028602dc464813721cd02f60358037002a)) (q (ReplayFast.packedGroup 6 0x84600382108297003c1c288af1dce4fcc4a194e7283a44640fe80411676029c0a58310844722bc16c4221801e000c06f8393115e1adc70b81ff0442088cb49422d94aa2a7c9c98a9a8447003c3bb86af252e1c42110c03f000622bc00393ef26ea3b9c108caab116a4a9c3e8939315990796a45800e83c3078467d41cb9e82062600786d32de9001e003935880b7003c2d9877b0c123e5c02d9597204646a499591fa80b7003c36d81f1036e066c12c902280ab003c0fb83870681001e02d80031cc6003c001805b000e037c47e81892bbe0154626800f0ef61b4cb7a88fd03124e2c67d881109263d0407f95ff0bb22a7a02ac00300b60154b4941558ef62dbc89b8d8504920b8c17480310082157c58b4121801e32cc79196a880ab23f441c8c4d02a9001e02d8003000e003c47e818900a60e14369812122924de2003c8fd000e0624007877b070a3a2402988af00aa0c8c4a18f4b1279016e007800300b600cc0e588b50f7a055cb3241b580661ef4b3281b5270d072e035800300b6053604b88b4815f210460f405b801e000c3bd805b029a131445a8a550f7a053c36986832dea45240578031155e29ac554810b176e0f546f48a3f27be0b1a0a7c8b50f7a295426282350006237c41c8891058239dc535414d801e016c11a80030ef622bc45a87bd029a237c36983a519f65bd4b898aaf09f657dc4088102829b1dec36d88391cf621fc4488e2305d9035600788af0ef61b6c41c8e7b1cda3c5c43f81fd09b24fb433e95970a0613ec2f8405b801e000c02d80d501be29544f780a319da02bc51f82fd155e2aa4b0590bf2192381a057c77b107250b479a87e51f8205d48ba8c9309f602ba06ac0d52592045206ac0bb2d250336116800e8177003c3bd83851d1222bc36d8f17109205ac26c80a71285016e0018bdb00b602ce52a80a3955e2a8c5528a3f1c6641446e290c52002102c84d8b330e65016e00780530ef60e1474488af17b608b4698938f1092072c1458fd280a7003c35b8cb48007000c039404580d622e445a82810b7a293c6f391450bb6245c0148941135e302403a403781b20902001c00326b10066599922a8007003c05d80a3008a00dc73388c301aa000c9a08aab170e2a3c64b8c450bb222d403184930f7a50f43c78d2d1551000e00780d501761b9c0518019008a00dc73388c309ce016c05980530daa2e1caef80cd1ffe2a3c2ed90031172400445a85d900c600a449387bd00060ca44ce8e29049a14840a683ad22f9033622381e480a702cc01b80450032028c05d80d500b6399cab290031ffe03342de9001188a249c4fb8acf148e0bf4029814e819b003c51e8ced0199016e00788f5070a109c93a8bd9026a0ab419185071896016c0e2855909764bfc01f82bb09ca1a9c47340d5801e00dc00c88f50176028c02288c3072605cc06a880f170e2a3c2ed8063287a4d7a0f2c23f02831f6445a40e7947a0bf407340d5801e402406f40a3a6b202ec00c80450146003ca2b80e90f1e194495140a3801e00dc02280190176028c06f80d50c1200740a0874b139d050601b80190176050402280d5014602120a0c00f097a305c81140bba22602ce0228aaa8147003c47a8385084e0ab4232401980e64d640518045006e399c0a0801901662aec55f8a5913e22a045498fff0b7a318c68585950d963f42059c045028200dc7338019116a028c71b82110dce111c45c8227050208fc800823d29ca400c599822103c90066551800f0baa028c0a08e37008a073410886e7006e399c45a88b90f7a0a04125801929ca1f5c074878f01664a8c085822314a902ce45a87d7188a38dc52f8d65142a2a1c7678e5720020bf400980b3025202ec27b4019808a08440a080371cce073445a87bd1172092c14080a31c6e1b9c5688a61151229244fc900105fa00648c680e90a96153461a8a168497003c1d2938f237a1e3c0df8ceb2b2d050600782110146011401b8e670282516445a824b15762afc52c89f115263ffc80387d70f8216f46318c97134e249c0318c09237a5b540a7424b801e139c37384471cce22e41408ced047e4004113823d200e1f5c4cf8b33124e266c1268755049509365228a9705fa16f42ec8f6d0951092ea728bc92b2a22342de85d9209e56ec254423d95a22a6c52485bd0bb20bf45c69072844f089c73341419546011410880370282003c01b8e67008a22d445c87bd05023e7c0508a5520022aac3eb94e504472ccc0f2ca3f287e55f20a0c8ad116a050406140a380e6028c9ac40b9801e022c3068fcf240219f2051c21103ca02c402280371cce111c111878f047a17d445a87bd0146090480187d9047e02e46c38a930daa16f45a440b9a002539405c859b19ba091e350866d1d2502e65428a3b140e0bf459980b88483082454d423f94c2294c80180c88147003c45a87bd072649c445680a317b108f60078045044607943c783930422003c93888b50f7a33ac4044229801e0e4c938867d115a168c4544223801e0e4c01b8e6701be02841118227801e2a3c8f191bc8447463c0074203801e037c45692751c2e22d43de96652506472463e820304d21b8c8dd41e5801e011401b8e67072a079411091f7038a528c19385f5116a1ef438a81e1892607847f09582844303a4108c0450355083eada8abe83df2a0c6708a8883cb) (ReplayFast.packedGroup 6 0x20c3de800b009e1a4c006809b2a2d003600790ed1676003461491a4809f003c3c980a300061ef434180070252002c55780f5098a033c261804f2b56371c873904714d503d624380f4825322d400180070146020c094880f00161ef40f04129916a003c051800700061dd40c4800b0da61ef434180e59e8202b611a8c330ec5020e00580ad0106126a044c00f074a528c00f919519cd020e0058793010602b443a808914aa4e4ca5840d9801e1de40e293732545020e00780ad0112002c05180030f7a1a0c06c84c52a2e033c02788cb11921f64903867510d24e4c0058a4f215a020a06cc00f015a028c00187bd0d060224005932d11720a04b13826d172e02d60059393149e280c96d82cf20be466404140ad916a003c00180a31d021dd40c4800700161ef43419023046a1d8a044c0ad0112002c24d40ad8b92002c051800321da1314a8b80ad0c8e41da056c00f0006172405190ed00161b4c00386830c863b9c13084b71192137c40887b502ea1d0c3858cd48113000c12a80a28017002c05a80ad0146001c00180892af222d4007806b1cce1ef404b82652a2655d406c868305fa22e414083df03861f045438a151532401c49385bd192e3d7c4d3893f11421764604819d092a04a2044cc4d016a02b4223800701ca022411688b9116a0a0409c818b0f261f04aba80d90387070c120418b801e01ac00380a300061a0c80088b511720a042de80cf0fae401c9c989a7124e286c5468a4d127e17ec68582fd192e3d7c24a859518120674094c129122104e66f3823e8253062c164408981ca022400540e5800e02b400180b5002a02cc45a80ad0185036606c87c129b50056007822d155e46f40318c9701b24e4c6f3400b80d6003c05a80ad088e000c05186d3000e17d40728e67116a22e43de809705021a0c11f83df00d20054132957505fa04a409c81c3188a53945438a1500162a620e1ca8915ae070c54d4139806e3114767817880d301a400740e5989a22d409c80ad155e028c37380e5048a393c132951311723714800866f200a050a072c0ad000e02d42fa8139088e092c5578793019e29540038f1b05123f8c0728a408273001c0568003088e02d42fa824b116a02cc06140b5849a000c73180ad027202d2126cc4d049a22d2132c7d70f9a2b5a126c06b001e000c05186d3000e02b45b6824d012e030c03dc07b10961ed40ba842c849b02d4056844701f102d605680a3000622d43de80c3001e1724321824d04c202d45af92010e6a0234607873084c3003c60b82be849b003c3698647175506d653e8773141102be50d8773151902b600780030146001c3ba80ad1b72093407487750da622ac4798835015e06d2126c8b50006001c051824d0eea02b436987bd0e1e124c407825981fe59f2126c8b5015a000c00380a3049a1dd422386d30f7a1c3c24981cb04b222e41ef825f155228fc557960b1bd2102c76182fd0f2e252c1dc425f801e1dd46dc904082fb03a401087750c2205f212cc0070bea294c52f8d590f9e08020e5c7750395080603592bb117106d6100803b18d210a43c840ad801e028c0018e810eea0624018808d237a02b40da88b4815b000c0518c4d001e3a043ba81890062023490091bd16da4b2c007877519d619f40c48e810062023408e955d015a00f401d831b102257fc55742559d021dd40c482be849b1dd40c48839285a3cd47e08f6722ea518c3a1423d9d8e003a110d665116e357c11083d514ce29c49668a688443296c360829a81475a4c0519358834702849c092c715460a9c089922f1eb231020a6cde714a2294c6a68a5a8147028c89440f98142092a067c0030e322b7c07c8a60814731340518007019e203c07f8a8f14fe329c55240cf8346000c06788650f2605320d1c0030346028400180cf10ca111c05187191546044c55741a3801e0e14739883911fa522c69e8223180640d48de82650062565c29987b6820b2a7c0898a928147041405191f682df110400740a3989a399c08280030166028a07cc0f91491053e00786431d8d0416001816f029e068c082800f000605bc0a781a310721b6c3da914f2cba08847a0825915f20c8a110c0031072001c07a41a39cce061e11a81a31169053e0b780031cce001c73d877d029e041441c877d0db61ecc3da8bfb19523d9c17382950d6247ea0b7cc4d0006219473387930166053655780030e32295407c8a3e829720e465d40f985fa05ba059c00f070a052c77381fe800f001c9ac404f84ee56ca003c00f0166000c003804f0eee33b407c85a128ad03e6035814c8167001c8944081801e0e140c38322809f31340038003044202cc02795df010208b42de96930bb2124c3574081801e02cc1108003047a093436987770d5e1c4425d84b1038e06fc0188b3b010203e4aae8e55015a00f46a285ca849b001c051c089014508f60078003070a08f40599692809f02cc11080070006013c00788af070a088c33e8d311151092e557810d14b24e4c55f40b38166001c09cc139155d08469c98a548167003c10880030db6088400380b30eee33b435787110fe212ec25881bf00622cec07c80812aba02b40a4813d007619049e9823708d102ce10880b301131a4c52a8089155d07060e080948493003c6178b3a8147028c03f4211801e000c11083850296084411ec4cd0d5d)))) (q (q (q (ReplayFast.packedGroup 6 0x29e28e88832a950296a10800e8113003c0748d7b2d25017642185a71125014e118836d043900f600781f11dad004625a8cfa800f000c003835900024d54007877d00aa07dc9f293e3202e4a2c0a493b50d6e4c02003c00100060d6400386d30eea06240e784af0061001e003800100060d6400880a500a6088c00e806d025200f4044823b029a0e0482880c7141100f600788af0176055401e842512864e8405384ad09b24582029c00700020044058805305a6032a008caaf000202940018359000e004408a817d00f6097c70a8e8b001e49c44578b9d00ba120c24492ff19f6040c09e887710f211aa008c0730002029405084470006004403d810d01135a4c62680b28023003c0038001014a0284223886500060d6405880530d6e07fc30880211522210c00880cd016a232c552808916764894ba78e5f155102260078667014a014c010861103fe210c35b80e12e9e0224b4940e1801e199c00881ff0d6e03ac070952d254a14dc2e540eb801e199c94e84dd0a5a07ca05ac00f00060d640ff86b7115e0fcca738b9d03fa54b459d80b4819b0824060c10d152502d626e85630a6e1244264854314aa358445c40a58efa0332003c00100060d640ed800680db07a41c0821c8003000403680718456000a036c00100064d54039800100e2003c052820b00da0004432800306b202c4608819116c22a9c0ee8aaf101e02d4552806b23fe1afc8628a5507f60f545f88a7f151e1ad48a284a3026603041dd40b5816a299a05bca690bfe27a205ac06b149e29c453486bf17064454828900126c64cc455a8eb3000a0604465813307790296000806d001e496c038d1dd000501b6000806d00e1026e3d987b5033214d429d86e5286101c69aa800280db01cc000800306b201b403881912a5e1d3ca694071801e0004a9795172bee01c441294d317da2aa2038c8b50d7e1f743ed9235105e03cc05b406d801e000400183a503b6476c038400180e6003c4328003016a026c00081391cdd000604d80b510ca000c052800101ea0772000c001016a000c051809b00da06a409480eb154d029600180b50002028c00e809b00da21941ac81b9014a577c0d88381142628440ea8a02814b003c69e8609204619349d0938f237a4fcc0dd85ef16ee565a000c00f013602c4a45823b013601b405a8aaf02ee05cc47e8c0d0cce000c45a800f2916000447e835902e6441c3de8297014a154c85988c6814b003ca45800127420ae48c893f3010e40a4b2e832a813702d4036800306b2026c737811b22b1026e00780b500da000c1ac86410196028c052811b033e003c69e88fd0f1a026a052c06d0372046c052412994220e044f9411b85d23d02065c00f1e820ba4ad040b5801e000c67680b50196046c77f812901d654d209cc0b101be522c0ee40cb816a0bac03688fd00060d6408d8eff019616cc3c3809a825327d41b68a44823b003cb1d96a92a8a0af496140cb801e01b4676811b0196000c05a82eb11fa0d645b0801f017e5aa49b6816d2a8a11145e382bd04721174908411b80da000c1ac930c816b01b40078ced05d6029605e88b48147286c1c089fc8137225c904846480db2194036809b014a1b9c05080031cde033ca7b80b1088e55546e29001154e3eec92e8e970676028a055c325001d0296007800329ee39bc06f9353154e5554052836b0156290a04dc00f00da082c676809b155e02960528aa28137000c04d89e706da28da052c06b154e49740508447000602c452a90011f7637144978e9713020cec1c18fa505fa102c13a4095821a2aba036caaf031e2abc0078095088e2194001835900da1b9c052807b24e2295405a8aa91ab2028c07ac381141502d6007963502350296007809500da059408a861100421b9c223886501620044283854314aa2a8c051c0a1200237142d6866f016901b604a8003268e029403d8a5501460e04509806d1421029655180a103b6000c1ac969301ea00b401787e90a6a04744518e5f22ee377c7b380a509f904763f4802f1c2e377c3a493bd007e047207ac00f01ea14f41918e192595047600793f318fa250c0fc952c81eb111c07a88a5023903d60078e171bbe04a44538b4a812b2a8c557800f19da0bac050800306b203d40a79693012a00b401787e90a6a04e44518437262d04e62118139107a4ef204ac00f049204a429e853b27e60c9423185672896125c04a4139909e3cf40078423109e561c4a14129888e047603581f3023a07647d940f580d6082c19680a1088e000c05883831302260c4c2895914aa37148008161178a0cec4978b331f76414456240cf941e0dac52040b5916a050c45c409b9dfe026c520836d13e1026e8008dc501460db4522809b1485028e6e2900113ea27cc04dd25d297102262e5811d1cbd020e3c08d9080f7283c1c089f0809f16a441e8892801b003c3418edd0111002e2de85f70cd61e541614007800e088c33e4007801e0e140034003800601ca003cd312399000e001800b27c1000e035800f009e000c006800b01461b4c00387bd012e1a0c03d951317524362027c00301460034022c8b500d6003c3de80970d06055c47890da801b002c45c8b97001e000c00380a3010604a4006822d116a002c3de86832c4e1f5cb14879311720a049c980b50089003645a8129001658a400180070146) (ReplayFast.packedGroup 6 0x6c16d880516762abcb4980278002034c1e383f3085e232c02086670349001e00780010726001c8808db31a460c94016929d004e399c4878ba10842041c1e281691622118a013c073001e0e4c1928063291600dc01781bd001e00040038d23004e003c01b802f0002001c691948b0726111c0588aaf046e01c407690bb007100be0078393000e440431e800f0726000400383251b664a7488085311a4600bc1918293096a2cec2488aaf046e1414b43816927a6010423284dd10b6240201bc00f000e522c058886502ee077400780070002348c0bb839322020c946d9929d096a1fe467d802f06460a4c59d88a91162003c6d98b3b07260c946919101005e0c8c149929d096a14c424895532346138a003c001000e01b4029803700e5014e00783931cce2e8421083c52cba2c441958463010e05a43a94037801e001c03680012916111c05880811f5e037c029803700fe1342029c06b001e01b400080811f5e001c58a948b088e0e8c288808900a62b345649003117222d4b4987bd268645cc08b92630551014e007800700da00040408faf01be522c288808900a629fa044c00f000201b4013cfaf01be009a040c00f000e01b4000948b088e08dc03880df01da09cc0f7805300d600041d18ab9159222d42cd88b9200605ec3504053888e014a03ecc4d22e501c6007839308361194588955280db003ca45807d151e01c40f5820700da0204733406d801e0004a458a8f00fa01c410385fb04fa001c1298fe1041a07ac03681ad042501c6007800129162a3c03e8007088e02c40388e670842022447a9030811300041d185f5116a00dc3eb87d9019101c6007800700fa522c5478447016201c401b807f80fe17ec270407f8b7a00041d18ce10bb22a0c24f8141019101c6b49800700020374036c00f01a245ca029c8b9116a0a0400083a30fb6128c100402b8b7a000485e86aa800f01cc0078001121e2194a4580b1000e00ac02995a11016046a029c865088e5a4c0018209019a2a7a015c00f004f522c4074007801e0004003839301be106cb498dd51b2a48a2003c00f0002522c1c980b100fa4c34013800700e5009e1758ba1084223cca654007951e17d443296930412000e00080d3078e3f2455783f31676232c33382f88003003c0018001000e23449d583a500d900564dc800e800f000c0009355001e348c03640018006001c00080f513dd0006039800f002a001c0008e6700060d64013805301be027c05985bd005623d40b980711a16124ca2291f31fb501c60078003000e009c029809f01be02cc2fd8001016201c2015c00f0006001c0138053013e037c05985fb0002399caaa80b1088e033c038802b19ba166c45a88b9203619b43ec83df02f101c60388e6680a7000480480a1044e009e00a80070002000c114952a802b01cc00380010006009c804801500563384bcd4027801e009c0588007088e0004733800300a6037c04f807f0bea01c6432820880a701ac00080270162001c223801500fe22d404b8202804f003c001808b06b20c92003c0e90006009c00395350002014c67081231dc5009e039800f00fa0004038802700060d640e28327101e399c12c8493283d009e0138072810316f48da4027801e01f404080b100e2111c00080271cc601fe0008e670bea01fc01b88b519c21f5c3ec820f1506166c66e9001048d009e007807d00e2001c0008e6700060d640a6880f01fe009c0734081801e01f403880011cce00cc0788ced0bea5a4c0f5821b1a9a081a038c00f000e000c03694a3011101b60d58073002b048c0004007801e0e94000930303550006001801526aa003c00180150002029c9d54001802a01c400a8001000e0bc40ed8073001e000c1ac8d8f002a05bc1104015802a000c05a80c7017e020400080e11cde01b40519393034d031e00189e70702280a05fc003000202d400a80e100da028c03d923f14a9005605a8003002a54aa059ca0706d628ea04fd611141100ae524836b142d005603980810056031c05a800100060d6404f81ff016618f400a85a50eee136c25d85148167000c1ac809f03fe158c040802b00022aac0008aaf0a86020422380f914aa3ffc05990011d663d52059c7ef0165027e55780810056027c06582110c7900ae007850700564b2a04fc00f0102168c0008aaf046e04d4283802f155602fc52a809f20ee4e4c89640bf816a000401f82ef000208dc557800306b20564a5d4081816a00040018081017e01b2070c9f90702285a065c001155502060398003000202d4a9580dd01025a4a063c00f016a000c1ac81e51cde39cc06385070c9a003c0638003016a079405180a100f60d647378e730a0e01b4223810d0c85031e05a800303ca01b400080bfa6ce04a205dd1bd001d02d607480010355029e00083a50355022651f836d13dd001e00783a501ba0006001800704560004003952b0005000600780070002000c1ac877d05d6022447e930d0242007c05f811d112d022600080e9011201ccb4988b50f7a052a044c00f000203a4003800306b2037c02980890c2602d441c80a6816b000c003969300a5029e007877d014e02d426c8743043e0c8a05ac2eb0efa3aac01e80e9001e070419140a7801e0bac3be8eab0db603a4a1a81f52736101c7b380410062059c5cd80a709b21ed426388830a3d)) (q (ReplayFast.packedGroup 6 0x3a0a1c3a5001d01e6035807882832eac007413f9b72003a09ecedd001d04e6341800e826b308400741338c6a003a097c833001d04a6bc2800e824f54cc007411d9dea003a08dcd9d001d045696e800e822333540074103a4e2003a07cc06b268503d68df800e81e739cc00740f19272003a076c385001d0236046800e8117022c00740eb8646003a073c06b0365039603581ae81c30ca4007407580d601d206fc321001d03460e3800e818f06fc00740bf838a003a05ac391001d02ce1c3800e815b0e240074087a876330c41391b0804b003c6aa88f10116408c9958d9d2352531446d8bae803701cc091800b80e62abc005801b00a6219405880250e964d4c0c48087016a203c4058f40810f006c029800b004a4d4c369874b031202b2012c00b003621940588087004a02cc0ee80b5801e1b4c3ba96f5204502ce007801b004a1b4c3ba96f50016014c056c007012f31340564025810e002c000801b00a61b9c4328097004a22c4047809facfe2aa2047c00f0daa0814a998e24804b001c57b802514d2282453e8a3d152e027c0474025816202cc0124097801e021c0058096816717ec104409790ca02c40ef4087801e002c000801b00a6001c04b86d30eea5bd4072800f0fca201c07d80872402419204bc00b0002006c00380970d2602cc4588a6b0136029a059c00f0c7a2c2a053c0a71192373455340a7954e10142018a7f1b9a2aa44638df10931025e00d80070002025c45896470137020459d8bee812f003c00580010036014c010800707122c2c01685430136076c308908100c6025c0508a8f116a176c55487cf1136037a04fcc6514d1014e691800e8017002c5574047801e1f9436a90990fe2437201cca090eba2a5a005c00f00a6002c00d8d23000e00e405c84e70dce219454788b51172009451f8a6b0f7a0a042009199032a2edc9738aa8804b01ac00380b100020e8c2de88b511720a040129199228a027c5db92e7231a343c2a685470bbe430c02385d0813f45148cc88b511720a042de80010746100cb25902f05e5009603588b511720a042de8001074628e453980eb0d16272481780250cea2c244c483ee80a72abc00780010036002c2d98d23000e00e43c080528137001c5354053947e29ac20088c9102219044038893050a19e2005c01b000e000405c88650162014c005809e80c3283c3ae8aba8017003c00d80b90002001c02982351a4600e43c08865016222e445a82810f7a16dc104800b160204bc4289199080219cc97388c906de20447c3819880a7003c11a8d2300a61f9436a808101a6020c04d8b3b253a54046ef4053801e014c36b86d91e3a2a84bc28cd080a7003c3c091492dea00c407d80872402334201cc00f0b464524585401b80e6018400d803910ca02c40ee805280c3003c003801b00c200e4000808b0c16003c8119693265646a412d827b028a1614340848f10f9018600d886500c2076c05940618036076c40780a700c22a7c5c385d8803700e400d800700020e8c27380bf016a039c0688acd14f62a7c2de88bd116a451406387db03ce2b5462d891713421afc4a8856d114211e402840d1800e034407040eb80d60a0400083a314d229cc51c90b50b7a2724817868b022e044433a85df0c46266458440e7800e02d405f80390002408c328864d2d26096c1e2814512e20f2c6f5887d020e14fa05ac0bf0036000405a8aaf01c3001c9a38a6b154e22d445c83e9050246649988aa4804f2cec01340df95522a9c4178caa81a322d4063c7bd032a599205fc053007102d605a800e80a70004b49804381a6010c1e54039800e21940588001046a00e405f80c70bea22d410487bd2cca014c54f40c78072001c11a8001018e033e45a96930f7a060a066ca6f01970b8452040c7801e006c01c878d000e076c11a8001249659741e2814516d237ac15740bf803600e4548800710ca031c05f808910ca006c01c8a91018e029c05fc00701622b3450d8a7b172602fa063c00f0002022c00786470c865a4c01880d32f0900e601c8aae817f2b0c8628a9f2b3a09fc45e88b9228a079c491891d13663b0437881a11e0a176201cc01b017e00e400385ea8073003c432800103b600e405ac77b115e1adc05a4039800e02c49a380a1041200e205fc007014e022205ac16b085e20ca053d6930002025e0368081167500e65348a09152a2a4c54b922f23f23ed486280392661006e039801b012e029c007925b10ca02ce05881dc814f078c04bc00f00360e5443280b1012e029c5618a8d0c0208248c78a9e814f025c00d807f0bea001c11a88650162000445a969304121ef4029c18300a5027e54f959d0411025e007801b000e049c43280b115ce202a00dc01b00e501c653f87671549006e003801b00e201fc0448061159a2a343b386ab04a10226b49802f800200bc040c0d31f9100be00080d316760f2c69a83c707e62ee422188c90b960524408802e80ff4f140074071955e5a4c000806d1676003c0db87fe80db0004069901f004d014e5b085f514d22a5453e8a9316562a5c45e90c526c648bc91a92e10073586c77240378002034c59d83cb1a6a0f1c5dc84430b9605243d7802f8f6214f43d480a51c1d006eb49800101a63f24007800101a6001c00d8395167634d41e38bb9088604fc2e581490a7a155200dc00f0f0e) (ReplayFast.packedGroup 6 0x3cac26c8aa080330004003877d047a0bac09e805d02de449447e8019078d01a600080050db620e4626974717be49348928173011a0b32033c111086222b46ca867d0341001689481232d2603743c9800500ce001caef802980522a3a033c0030002020459d8aaf00da0222028c00728b200a40608a9e80371fa409940058002006c0028037154e014453588b511721ef414083e900ce1824811825b0b0a0f2c35e88a70dc21b8c0aa8057033a36342f84067800e40ac557806900ce15342a594c880d32abc8ff81d1117a2a92033d19926610146003923a806f172406983cb078e597408880eb0686068200dc0050002006c03588b11c7600d46ef8041116a1ef4926867d029a068405581732cba37543db8579291900d6788841f049d009600080a111fa408c17487eb1baa0b2c892401baaa659740b04005ad26006c0028e670f2600cc0128035005316f400083a300d222e42ec83e907ce325c45a854d0052245c4d78951218611cc06d4035800e3de42ff8ce113e5009600d800500661442002d69301ba01d400d8793041600044328025000a020403f8036800b001caef8001074629ac07f8c9711722a9c0d8914507ce176445a80670a9a52bc8c68029122e00148799095135e254401a857300a101fe059824900da2aba012c00713da29a454f8a95004a2a5a028c52b00a101d6b4980070036577c547844700d201d406e406980d222d203ac001016a092406982f91d3a0f1a035c41d1b5901a62de8001074622e42ec8281005b1534064401b916a54a4b328cf700362aaa012c37f0259006e003802500364772012c20b00362a9c5358aaf025a2a9200dd665000204743de8007016a0bac0b6823d02e606bc0cf819502f612cc2998749092222c46b689ad017a00666c580f08017000408e82e4800f01cc45a8019001601fc3e88069000e1ef455280250185001e034807f0fa21ef4016801900361a4c00380b1154a28fc09c966f14d6282c51f92db059e1004748406980020064457807503021ef4005806b03163d4c061405391561b6c425924d1c4900b645a807f0036002c003802d00a62bdc0008e6700321a4c05887bd0fae1f640348a7b141a54448a282cf013a245c092810112ae0f1c0b18d1a80d31ef403f800b000e006c02980190d26000453580c3147e100496d809d024a4352029c019015a040c000812f003100b602988b4803300b400c88b4805b002c0348ae88033001c0588053010e022c57b810f01fe01fc3e087d70fb2282c45c8117005a28fc5358aa70bf6451400c4117810e2a3a087c08b1cce01fc5578007017328fc4308a6a8117021c029806b0f7a000405681770316150c045807f0fb202e40cb9265002e174c87140b9955e01fc003800b272e52ec1838a6a811701ac0c5863d0035021e029806b0036002c05c878f00fe1f0455481592045014e029806baa5201fa034c0530093497c0a84021a332012200cc0191959006e45a8021003603fc050800b00d500960348aae803722d403f80a1000e399c5578021010e009445c8281240e2a8c96b80e300360fa4534407f80162aaa00dc0a1010e001c5358f59003628fa010c8b5000e002c043807f022e022c010816b0cfa55dc5579381258e043c433932680ff22d4000800700160084043807f0f7a0cfc36d914d02fa597493f8144822f022c08b81298c86191c07080d10061045e0058001011600840948101022d04a609482e4810f069c0ed81490002008445780750016001c1128087155e028405680ab27024b1c03183f31022231464b941d26ea3cea0d3c1db029203fc0058007000208940438aaf116a42f41074149804202b40a481039c2a040c59d414980020084097c8af00ea002c08bc8b50f7a027419f4075885e04ba02fc5c91151008600580a100be008407f88b500d72aac45c87d70f821f64547802d8162176c08b8029124e26bc49f8c0900e9008601080a1000e002c7338aaf004a29ac20094ba8043017c0508007001608940588001010e2abc55188b500420904963886724d1008645a80070016017c0568001044a021c035818b0286069c01684b509760084308878f210204fc0a441a78016001c0008225010e2abca5d83f300d6050c0c587bd035a030c59d8177015a438c896834f10b654b2043c431115a25bc898812f20f501ae00580dc80bf028403f805f154602e4003800b116a22e41408aab14d62a9c30190031e59017e00581aa804b001c0058a391482292496b8ffd25b64514071401b81620d9c20088c900d657e2005c0730016000402f88f1004a355445180070036399c43280b11016203c62681a680bf002c73388650162028440580010036014c0058033032e022c02f883528aa386c070405f954e2a8c0058e67000200cc0cb80070036014c05080b9147e2aa43639353116a356445c87cf141629acb068086801f017c00741afa2f2003a0d6d1a5001d069e5f9800e834b325400741a18d1a003a0cfd183001d06568c5800e831f339c007418b9616003a0c1c37b001d060635b800e82fb492c007417bab22003a0bccbed001d01ae03582a482ef168c0074173aa76003a0b7cda3001d05b6738800e82d748040074169a44e003a0b3d19d001d05869c7800e82b31fc40074157a622003a0aace5b001d053e951800e829b565c0074149a53a))) (q (q (ReplayFast.packedGroup 6 0xcb407a81a9100e01ec055815702ca510471b8218801b00dc028800d0026549c0108046802700340348051006e001c0018025026a1b9c4328013228a013454f88b51fc21ef4728404d809a022c54c401380f229a2006c06900a200dc0038003004a1b9c5ed807f001a54e48a2802113fa286c56f8a8d059e47f48018ffd0026085c0bf892712be039a010d1450042013456b407f97b61b4c00380010eea02b4740807f031200c4457808d01c2067403e89fd14362a3468a81d30b8e1d145b78d6d16a501f63ba81891d0200c40858007026a01f4554804d81ae013203ec10d204629ba034c051006e111c034807d008f01dc622804680ef01dc54d4047800e00041d18ad713ee2a64801804680fb01a403e802480d32abc0018025088e014401b8007026a04340349456813703a445780ed083603d405d816101822f44a0e80c727a63f641338463079204ec08340698eea06248118aa280a32abc0348025000600dc04d809d24de009400180010da6385459d80c703fa59447a08003004a00dc034809b013a000470a8b3b03fa1b4c45780c70336097442f87770286014204ec0030002001c09a805d013a02de3498a6b15523c6400389ef147e02c420090d4813b29ac5548aa31e32001c0018001245e03146ac8b09001e1dd436980bf02722de43de810b1d9a22da02ec7750da6385459d80c703fa04fc64c805d24d635b41e3409b84e249bc03fc0070eea02b47408189073e03cc018406980d200dca2b4069804a01a403ec447006e2aa46ac8007000604d400083a3151e22d43de87cf19f6124c1004069804a000c01b825528ad014653f8aab1546030c5548ef7141500de01b8aae808f22e445a800501f100de0018025000200dc028806900fe2aaca16877502f220e403e81751f82011c330874280ff29ac010d145004101f60a188af0da61dd441c8da51f82198439f40698006009401b8051000e006c06c8a6b073e45140608069155600867fe802080d3006c811807e80a3001c09a800100a201a403e839f01823d045558a6b25b63ff4551922f21ea0574071407d817e04e408a907680d3385459d81fd024d0146369877502f21f940218235025500de00180250002001c09a83a3088e014401380371556400c034809b151d01a60128037000600040288447000e04d40868aa3004e2aac9cb900301d21b9c2ea8bdb00d20fcc4f788c91196208c33a8a0b14fe2464009899d0956219c45a40699baa408a013c0e90da650b43ba87e5107205d47e091730f661d0c6f18b050b0100960129457155e009c0128aab01720004001802711622fbc04c8025000e2aac80183a3088e03a403e80692bbe026e45c88b50502032204ccb3b024e098c10281ed01d20512045c8b9116a0c147f04077800e3de4045406995362a5c51e8fad272e2e5490384131266282451e800713da22349428d990e521b2448880990e3d009e0129457155e000c013832d004a2a9c535914523fe2aac80180771036047c5ca402781d201d2012c027004a2abc04e8a6a804f01a4003950d004a000c0008aaf004e22c404d80b3814e325a013c069000e54340599145004e22e445a8aa7205e46647f0828123fe3bf2013c0030fca000436a90990102009a059c02514d502c60038153014f018c0c740798baa001c05b808a80d32a3c00180ad00d2009455780a700f21fec058809da28a2a9c04e8aa880f3001c53592c700f2359c7c240a7800602b4034802501661a4c3fd80a7016102ce5358aa7015202840598aa28183034407540bd86c62a7a059d1ff02be484a058c00107460b4453940ad817e0694403809f811a038204ed1ff05b901e64fa89f71b2e27c2034c003000205e4547806900061b543f28179004a21940009441030629ac04e9145154e027c3498aaf205e46648ff8929128202a45058a7f002604c403c80ad1192112445c40ad8e42306422688b88153001c4f7409f846a58ac40892c7155d02760698043046a58ac1e3842f1bbd01fe000823503ae58ac86f8a40804b000c074807f004a1754047809f155d023e0008007269202ea012c07f0002111c4328003004a022c069809b135a22c2045c001074602262de88b9041222d47f08c63010f153407c407f800603a4223807f155e00041d182f680bf0594458805f02ae04a203fca8f000601f600080e900d201d6000806b000e0584076841b135a156488c834e80d322c40474029800e00041d189fd13ea0c0c4fb4025800e0094aef40058b7a318a001c0732d26001c00295df0006399c3c98028800b0004001800500d25a4c4558e670db6014c71282991b2a51e421a800880d3048c00140518002001c45780ed289900de03e80008037000436d88af01de3892001d1292d26001c3c9801b2bbe00a401b800500021b6c41c974700063d040c34037800e006caef8793000600a4002802f8d5639ec017401b80020014001803700361b6c41c81c88037000411a80cf0db6001c3bd80d502560e7c00d40378006002c002879310ca1c64003820b1cf61aac9d58aa50346016c5358a3f14fe22f4200958d228a133c4b0889d05fe0c048cd80e50151002e000800b006d000eb498007000a01a4aef80010f261b6c41c9747000600a47a040038f2601a42238051000501b61e38407224901a6034969280bb04043bd933723a2) (ReplayFast.packedGroup 6 0x5453584011ace2792010c0710005006653580cb15850056006800900aa1aac02d80cc801700340059692801b0064004c0030012003410987550eba08540f480ad004a086a006c001001a000c0038015009200cc0cb8021001e00540018021000e000400680490066065c004874b002e063a010c00d000601240199353000200243a580071742108447983c500420244070816b023618cc6b582e30a8a3614aee4021800e00043fd8d8b004100560068e670012000c05f8023002a2bd401a8038802b000c0e6800901d2005482d4023801a399c01185bd0012000407480070066065c05695df007500960068e670b7a002400380ad2bbe02fc0164023800200340198009015a001c05f80030e96008c0708091078e531442385a9116a1ef4689889305ce3342006c00900060034109820d0eaa1d7410a81e901d205e40a1825705062322006c00900060034012804915ea02fc01a8029007316f4016cb5501c100a60068025006a00240018049017e2bd40e68007000200b401c864101c204240144039801200040a180992b0900d600180490012001c553875500c900b60048003004a012405f800d15ea07340039459116a1ef4070802996060632012c025001a0024373800310ca00b49a98e2d006a00dc014803911720fa40264039800600e40038aa70bfe0612014c029000500de001874b000e000436a81590fca452404190990e220bb401880c7009e03dc0b48041078e10bc1cf4035804a000c016800d00724d4c00380090002010caef88b50f7a00dc01a40438002000c3a586d502b21f940698081008645240419099167608d41e3803105da06640528e0327f500ee05385da8047000c0118a96805b00b400480bf00061d2c070816700c6124c01d85bd0bbd00ee0048143004a05e400680bc805b002405f80030e96001c01680e1235e059a016c009001a050c016800102f202fc01280030e96001c2d980e1012234d41e38deb1e82218c2e7402d800e0034a2c800902f202fc01280030e9602f40708b0302cd00a6a7d8ad4804b001c0068003001200040748049005a00ecaef80390b7a023c01284470746176c014806f1fc200fe45c8087116900ee00080030e960a7a016c009001a023c0128003000203a401c93530092111c00383a328b222e445a82810f7a00dc01d802d1fc100ee0008035806a05ac0708aa101a2334201ac001000e024401a873d01d500de36b8082806b000c3a5800100c6037c2f084931b3d00960018009000203a49a980490e961b540358159040a1f948a48127010600c40b4803501ee01041e38457009d00360048003001a005401281cd20b60122012c00d0012000c3a58007015a4d4c71687fb00c2005c09492391115005e0468157100e050200ac00900061d2c00386d5029e02340c7814300923f0c9a9400d8012000c22380e900924d4c3fd80610142025402f4005800600043c9804304123f8445c88b5000a153437782812319002694d800380e600340018001001255dc0038e67002a00940cb80170ba6063c007809120ca04e2012c015001a000c00080092aee399c00385d3002e009421894c5097201640c74025806636b415040178012003400a8e63007d0056006800300020024abb88ab17b619f40c980150076000c0048001001a00544989456802b55dc33e80c700a6027c83b400980e60024012800d1cce000c0038015031e018caef81bc802b00240068e670006001c00080170ba6050c117899520ad00260238001001a00dc0cb8025000e399c001818f0076023405f804b086a005400495c1204500560468015029a041c832404b806e00940258001078a090c5558aa71552030c7ef40478002003401b8197004a011c025c003015a00ee0008003001a065c003839f0182399c0c78111011a031c01d873d24b2015a01dce67078a0f1c13380570076041a01bc025001a000c00380010daa00dc025818f011a04dc0a790770062034412d80c1052208cc033404b886222b46ca8e24806f009400680330002000c36a8225006e011e555800d1cce028400393ab200629ac8a28ffd0152248c0018a3f154602c40af94e50a2d00de21888ad12de44c471291c9028e590a012c00301d2009401b808f010a000c01b800101d2003421083c5004a2c44035803f11ea439201fc00d1cce111c01280772006000400383a328b222d43ec80c9151d00de001800101d2003421083c5004a2c4401b8197010900de2108ba10daa36547128fe917be4724467813b23110096000800d08420f145d08003000e00cc4798025012205ac070811b1ad618cc473803f05c6487caee86a90096201ca534025801a23cc019800108420f145d08e670006001c01081190276362c4038009020e10a415b8267029a046a010c469243e0ba46d0863301c202347324013800203a45ed80070eea3a0401381890062023407e816b01c21c3433e85f10ca2185a006c073002600340018007004a001c074808f1cdd004e00683590006001c0008013004200dc0c88e6f11a2006c04d4037801a000c0038025001a004c001800701d239bc03a94568043000c003803701d200841388e6e806f000c003802591a2050c9d5402180020d6400380e901d639bc20d89ad2aa601d488c8fed0c65004e00683590006001c00083a3015a028c73788d1068e)) (q (ReplayFast.packedGroup 4 0x41d18447002202240e540138026002c0da8002802300040068009002a009c49884470026000c3a5800f027e062400d8cd101f62a84403801103e5003e00c801700020054009800b000e003a00cc0030e96003400481890da64524018810b088e006400980ff000e0024006813500020e8c547803f0bb1006e00388650026002400681350e3222d43de809302090066001874b001a00240c486d3229200c400980070016007400081cb01f6184c0364017802a003400580090002009c01b4015801a00240098007026a000402e88b50f7a33ec249825880270034005800900061d2c0038bdb03f6005c055801500260e7a00ac009001a000c0058bdb03f61d2c00b816b015619f4abb80af04e2006c076807c801b002c9ad80028017002400681ab00160024006cc4d0271002e0919693002a0034004800b0d5639ec43280072bbe29ac54789ef1ace001400c4015ad2600340178008801b002c5478015001a5a4c0048003000205c40158e34801b02d40068007016a09240008009003e50d401e91550db6034c0a582f9078e0f2c6ec91f50f52395460e849101490056004800b088e001caef8121002a5a4c43286ab00121c640898aa2802b00040ad8008801b000400380eb179602aa005c02100165a4c006800700120154355805b2702) (ReplayFast.packedGroup 2 0x1cc000800b0cf6000a000c00d00120114000800f0026001c00a8009001a04d4059800f0006002c0578007002a004c004800d026a00044328011000a02da008c00b00120034000800f00061d2c0c486d3012d00060078013000e2194004800d026a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437587 : (runProg 6 (evenMask 217) (s2437587,get4 s2437587 0) p2437587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h43 h58 h59 h60 h61 h64 h89 h94 h107 h110 h122 h125 h188
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437587 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2796,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z945 u67 67),Z4033,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1541,(R u60 Z2240 60)⟩,⟨⟨Z453,Z2898,Z453,Z453⟩,⟨(R u6 Z1077 6),Z4105,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1673 65),Z2416⟩,⟨⟨Z622,(R Z3312 u124 124),Z622,Z622⟩,(R u57 Z1232 57),Z1829,Z2571⟩,⟨⟨(R u1 Z798 1),Z3581,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u60 Z1395 60),(R u71 Z1997 71),Z2685⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2814,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z981,Z4050,Z981,Z981⟩,Z1564,(R (R (R Z2300 u46 46) u61 61) u173 173)⟩,⟨⟨Z501,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z501,Z501⟩,⟨(R u7 Z1126 7),(R (R Z4123 u43 43) u107 107),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1705,(R (R (R Z2461 u46 46) u64 64) u176 176)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3359,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1309,Z1852,Z2613⟩,⟨⟨Z849,Z3644,Z849,Z849⟩,(R Z1427 u124 124),(R Z2035 u8 8),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2837,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1003,Z4069,Z1003,Z1003⟩,Z1584,(R u110 Z2359 110)⟩,⟨⟨Z555,(R (R (R Z3206 u94 94) u122 122) u125 125),Z555,Z555⟩,⟨Z1163,Z4145,Z1163,Z1163⟩,(R Z1741 u66 66),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z721 71),Z3417,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1354,(R Z1901 u69 69),Z2642⟩,⟨⟨Z882,Z3757,Z882,Z882⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2074 57),Z2755⟩⟩,⟨⟨⟨(R Z417 u89 89),Z2857,(R Z417 u89 89),(R Z417 u89 89)⟩,⟨Z1045,Z4086,Z1045,Z1045⟩,Z1623,(R u110 Z2379 110)⟩,⟨⟨Z577,(R Z3258 u125 125),Z577,Z577⟩,⟨Z1196,Z4167,Z1196,Z1196⟩,(R (R Z1796 u67 67) u107 107),(R u121 Z2531 121)⟩,⟨⟨(R Z760 u8 8),Z3495,(R Z760 u8 8),(R Z760 u8 8)⟩,(R u60 Z1379 60),(R u110 (R u70 Z1951 70) 110),(R u60 Z2658 60)⟩,⟨⟨Z911,Z4015,Z911,Z911⟩,Z1492,(R (R (R Z2143 u46 46) u58 58) u170 170),Z2777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2802,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z950 u67 67),Z4037,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1546,Z2260⟩,⟨⟨Z460,Z2902,Z460,Z460⟩,⟨(R u70 Z1093 70),Z4109,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1681 65),(R Z2429 u107 107)⟩,⟨⟨(R Z631 u69 69),Z3317,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1269,Z1835,Z2580⟩,⟨⟨(R u1 Z806 1),Z3599,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1404,(R u71 Z2003 71),(R Z2694 u124 124)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2819,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z988,Z4055,Z988,Z988⟩,Z1569,(R u110 Z2304 110)⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,⟨(R Z1132 u151 151),(R (R Z4127 u43 43) u107 107),(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R Z1716 u2 2),Z2470⟩,⟨⟨(R u7 Z691 7),Z3376,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R (R Z1320 u89 89) u94 94) u122 122),(R Z1874 u5 5),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z858,Z3663,Z858,Z858⟩,Z1431,Z2043,Z2736⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2841,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1022,Z4073,Z1022,Z1022⟩,Z1590,(R u110 Z2363 110)⟩,⟨⟨Z559,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z559,Z559⟩,⟨Z1174,Z4149,Z1174,Z1174⟩,(R Z1745 u66 66),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z729 71),Z3427,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1365,(R u6 Z1918 6),Z2646⟩,⟨⟨(R Z892 u66 66),Z3810,(R Z892 u66 66),(R Z892 u66 66)⟩,(R (R Z1478 u94 94) u125 125),(R u121 Z2096 121),Z2759⟩⟩,⟨⟨⟨Z428,Z2863,Z428,Z428⟩,⟨(R Z1054 u69 69),Z4091,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1637 u94 94),Z2384⟩,⟨⟨Z590,(R Z3263 u125 125),Z590,Z590⟩,Z1204,Z1800,Z2547⟩,⟨⟨Z771,Z3517,Z771,Z771⟩,Z1383,(R u7 Z1967 7),(R u60 Z2662 60)⟩,⟨⟨(R Z921 u3 3),Z4019,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1497,(R u110 Z2154 110),Z2782⟩⟩⟩,⟨⟨⟨⟨Z141,Z2806,Z141,Z141⟩,⟨(R Z972 u148 148),Z4041,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1552,(R (R Z2270 u107 107) u124 124)⟩,⟨⟨(R Z469 u66 66),Z2907,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R Z1105 u94 94),Z4114,(R Z1105 u94 94),(R Z1105 u94 94)⟩,Z1687,(R Z2434 u107 107)⟩,⟨⟨(R u6 Z641 6),Z3321,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1277,Z1841,(R Z2589 u122 122)⟩,⟨⟨(R u65 Z824 65),Z3610,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1412,Z2016,(R Z2699 u124 124)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2824,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z993,Z4059,Z993,Z993⟩,Z1573,(R u110 Z2311 110)⟩,⟨⟨Z527,(R (R Z3050 u107 107) u124 124),Z527,Z527⟩,⟨(R u71 Z1146 71),Z4132,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1722,(R u110 Z2475 110)⟩,⟨⟨(R u7 Z700 7),Z3384,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1336,Z1883,Z2625⟩,⟨⟨(R Z868 u2 2),Z3689,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1439,Z2051,Z2745⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2846,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1031,Z4078,Z1031,Z1031⟩,(R (R Z1610 u64 64) u160 160),(R u110 Z2368 110)⟩,⟨⟨Z564,Z3243,Z564,Z564⟩,⟨(R Z1184 u8 8),Z4154,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1758,Z2511⟩,⟨⟨Z739,Z3446,Z739,Z739⟩,(R Z1370 u89 89),(R u70 Z1938 70),Z2650⟩,⟨⟨(R Z897 u66 66),Z3817,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1483,(R u121 Z2109 121),Z2764⟩⟩,⟨⟨⟨Z437,(R (R Z2884 u64 64) u184 184),Z437,Z437⟩,⟨(R u6 Z1063 6),Z4095,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1644 1),Z2392⟩,⟨⟨(R Z602 u5 5),Z3298,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1213 u72 72),Z1812,Z2560⟩,⟨⟨Z781,Z3524,Z781,Z781⟩,Z1387,(R u7 Z1974 7),Z2666⟩,⟨⟨Z928,Z4024,Z928,Z928⟩,Z1505,(R Z2167 u122 122),Z2786⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2810,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z977 u148 148),Z4046,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1560,Z2276⟩,⟨⟨Z477,Z2911,Z477,Z477⟩,⟨(R u7 Z1118 7),Z4118,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1698,(R (R (R Z2456 u46 46) u64 64) u176 176)⟩,⟨⟨(R u70 Z661 70),Z3328,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1291 u58 58) u154 154),Z1848,Z2594⟩,⟨⟨(R u65 Z837 65),Z3633,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1423 u124 124),Z2025,Z2706⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2833,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z999,Z4064,Z999,Z999⟩,Z1579,(R Z2328 u125 125)⟩,⟨⟨(R Z551 u140 140),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u71 Z1153 71),Z4140,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1730,Z2481⟩,⟨⟨(R u7 Z706 7),Z3390,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1346 u59 59) u155 155),Z1890,Z2632⟩,⟨⟨Z875,Z3703,Z875,Z875⟩,(R (R Z1450 u61 61) u157 157),(R Z2063 u72 72),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z2853,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1037,Z4082,Z1037,Z1037⟩,Z1619,(R u110 Z2374 110)⟩,⟨⟨Z569,Z3247,Z569,Z569⟩,⟨Z1190,Z4160,Z1190,Z1190⟩,Z1775,(R u121 Z2523 121)⟩,⟨⟨Z751,Z3473,Z751,Z751⟩,Z1375,(R u110 (R u70 Z1946 70) 110),Z2654⟩,⟨⟨Z903,Z3825,Z903,Z903⟩,Z1487,(R (R (R Z2138 u46 46) u58 58) u170 170),Z2768⟩⟩,⟨⟨⟨(R Z446 u2 2),Z2889,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u6 Z1071 6),Z4100,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1653 1),(R Z2408 u43 43)⟩,⟨⟨Z613,Z3305,Z613,Z613⟩,(R u57 Z1225 57),(R Z1825 u164 164),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z789 u72 72),Z3550,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u60 Z1391 60),(R u71 Z1988 71),Z2677⟩,⟨⟨Z935,Z4028,Z935,Z935⟩,Z1537,Z2236,Z2791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2797,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z947 u67 67),Z4034,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1543,Z2241⟩,⟨⟨Z454,Z2899,Z454,Z454⟩,⟨(R Z1079 u150 150),Z4106,(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u65 Z1675 65),Z2418⟩,⟨⟨Z625,(R Z3313 u124 124),Z625,Z625⟩,(R u57 Z1234 57),Z1830,Z2574⟩,⟨⟨(R u1 Z800 1),Z3582,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1396,(R u71 Z1999 71),Z2686⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2815,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z982,Z4051,Z982,Z982⟩,Z1565,(R (R (R Z2301 u46 46) u61 61) u173 173)⟩,⟨⟨Z503,(R u121 Z2936 121),Z503,Z503⟩,⟨(R u7 Z1127 7),(R (R Z4124 u43 43) u107 107),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1707,(R u110 Z2463 110)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3372,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R (R (R Z1317 u89 89) u94 94) u122 122),Z1860,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z850,Z3645,Z850,Z850⟩,Z1428,Z2038,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨Z368,Z2838,Z368,Z368⟩,⟨Z1004,Z4070,Z1004,Z1004⟩,Z1585,(R u110 Z2360 110)⟩,⟨⟨Z556,Z3211,Z556,Z556⟩,⟨Z1168,Z4146,Z1168,Z1168⟩,(R Z1742 u66 66),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z723 71),Z3422,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1355,Z1905,Z2643⟩,⟨⟨Z884,Z3767,Z884,Z884⟩,Z1468,(R u57 Z2081 57),Z2756⟩⟩,⟨⟨⟨Z421,Z2858,Z421,Z421⟩,⟨Z1048,Z4088,Z1048,Z1048⟩,(R Z1634 u94 94),(R u110 Z2380 110)⟩,⟨⟨Z578,(R Z3259 u125 125),Z578,Z578⟩,Z1198,(R (R Z1797 u67 67) u107 107),(R u121 Z2532 121)⟩,⟨⟨(R Z761 u8 8),Z3500,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1380,Z1958,Z2659⟩,⟨⟨Z913,Z4016,Z913,Z913⟩,Z1493,(R u110 Z2148 110),Z2778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2803,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,(R (R Z4038 u43 43) u107 107),Z951,Z951⟩,Z1547,Z2262⟩,⟨⟨Z463,Z2903,Z463,Z463⟩,⟨(R u70 Z1095 70),Z4111,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1682 65),(R Z2430 u107 107)⟩,⟨⟨Z633,Z3318,Z633,Z633⟩,Z1272,Z1837,Z2583⟩,⟨⟨(R u1 Z808 1),Z3602,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1406,(R u71 Z2004 71),(R Z2695 u124 124)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2820,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z4056,Z990,Z990⟩,Z1570,(R u110 Z2306 110)⟩,⟨⟨(R (R Z524 u67 67) u107 107),(R u121 Z3036 121),(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,⟨(R u71 Z1139 71),(R (R Z4128 u43 43) u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1718 u2 2),Z2471⟩,⟨⟨(R u7 Z694 7),Z3378,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1321 u94 94) u122 122),(R Z1875 u5 5),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z860,Z3665,Z860,Z860⟩,Z1433,Z2045,Z2738⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2843,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1025 u5 5),Z4075,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1595,(R u110 Z2365 110)⟩,⟨⟨Z560,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z560,Z560⟩,⟨Z1176,Z4151,Z1176,Z1176⟩,Z1746,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z730 71),Z3441,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1366,(R u6 Z1921 6),Z2647⟩,⟨⟨(R Z894 u66 66),Z3811,(R Z894 u66 66),(R Z894 u66 66)⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),(R u121 Z2098 121),Z2760⟩⟩,⟨⟨⟨Z431,(R (R Z2880 u64 64) u184 184),Z431,Z431⟩,⟨(R Z1056 u69 69),(R (R Z4092 u43 43) u107 107),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1638,Z2385⟩,⟨⟨Z596,Z3292,Z596,Z596⟩,Z1207,Z1803,Z2548⟩,⟨⟨Z772,Z3519,Z772,Z772⟩,(R u60 Z1384 60),(R u7 Z1968 7),Z2663⟩,⟨⟨(R Z924 u3 3),Z4020,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1499,(R u110 Z2156 110),Z2783⟩⟩⟩,⟨⟨⟨⟨Z161,Z2807,Z161,Z161⟩,⟨(R Z973 u148 148),Z4042,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1553,(R (R Z2272 u107 107) u124 124)⟩,⟨⟨(R Z472 u66 66),Z2908,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1110,Z4115,Z1110,Z1110⟩,Z1693,Z2435⟩,⟨⟨(R u6 Z644 6),Z3323,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1280,Z1845,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z828 65),Z3611,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1413,Z2019,Z2700⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2829,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z995,Z4061,Z995,Z995⟩,Z1575,Z2315⟩,⟨⟨Z532,Z3158,Z532,Z532⟩,⟨(R u71 Z1148 71),Z4133,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1724,(R u110 Z2476 110)⟩,⟨⟨(R u7 Z701 7),Z3385,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1339,Z1884,Z2627⟩,⟨⟨(R Z870 u2 2),Z3690,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1440,Z2054,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R Z391 u137 137),Z2847,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1032,Z4079,Z1032,Z1032⟩,(R (R Z1612 u64 64) u160 160),(R u110 Z2369 110)⟩,⟨⟨Z565,Z3244,Z565,Z565⟩,⟨(R Z1186 u8 8),Z4156,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R (R Z1768 u3 3) u43 43),(R u121 Z2516 121)⟩,⟨⟨Z745,Z3469,Z745,Z745⟩,(R Z1371 u89 89),(R u110 (R u70 Z1940 70) 110),Z2651⟩,⟨⟨Z898,Z3818,Z898,Z898⟩,Z1484,(R Z2112 u107 107),Z2765⟩⟩,⟨⟨⟨Z440,(R (R Z2885 u64 64) u184 184),Z440,Z440⟩,⟨(R u6 Z1065 6),Z4096,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1647 1),Z2396⟩,⟨⟨Z609,Z3299,Z609,Z609⟩,(R Z1214 u72 72),(R Z1820 u164 164),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z784,Z3545,Z784,Z784⟩,(R u60 Z1388 60),(R u7 Z1976 7),(R u60 Z2667 60)⟩,⟨⟨Z929,Z4025,Z929,Z929⟩,Z1534,Z2223,Z2787⟩⟩⟩,⟨⟨⟨⟨Z187,Z2811,Z187,Z187⟩,⟨Z978,Z4047,Z978,Z978⟩,Z1561,Z2287⟩,⟨⟨Z480,(R u57 Z2926 57),Z480,Z480⟩,⟨(R u7 Z1120 7),Z4119,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1699,(R (R (R Z2458 u46 46) u64 64) u176 176)⟩,⟨⟨(R u70 Z664 70),Z3351,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1292 u58 58) u154 154),Z1849,Z2601⟩,⟨⟨(R Z840 u89 89),Z3635,(R Z840 u89 89),(R Z840 u89 89)⟩,(R Z1424 u124 124),Z2028,Z2713⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2834,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z4065,Z1000,Z1000⟩,Z1581,(R u110 Z2356 110)⟩,⟨⟨(R Z552 u140 140),(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190),(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u71 Z1155 71),Z4141,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1731,Z2486⟩,⟨⟨(R u71 Z714 71),Z3412,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1347 u59 59) u155 155),Z1892,Z2633⟩,⟨⟨Z876,Z3752,Z876,Z876⟩,(R (R Z1451 u61 61) u157 157),Z2064,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2854,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1039,Z4083,Z1039,Z1039⟩,Z1620,(R u110 Z2376 110)⟩,⟨⟨Z574,Z3255,Z574,Z574⟩,⟨Z1191,Z4161,Z1191,Z1191⟩,Z1778,(R u121 Z2525 121)⟩,⟨⟨Z752,Z3488,Z752,Z752⟩,Z1376,(R u70 Z1947 70),(R u60 Z2655 60)⟩,⟨⟨Z905,Z3854,Z905,Z905⟩,Z1488,(R (R (R Z2140 u46 46) u58 58) u170 170),Z2770⟩⟩,⟨⟨⟨Z448,Z2890,Z448,Z448⟩,⟨(R u6 Z1073 6),Z4101,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1655 1),Z2410⟩,⟨⟨Z616,Z3306,Z616,Z616⟩,(R u57 Z1226 57),Z1826,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z791 u72 72),Z3553,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1392,(R u71 Z1991 71),Z2679⟩,⟨⟨Z937,Z4030,Z937,Z937⟩,Z1538,(R u60 Z2237 60),Z2792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2800,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z948 u67 67),Z4035,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1544,(R u60 Z2242 60)⟩,⟨⟨Z457,Z2900,Z457,Z457⟩,⟨(R u70 Z1086 70),Z4107,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1676 65),Z2422⟩,⟨⟨(R Z627 u69 69),(R Z3315 u124 124),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u57 Z1235 57),Z1832,Z2577⟩,⟨⟨(R u1 Z802 1),Z3586,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1402,(R u71 Z2000 71),Z2689⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2817,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z985,Z4052,Z985,Z985⟩,Z1566,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z506,(R u121 Z2937 121),Z506,Z506⟩,⟨(R u7 Z1129 7),(R (R Z4125 u43 43) u107 107),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1710,(R u110 Z2464 110)⟩,⟨⟨Z686,Z3373,Z686,Z686⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),Z1866,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z854,Z3651,Z854,Z854⟩,Z1429,Z2039,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2839,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1013,Z4071,Z1013,Z1013⟩,Z1586,(R u110 Z2361 110)⟩,⟨⟨Z557,Z3231,Z557,Z557⟩,⟨Z1170,Z4147,Z1170,Z1170⟩,(R Z1743 u66 66),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z726 71),Z3424,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1357,(R u6 Z1912 6),Z2644⟩,⟨⟨Z886,Z3773,Z886,Z886⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),(R u57 Z2083 57),Z2757⟩⟩,⟨⟨⟨Z424,Z2859,Z424,Z424⟩,⟨(R Z1051 u69 69),Z4089,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1635 u94 94),(R u110 Z2381 110)⟩,⟨⟨Z579,(R Z3260 u125 125),Z579,Z579⟩,Z1200,(R (R Z1798 u67 67) u107 107),Z2537⟩,⟨⟨(R Z763 u8 8),Z3501,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1381,(R u7 Z1962 7),Z2660⟩,⟨⟨Z916,Z4017,Z916,Z916⟩,Z1494,(R u110 Z2150 110),Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2804,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,Z4039,Z952,Z952⟩,Z1549,Z2264⟩,⟨⟨Z466,Z2904,Z466,Z466⟩,⟨(R u70 Z1099 70),Z4112,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1684 65),(R Z2431 u107 107)⟩,⟨⟨(R u6 Z635 6),Z3319,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1274,Z1838,Z2586⟩,⟨⟨(R Z814 u145 145),Z3603,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1407,Z2005,(R Z2697 u124 124)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2821,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z991,Z4057,Z991,Z991⟩,Z1571,(R u110 Z2307 110)⟩,⟨⟨(R (R Z525 u67 67) u107 107),(R u121 Z3038 121),(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,⟨(R u71 Z1142 71),(R (R Z4130 u43 43) u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1720,(R u110 Z2472 110)⟩,⟨⟨(R u7 Z695 7),Z3380,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1322,Z1879,Z2623⟩,⟨⟨Z863,Z3668,Z863,Z863⟩,Z1434,Z2048,Z2739⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2844,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1027 u5 5),Z4076,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1601,(R u110 Z2366 110)⟩,⟨⟨Z561,(R (R (R Z3236 u59 59) u64 64) u191 191),Z561,Z561⟩,⟨Z1178,Z4152,Z1178,Z1178⟩,Z1749,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z732 71),Z3443,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1367,(R u6 Z1924 6),Z2648⟩,⟨⟨(R Z895 u66 66),Z3813,(R Z895 u66 66),(R Z895 u66 66)⟩,(R (R Z1480 u89 89) u125 125),(R u121 Z2100 121),Z2761⟩⟩,⟨⟨⟨Z433,(R (R Z2881 u64 64) u184 184),Z433,Z433⟩,⟨Z1057,Z4093,Z1057,Z1057⟩,(R Z1639 u94 94),Z2386⟩,⟨⟨Z599,Z3293,Z599,Z599⟩,(R Z1210 u72 72),Z1806,Z2551⟩,⟨⟨Z775,Z3521,Z775,Z775⟩,(R u60 Z1385 60),(R u7 Z1971 7),(R u60 Z2664 60)⟩,⟨⟨Z925,Z4021,Z925,Z925⟩,Z1500,Z2158,Z2784⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2808,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z975 u148 148),Z4043,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1555,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨(R Z473 u66 66),Z2909,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1113 7),Z4116,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1695,Z2440⟩,⟨⟨(R u6 Z647 6),Z3325,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1281,Z1846,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z830 65),Z3613,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1415,Z2022,Z2703⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2830,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z997,Z4062,Z997,Z997⟩,Z1576,Z2317⟩,⟨⟨Z538,(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190),Z538,Z538⟩,⟨(R u71 Z1150 71),Z4136,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1725,(R u110 Z2477 110)⟩,⟨⟨(R u7 Z703 7),Z3386,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1344 u59 59) u155 155),Z1886,Z2629⟩,⟨⟨Z872,Z3691,Z872,Z872⟩,Z1445,(R Z2059 u72 72),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2849,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1034,(R (R Z4080 u43 43) u107 107),Z1034,Z1034⟩,(R (R Z1613 u64 64) u160 160),(R u110 Z2371 110)⟩,⟨⟨Z566,Z3245,Z566,Z566⟩,⟨(R Z1187 u8 8),Z4157,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R Z1769 u3 3),(R u121 Z2519 121)⟩,⟨⟨Z746,Z3470,Z746,Z746⟩,(R Z1372 u89 89),(R u70 Z1941 70),(R u60 Z2652 60)⟩,⟨⟨Z900,Z3823,Z900,Z900⟩,Z1485,Z2117,Z2766⟩⟩,⟨⟨⟨(R Z442 u2 2),Z2886,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1067 6),Z4097,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1649 1),Z2398⟩,⟨⟨Z610,Z3300,Z610,Z610⟩,(R u57 Z1220 57),(R Z1823 u164 164),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z786 u72 72),Z3546,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1389,(R u7 Z1977 7),Z2674⟩,⟨⟨Z931,Z4026,Z931,Z931⟩,Z1535,Z2234,Z2788⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2812,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z979,Z4048,Z979,Z979⟩,Z1562,(R (R (R Z2297 u46 46) u61 61) u173 173)⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R u57 Z2927 57),(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,⟨(R u7 Z1122 7),Z4121,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1701,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3352,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R (R Z1293 u58 58) u154 154),Z1850,Z2607⟩,⟨⟨Z845,Z3641,Z845,Z845⟩,(R Z1425 u124 124),(R Z2033 u8 8),Z2719⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2835,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z4066,Z1001,Z1001⟩,Z1582,(R u110 Z2357 110)⟩,⟨⟨(R Z553 u140 140),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u71 Z1156 71),Z4142,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1733,Z2488⟩,⟨⟨(R u71 Z717 71),Z3413,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1348 u59 59) u155 155),Z1895,Z2639⟩,⟨⟨Z878,Z3754,Z878,Z878⟩,(R (R Z1452 u61 61) u157 157),(R u57 Z2070 57),Z2753⟩⟩,⟨⟨⟨(R u65 Z409 65),Z2855,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1041,Z4084,Z1041,Z1041⟩,Z1621,(R u110 Z2377 110)⟩,⟨⟨Z575,Z3256,Z575,Z575⟩,⟨Z1193,Z4163,Z1193,Z1193⟩,Z1784,(R u121 Z2528 121)⟩,⟨⟨Z755,Z3489,Z755,Z755⟩,Z1377,(R u110 (R u70 Z1949 70) 110),(R u60 Z2656 60)⟩,⟨⟨Z907,Z3866,Z907,Z907⟩,Z1490,(R (R Z2141 u58 58) u170 170),Z2771⟩⟩,⟨⟨⟨Z450,Z2892,Z450,Z450⟩,⟨(R u6 Z1074 6),Z4102,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1656 1),Z2411⟩,⟨⟨Z618,Z3310,Z618,Z618⟩,(R u57 Z1229 57),Z1827,Z2568⟩,⟨⟨Z792,Z3555,Z792,Z792⟩,(R u60 Z1393 60),(R u71 Z1993 71),Z2680⟩,⟨⟨Z939,Z4031,Z939,Z939⟩,Z1539,Z2238,Z2793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2801,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z949 u67 67),Z4036,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1545,(R u60 Z2243 60)⟩,⟨⟨Z459,Z2901,Z459,Z459⟩,⟨(R u70 Z1089 70),Z4108,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1679 65),Z2424⟩,⟨⟨(R Z628 u69 69),(R Z3316 u124 124),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1237,Z1833,Z2579⟩,⟨⟨(R u1 Z804 1),Z3598,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1403,(R u71 Z2002 71),Z2692⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2818,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,(R (R Z4053 u43 43) u107 107),Z986,Z986⟩,Z1567,(R u110 Z2303 110)⟩,⟨⟨Z512,(R u121 Z2942 121),Z512,Z512⟩,⟨(R u7 Z1130 7),(R (R Z4126 u43 43) u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1715 u2 2),Z2468⟩,⟨⟨(R u7 Z688 7),Z3375,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1319 u89 89) u122 122),Z1869,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z856,Z3661,Z856,Z856⟩,Z1430,Z2040,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2840,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1019,Z4072,Z1019,Z1019⟩,Z1587,(R u110 Z2362 110)⟩,⟨⟨Z558,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z558,Z558⟩,⟨Z1172,Z4148,Z1172,Z1172⟩,(R Z1744 u66 66),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z727 71),Z3425,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1358,(R u6 Z1915 6),Z2645⟩,⟨⟨Z889,Z3774,Z889,Z889⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),(R Z2086 u43 43),Z2758⟩⟩,⟨⟨⟨Z425,Z2862,Z425,Z425⟩,⟨(R Z1053 u69 69),Z4090,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1636 u94 94),Z2382⟩,⟨⟨Z580,(R Z3261 u125 125),Z580,Z580⟩,Z1202,Z1799,Z2541⟩,⟨⟨Z768,Z3505,Z768,Z768⟩,(R u60 Z1382 60),(R u7 Z1965 7),(R u60 Z2661 60)⟩,⟨⟨(R Z919 u3 3),Z4018,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1496,Z2152,Z2781⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2805,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z965,Z4040,Z965,Z965⟩,Z1550,Z2267⟩,⟨⟨(R Z468 u66 66),Z2906,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1102 70),(R (R Z4113 u43 43) u107 107),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1685 65),(R Z2433 u107 107)⟩,⟨⟨(R u6 Z638 6),Z3320,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1275,Z1839,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z821 65),Z3608,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1409,Z2011,(R Z2698 u124 124)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2823,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z4058,Z992,Z992⟩,Z1572,(R u110 Z2309 110)⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R u121 Z3040 121),(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,⟨(R u71 Z1144 71),(R (R Z4131 u43 43) u107 107),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1721,(R u110 Z2473 110)⟩,⟨⟨(R u7 Z697 7),Z3382,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1333,Z1881,Z2624⟩,⟨⟨(R Z866 u2 2),Z3670,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1436,Z2049,Z2742⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2845,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1028 u5 5),Z4077,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1609 u64 64) u160 160),(R u110 Z2367 110)⟩,⟨⟨Z563,Z3242,Z563,Z563⟩,⟨Z1181,Z4153,Z1181,Z1181⟩,Z1752,(R u57 Z2506 57)⟩,⟨⟨Z735,Z3445,Z735,Z735⟩,(R Z1369 u89 89),(R u70 Z1935 70),(R u60 Z2649 60)⟩,⟨⟨(R Z896 u66 66),Z3816,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1482,(R u121 Z2107 121),Z2762⟩⟩,⟨⟨⟨Z434,(R (R Z2883 u64 64) u184 184),Z434,Z434⟩,⟨(R u6 Z1060 6),Z4094,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1640,Z2390⟩,⟨⟨(R Z601 u5 5),Z3294,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1212 u72 72),Z1808,Z2553⟩,⟨⟨Z777,Z3522,Z777,Z777⟩,Z1386,(R u7 Z1973 7),(R u60 Z2665 60)⟩,⟨⟨Z926,(R (R Z4022 u43 43) u107 107),Z926,Z926⟩,Z1502,(R u110 Z2161 110),Z2785⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2809,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R Z976 u148 148),Z4044,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1558,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨Z474,Z2910,Z474,Z474⟩,⟨(R u7 Z1116 7),Z4117,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1696,Z2444⟩,⟨⟨(R u6 Z650 6),Z3327,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1286,Z1847,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z834 65),Z3632,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1418,Z2023,Z2704⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2832,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z4063,Z998,Z998⟩,Z1578,Z2320⟩,⟨⟨(R Z550 u140 140),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u71 Z1152 71),Z4138,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1727,Z2480⟩,⟨⟨(R u7 Z704 7),Z3388,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1345 u59 59) u155 155),Z1889,Z2630⟩,⟨⟨Z873,Z3696,Z873,Z873⟩,(R Z1449 u157 157),(R Z2061 u72 72),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2850,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1035,Z4081,Z1035,Z1035⟩,Z1618,(R u110 Z2372 110)⟩,⟨⟨Z567,Z3246,Z567,Z567⟩,⟨(R Z1189 u8 8),Z4158,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1773,(R u121 Z2522 121)⟩,⟨⟨Z749,Z3472,Z749,Z749⟩,(R Z1374 u89 89),(R u70 Z1944 70),Z2653⟩,⟨⟨Z902,Z3824,Z902,Z902⟩,Z1486,Z2126,Z2767⟩⟩,⟨⟨⟨(R Z443 u2 2),Z2887,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1069 6),Z4098,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1650 1),(R Z2404 u43 43)⟩,⟨⟨Z612,Z3304,Z612,Z612⟩,(R u57 Z1223 57),(R Z1824 u164 164),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z787 u72 72),Z3547,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u60 Z1390 60),(R u7 Z1978 7),Z2676⟩,⟨⟨Z933,Z4027,Z933,Z933⟩,Z1536,(R u60 Z2235 60),Z2790⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2813,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z980,Z4049,Z980,Z980⟩,Z1563,(R (R (R Z2299 u46 46) u61 61) u173 173)⟩,⟨⟨(R (R Z500 u3 3) u43 43),(R u57 Z2928 57),(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,⟨(R u7 Z1124 7),Z4122,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1704,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u70 Z670 70),Z3353,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1295 u58 58) u154 154),Z1851,Z2610⟩,⟨⟨Z847,Z3642,Z847,Z847⟩,(R Z1426 u124 124),(R Z2034 u8 8),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2836,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,(R (R Z4067 u43 43) u107 107),Z1002,Z1002⟩,Z1583,(R u110 Z2358 110)⟩,⟨⟨Z554,(R u110 Z3198 110),Z554,Z554⟩,⟨Z1158,Z4143,Z1158,Z1158⟩,Z1736,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z720 71),Z3415,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1353,(R Z1900 u69 69),Z2641⟩,⟨⟨Z880,Z3756,Z880,Z880⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2072 57),Z2754⟩⟩,⟨⟨⟨(R u65 Z412 65),Z2856,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1043,Z4085,Z1043,Z1043⟩,Z1622,(R u110 Z2378 110)⟩,⟨⟨Z576,Z3257,Z576,Z576⟩,⟨Z1194,Z4164,Z1194,Z1194⟩,(R (R Z1794 u67 67) u107 107),(R u121 Z2529 121)⟩,⟨⟨Z758,Z3491,Z758,Z758⟩,Z1378,(R u70 Z1950 70),Z2657⟩,⟨⟨Z909,Z3868,Z909,Z909⟩,Z1491,(R (R (R Z2142 u46 46) u58 58) u170 170),Z2776⟩⟩,⟨⟨⟨Z451,Z2896,Z451,Z451⟩,⟨(R u6 Z1076 6),(R (R Z4103 u43 43) u107 107),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1670 65),Z2412⟩,⟨⟨Z619,(R Z3311 u124 124),Z619,Z619⟩,(R u57 Z1231 57),Z1828,Z2570⟩,⟨⟨(R u1 Z795 1),Z3557,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u60 Z1394 60),(R u71 Z1994 71),Z2683⟩,⟨⟨Z942,Z4032,Z942,Z942⟩,Z1540,(R u60 Z2239 60),Z2794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437587 ok2437587)
