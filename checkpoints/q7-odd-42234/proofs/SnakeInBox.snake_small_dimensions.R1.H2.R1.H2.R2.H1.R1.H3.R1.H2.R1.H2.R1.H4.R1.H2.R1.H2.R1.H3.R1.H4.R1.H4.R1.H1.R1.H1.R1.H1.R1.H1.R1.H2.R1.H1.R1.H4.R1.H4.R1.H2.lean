import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2443927 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141303419248833) (lf 286725) (lf 286725)) (lf 102815948431523) (lf 13356277955) (lf 15369789603)) (node (node (lf 1319057) (lf 3342673) (lf 1319057) (lf 1319057)) (lf 8855301943827497320592) (lf 6241755211) (lf 16175145189)) (node (node (lf 102815008776339) (lf 15704580202) (lf 102815008776339) (lf 102815008776339)) (lf 12953526455) (lf 14698569875) (lf 9298240007368016167116)) (node (node (lf 3422904355) (lf 138550948364346) (lf 3422904355) (lf 3422904355)) (lf 139100905971885) (lf 14832853149) (lf 2023603))) (node (node (node (lf 172037) (lf 3244301) (lf 172037) (lf 172037)) (lf 4094042157) (lf 1876165) (lf 128108474425541)) (node (node (lf 12013756563) (lf 1187973) (lf 12013756563) (lf 12013756563)) (lf 12282388643) (lf 15906611405) (lf 486447590205374506)) (node (node (lf 10537361557) (lf 14362484822) (lf 10537361557) (lf 10537361557)) (lf 33539064422427) (lf 423386199232135190) (lf 7449960527)) (node (node (lf 12148056227) (lf 136353804124246) (lf 12148056227) (lf 12148056227)) (lf 34638576148511) (lf 6510338135) (lf 66527500640313))) (node (node (node (lf 368669) (lf 3244315) (lf 368669) (lf 368669)) (lf 1433647) (lf 14027382981) (lf 495453140528185382)) (node (node (lf 10256777031044682629126) (lf 15301910628) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103915996881045) (lf 16040845519) (lf 1941613)) (node (node (lf 6375596059) (lf 100067638165556) (lf 6375596059) (lf 6375596059)) (lf 9224227824150619963546) (lf 423388948615282762) (lf 1974385)) (node (node (lf 12282290339) (lf 128658162139236) (lf 12282290339) (lf 12282290339)) (lf 860289795624386718) (lf 1843297) (lf 16980599003))) (node (node (node (lf 253959) (lf 3244337) (lf 253959) (lf 253959)) (lf 16040583343) (lf 120410416455883) (lf 62129454243941)) (node (node (lf 12349259924) (lf 12214255623) (lf 12349259924) (lf 12349259924)) (lf 9076653869361651925158) (lf 16175079633) (lf 132507057873125)) (node (node (lf 10805829789) (lf 123157516910646) (lf 10805829789) (lf 10805829789)) (lf 68723570810925) (lf 9224371956382669815962) (lf 132507057660081)) (node (lf 101166882275492) (lf 141300197728441) (lf 1153045214564941984) (lf 141304224653501)))) (node (node (node (node (lf 9518817198302440767492) (lf 1157561459784024256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204361715875) (lf 14161600707) (lf 15772442819)) (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (lf 3557187619) (lf 6241755205) (lf 16712081641)) (node (node (lf 981871590655615122) (lf 16644104312) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622839) (lf 14765670596) (lf 9298226494919463764140)) (node (node (lf 12013838499) (lf 125357211287616) (lf 12013838499) (lf 12013838499)) (lf 9298023808194401697948) (lf 16980386013) (lf 1859795))) (node (node (node (lf 1351813) (lf 3162383) (lf 1351813) (lf 1351813)) (lf 7315365933) (lf 56630687948871) (lf 128108474179749)) (node (node (lf 10537312403) (lf 12214902838) (lf 10537312403) (lf 10537312403)) (lf 1482805) (lf 5436465223) (lf 131407546245291)) (node (node (lf 12684894365) (lf 15033573472) (lf 12684894365) (lf 12684894365)) (lf 270248416591036442) (lf 1108007568553951382) (lf 132507192090855)) (node (node (lf 125906229436579) (lf 126458467762266) (lf 125906229436579) (lf 125906229436579)) (lf 4228309023) (lf 123710025195735) (lf 66527433523256))) (node (node (node (lf 1417361) (lf 3195173) (lf 1417361) (lf 1417361)) (lf 3154468903) (lf 127557309087940) (lf 127008828350631)) (node (node (lf 12282224791) (lf 15704563818) (lf 12282224791) (lf 12282224791)) (lf 846776247694688404) (lf 62128917192783) (lf 59930565189709)) (node (node (lf 14966595743) (lf 119858847760436) (lf 14966595743) (lf 14966595743)) (lf 35738222026805) (lf 423388398255423514) (lf 508967238280806448)) (node (node (lf 15503646887) (lf 128658296356966) (lf 15503646887) (lf 15503646887)) (lf 292768064666533920) (lf 436900847076180000) (lf 16846119099))) (node (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (lf 11215908654132681342992) (lf 129207314784459) (lf 1621357445551800420)) (node (node (lf 32437673631771) (lf 12886007872) (lf 32437673631771) (lf 32437673631771)) (lf 9076653868811560468630) (lf 5839151171) (lf 139104127639781)) (node (node (lf 12953329821) (lf 131953610063926) (lf 12953329821) (lf 12953329821)) (lf 106115557187741) (lf 53332555816989) (lf 9445818464107210014896)) (node (lf 127555698294950) (lf 7121298999747529801888) (lf 1859683) (lf 1153060609606779068)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 1053937981860438178) (lf 1613893) (lf 57731139264549)) (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 13758980293) (lf 1925227)) (node (node (lf 6241361947) (lf 12080783412) (lf 6241361947) (lf 6241361947)) (lf 1515701) (lf 14765555860) (lf 7584211051)) (node (node (lf 15235080355) (lf 136352327729216) (lf 15235080355) (lf 15235080355)) (lf 1564735) (lf 16980353229) (lf 16712130791))) (node (node (node (lf 581639) (lf 3178773) (lf 581639) (lf 581639)) (lf 15906218155) (lf 15503777987) (lf 1044961022799544484)) (node (node (lf 12147925139) (lf 12885991488) (lf 12147925139) (lf 12147925139)) (lf 33538661834773) (lf 14027448519) (lf 131407411765419)) (node (node (lf 14832607389) (lf 15436226662) (lf 14832607389) (lf 14832607389)) (lf 103916399648923) (lf 66526963769431) (lf 132507192058031)) (node (node (lf 125906229502117) (lf 138553095848026) (lf 125906229502117) (lf 125906229502117)) (lf 106115691372719) (lf 123710025162911) (lf 136905775456441))) (node (node (node (lf 1679493) (lf 3211559) (lf 1679493) (lf 1679493)) (lf 11879702695) (lf 15570960582) (lf 135805189808295)) (node (node (lf 118209782145171) (lf 16644087928) (lf 118209782145171) (lf 118209782145171)) (lf 279253966913945622) (lf 14027448525) (lf 68727060930661)) (node (node (lf 12819095703) (lf 128654940913716) (lf 12819095703) (lf 12819095703)) (lf 68723570860085) (lf 122610379350171) (lf 132507192107217)) (node (node (lf 8486322024707295297670) (lf 131957099724906) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691421881) (lf 141302345490653) (lf 8389492796))) (node (node (node (lf 1695879) (lf 3211591) (lf 1695879) (lf 1695879)) (lf 132503030849709) (lf 129207314768067) (lf 136905372803303)) (node (node (lf 50031738707987) (lf 14630838362) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023607) (lf 1761491) (lf 139104127639725)) (node (node (lf 8265006124671624773776) (lf 117660227125306) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100906021045) (lf 68725987057693) (lf 9445818463007429755056)) (node (lf 58827026554915) (lf 9445602264933327044768) (lf 6778806307) (lf 141304224751841)))) (node (node (node (node (lf 1597587) (lf 3326211) (lf 1597587) (lf 1597587)) (lf 3020251173) (lf 13758931139) (lf 486445941139456036)) (node (node (lf 10134659219) (lf 1105925) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 14832771277) (lf 59930564976683)) (node (node (lf 4093878293) (lf 12483436602) (lf 4093878293) (lf 4093878293)) (lf 16711688377) (lf 47834326425623) (lf 7584211023)) (node (node (lf 55528894341157) (lf 125358687682646) (lf 55528894341157) (lf 55528894341157)) (lf 4362592311) (lf 53332690034775) (lf 16577781943))) (node (node (node (lf 237585) (lf 3211543) (lf 237585) (lf 237585)) (lf 12684992677) (lf 118211393151171) (lf 56631493189671)) (node (node (lf 12147990677) (lf 14630821978) (lf 12147990677) (lf 12147990677)) (lf 270246767524986900) (lf 14966972619) (lf 8781713157805590528170)) (node (node (lf 2214846487) (lf 16643981329) (lf 2214846487) (lf 2214846487)) (lf 102816351084699) (lf 51133398278219) (lf 1080995317913796782)) (node (node (lf 56628540203047) (lf 131956428636256) (lf 56628540203047) (lf 56628540203047)) (lf 864796144299327662) (lf 1008928926708973726) (lf 140754200477880))) (node (node (node (lf 918828892453732484) (lf 3309867) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226795) (lf 58829979639883) (lf 9076843046387410583718)) (node (node (lf 12416376981) (lf 1105937) (lf 12416376981) (lf 12416376981)) (lf 105015777091735) (lf 132506252353743) (lf 68727060930605)) (node (node (lf 1318945) (lf 102266795671606) (lf 1318945) (lf 1318945)) (lf 35738221977629) (lf 8191345281055680184474) (lf 141303419363537)) (node (node (lf 15637880999) (lf 138554572243056) (lf 15637880999) (lf 15637880999)) (lf 141300197744825) (lf 123709890896033) (lf 141304224768221))) (node (node (node (lf 927837191354318982) (lf 3342667) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953460909) (lf 1053962173398212802) (lf 16712016103)) (node (node (lf 120407194837147) (lf 15301927012) (lf 120407194837147) (lf 120407194837147)) (lf 12416639157) (lf 14698602707) (lf 139104396091597)) (node (node (lf 6644080675) (lf 126456320278586) (lf 6644080675) (lf 6644080675)) (lf 106115557138589) (lf 139103322218715) (lf 6577340466)) (node (lf 10994736874783114616866) (lf 5570601027) (lf 7181459523) (lf 141304224555201))))) (node (node (node (node (node (lf 155655) (lf 1157563659344281792) (lf 155655) (lf 155655)) (lf 129204227498147) (lf 13624713411) (lf 15772475619)) (node (node (lf 1450129) (lf 3211609) (lf 1450129) (lf 1450129)) (lf 1466419) (lf 7315497035) (lf 16712016101)) (node (node (lf 120409073901723) (lf 16107044871) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184567) (lf 14832787653) (lf 9298240007368016167084)) (node (node (lf 3615787041520735256611) (lf 117660629778496) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139100905971869) (lf 139103053766861) (lf 2056419))) (node (node (node (lf 303109) (lf 3260685) (lf 303109) (lf 303109)) (lf 7315267629) (lf 15369609413) (lf 128108474425509)) (node (node (lf 7748434236364146507923) (lf 12080021509) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 8707854109071898132676) (lf 495454789460115498)) (node (node (lf 12684861595) (lf 14630469649) (lf 12684861595) (lf 12684861595)) (lf 279256166205636650) (lf 122609976533143) (lf 7449960495)) (node (node (lf 15369281699) (lf 138552827412566) (lf 15369281699) (lf 15369281699)) (lf 4228341815) (lf 6376087639) (lf 8121024600))) (node (node (node (lf 630829) (lf 3277083) (lf 630829) (lf 630829)) (lf 3288719403) (lf 15637995717) (lf 495452590436827174)) (node (node (lf 10671546515) (lf 15435874309) (lf 10671546515) (lf 10671546515)) (lf 846777897163571364) (lf 8781650092566125297862) (lf 62129722712165)) (node (node (lf 10805829787) (lf 102266661453876) (lf 10805829787) (lf 10805829787)) (lf 9224218816401005428890) (lf 423388948615282714) (lf 62129722695729)) (node (node (lf 15503515811) (lf 131956697071716) (lf 15503515811) (lf 15503515811)) (lf 1581121) (lf 53332555800657) (lf 16980598971))) (node (node (node (lf 385055) (lf 3309873) (lf 385055) (lf 385055)) (lf 8781505959783715651750) (lf 129206509478091) (lf 66527500755045)) (node (node (lf 12349341846) (lf 12214919222) (lf 12349341846) (lf 12349341846)) (lf 9076653869361651925142) (lf 8855446076609906966672) (lf 139104396091627)) (node (node (lf 12953329823) (lf 125356540198966) (lf 12953329823) (lf 12953329823)) (lf 68723570810909) (lf 1810525) (lf 141303419314353)) (node (lf 1044936280432230564) (lf 141300197728433) (lf 9445746397716005126304) (lf 141304224522429)))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 1204357) (lf 1204357)) (lf 129205167055019) (lf 15235342531) (lf 15772442787)) (node (node (lf 1812111379) (lf 3211625) (lf 1812111379) (lf 1812111379)) (lf 3557187603) (lf 7315497029) (lf 16712081641)) (node (node (lf 981886983818403986) (lf 16912449543) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953526453) (lf 14765670548) (lf 9298240007367613317292)) (node (node (lf 15235063971) (lf 126456722931776) (lf 15235063971) (lf 15235063971)) (lf 9298023808194401632412) (lf 15101304989) (lf 1859763))) (node (node (node (lf 1613957) (lf 3211535) (lf 1613957) (lf 1613957)) (lf 11879686315) (lf 12027664488512300269574) (lf 130307497435301)) (node (node (lf 12147925139) (lf 12482723845) (lf 12147925139) (lf 12147925139)) (lf 33538930286643) (lf 5302214727) (lf 130307900334283)) (node (node (lf 14832378013) (lf 15301640209) (lf 14832378013) (lf 14832378013)) (lf 279255615845777434) (lf 1108003719927611542) (lf 132507192090831)) (node (node (lf 12148121765) (lf 128657491050586) (lf 12148121765) (lf 12148121765)) (lf 106115691405495) (lf 123710025195727) (lf 66527433523256))) (node (node (node (lf 1679505) (lf 3227941) (lf 1679505) (lf 1679505)) (lf 4228243499) (lf 13960265924) (lf 135805726941383)) (node (node (lf 14429708439) (lf 16107044869) (lf 14429708439) (lf 14429708439)) (lf 846777897163456660) (lf 62128917192781) (lf 59930565189677)) (node (node (lf 10671579287) (lf 123157382692916) (lf 10671579287) (lf 10671579287)) (lf 35738222026781) (lf 122610379350227) (lf 508967238012370992)) (node (node (lf 127005338427555) (lf 131956831289446) (lf 127005338427555) (lf 127005338427555)) (lf 292768064666468384) (lf 436900847076114464) (lf 2072701))) (node (node (node (lf 1695889) (lf 3178821) (lf 1695889) (lf 1695889)) (lf 11216124826914795126800) (lf 120410416439491) (lf 136904835916005)) (node (node (lf 50029859676187) (lf 14362001415) (lf 50029859676187) (lf 50029859676187)) (lf 1515577) (lf 5839151123) (lf 130307900350669)) (node (node (lf 15100813469) (lf 136351656640566) (lf 15100813469) (lf 15100813469)) (lf 139101174472891) (lf 68725718605901) (lf 8892402629997261095088)) (node (lf 127555698294948) (lf 9445602264933595545776) (lf 6913040483) (lf 1139548160517701820)))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 1335431) (lf 1335431)) (lf 1053944579064430763) (lf 1459208065340948484) (lf 59930162520101)) (node (node (lf 3422773267) (lf 3252619) (lf 3422773267) (lf 3422773267)) (lf 3959840803) (lf 14832738507) (lf 61030211084363)) (node (node (lf 2214830101) (lf 12214255633) (lf 2214830101) (lf 2214830101)) (lf 16711622837) (lf 1761367) (lf 7584211047)) (node (node (lf 8338730055520019054755) (lf 138551351017536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244535) (lf 16980353181) (lf 16712130775))) (node (node (node (lf 1237127) (lf 3195157) (lf 1237127) (lf 1237127)) (lf 11879686309) (lf 14430101703) (lf 1062975421309026468)) (node (node (lf 12147990677) (lf 14362001413) (lf 12147990677) (lf 12147990677)) (lf 33538930286629) (lf 14966989007) (lf 129207851638955)) (node (node (lf 8117414157133615939732) (lf 15704662122) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399583387) (lf 189124053770326) (lf 131407411994831)) (node (node (lf 8412526040113556504708) (lf 125359358771296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691372703) (lf 122610245099727) (lf 141303956185273))) (node (node (node (lf 1417373) (lf 3309863) (lf 1417373) (lf 1417373)) (lf 12819243183) (lf 15570960580) (lf 9076870068535266394310)) (node (node (lf 118209782210711) (lf 16912449541) (lf 118209782210711) (lf 118209782210711)) (lf 252231819058266134) (lf 132505178595533) (lf 62129722662989)) (node (node (lf 14966579351) (lf 131953475846196) (lf 14966579351) (lf 14966579351)) (lf 68723570860077) (lf 121510733373595) (lf 132507192107185)) (node (node (lf 11879637157) (lf 136355146301546) (lf 11879637157) (lf 11879637157)) (lf 106115691421857) (lf 141302345490641) (lf 8389361724))) (node (node (node (lf 1433759) (lf 3162443) (lf 1433759) (lf 1433759)) (lf 12953460911) (lf 981897982156300482) (lf 16175145191)) (node (node (lf 10404224882845128286226) (lf 15033171975) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023605) (lf 1794259) (lf 139104396091621)) (node (node (lf 1335331) (lf 119859250413626) (lf 1335331) (lf 1335331)) (lf 139100906021037) (lf 12839366271999406604316) (lf 811091)) (node (lf 58827831894059) (lf 9445602263833815416992) (lf 7181492323) (lf 141304224751809)))) (node (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (lf 4094009387) (lf 15369543875) (lf 468429893160960036)) (node (node (lf 10403094675) (lf 139269) (lf 10403094675) (lf 10403094675)) (lf 12148170915) (lf 15906513101) (lf 495455339820105802)) (node (node (lf 6241361941) (lf 12885426193) (lf 6241361941) (lf 6241361941)) (lf 16711688377) (lf 423386749323591750) (lf 7584210991)) (node (node (lf 10773132750418740527108) (lf 126458199326806) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 4362592303) (lf 53332690034767) (lf 16577650871))) (node (node (node (lf 368657) (lf 3277079) (lf 368657) (lf 368657)) (lf 15906218149) (lf 127008023044291) (lf 495453140528414790)) (node (node (lf 1237015) (lf 15033171973) (lf 1237015) (lf 1237015)) (lf 252230719546621972) (lf 16040714443) (lf 9224444023324234301610)) (node (node (lf 4228128799) (lf 16644186232) (lf 4228128799) (lf 4228128799)) (lf 7010609527555859234970) (lf 51133398278171) (lf 1080995317913600174)) (node (node (lf 10846928735012479320070) (lf 136354475212896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 864796144299327646) (lf 1008928926708908190) (lf 136905708339384))) (node (node (node (lf 253969) (lf 3326251) (lf 253969) (lf 253969)) (lf 16040452267) (lf 58829979607107) (lf 9076870068535266164902)) (node (node (lf 12416458901) (lf 1187975) (lf 12416458901) (lf 12416458901)) (lf 105015642841239) (lf 15101206733) (lf 68726792429645)) (node (node (lf 53330676293663) (lf 105565330604086) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311925) (lf 9224371956933029675162) (lf 132507191877809)) (node (node (lf 15637815461) (lf 138555109113976) (lf 15637815461) (lf 15637815461)) (lf 106115691323553) (lf 141302345474209) (lf 141304224768189))) (node (node (node (lf 270353) (lf 3178833) (lf 270353) (lf 270353)) (lf 16174686381) (lf 1679437) (lf 1908967)) (node (node (lf 102814874558611) (lf 15435874311) (lf 102814874558611) (lf 102814874558611)) (lf 12416639157) (lf 14430134467) (lf 139104396091565)) (node (node (lf 2886000675) (lf 128655343566906) (lf 2886000675) (lf 2886000675)) (lf 139101174472885) (lf 123709890977949) (lf 2056439)) (node (lf 10994736881380318609451) (lf 5033746499) (lf 15504023779) (lf 141303956250849))))) (node (node (node (node (node (lf 286727) (lf 1157563659344150720) (lf 286727) (lf 286727)) (lf 129205167038635) (lf 15235326147) (lf 15504007363)) (node (node (lf 1712273) (lf 3227993) (lf 1712273) (lf 1712273)) (lf 3691421747) (lf 6241787981) (lf 16712016101)) (node (node (lf 120409073868947) (lf 16107233392) (lf 120409073868947) (lf 120409073868947)) (lf 1515703) (lf 14832787605) (lf 8855504637150434525356)) (node (node (lf 11208532131) (lf 119859653066816) (lf 11208532131) (lf 11208532131)) (lf 7084401006900703232156) (lf 139103053766813) (lf 2056403))) (node (node (node (lf 565253) (lf 3293453) (lf 565253) (lf 565253)) (lf 4094009381) (lf 1630279) (lf 130307497681093)) (node (node (lf 1220629) (lf 12080685108) (lf 1220629) (lf 1220629)) (lf 12550824099) (lf 1695823) (lf 138004750246123)) (node (node (lf 14832345243) (lf 14630920282) (lf 14832345243) (lf 14832345243)) (lf 279256166205636634) (lf 1108007568553951430) (lf 7449927759)) (node (node (lf 99517413499043) (lf 123159932829786) (lf 99517413499043) (lf 99517413499043)) (lf 4228341807) (lf 6376087583) (lf 8121024568))) (node (node (node (lf 9887797121271134814212) (lf 3211553) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288719399) (lf 15638077639) (lf 135805726957799)) (node (node (lf 12282159251) (lf 15436128358) (lf 12282159251) (lf 12282159251)) (lf 846777897163571348) (lf 1712209) (lf 68727060930667)) (node (node (lf 10805829783) (lf 105565196386356) (lf 10805829783) (lf 10805829783)) (lf 9224227823600260169882) (lf 423388948615217178) (lf 508967238281003088)) (node (node (lf 12282355879) (lf 136354743648356) (lf 12282355879) (lf 12282355879)) (lf 35738222010417) (lf 53332555800609) (lf 16846250203))) (node (node (node (lf 9961593105864873607174) (lf 3326257) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 120410282221763) (lf 66528037642343)) (node (node (lf 12349341844) (lf 12483354682) (lf 12349341844) (lf 12349341844)) (lf 9076626847213796245654) (lf 1728595) (lf 132507057873101)) (node (node (lf 15100813471) (lf 126456051843126) (lf 15100813471) (lf 15100813471)) (lf 106115557187765) (lf 53332555817037) (lf 141303419117745)) (node (lf 127555161342116) (lf 141300197728417) (lf 1153045214564843680) (lf 1153060609606910172)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (lf 129205167022243) (lf 15235375299) (lf 1876069)) (node (node (lf 3422724115) (lf 3309933) (lf 3422724115) (lf 3422724115)) (lf 3959873587) (lf 7315628109) (lf 1974505)) (node (node (lf 1286173) (lf 16912539772) (lf 1286173) (lf 1286173)) (lf 12953526453) (lf 14094467220) (lf 1957999)) (node (node (lf 11476983971) (lf 128655746220096) (lf 11476983971) (lf 11476983971)) (lf 9298010295745849426076) (lf 139103322218701) (lf 1728691))) (node (node (node (lf 188423) (lf 3244303) (lf 188423) (lf 188423)) (lf 11611234469) (lf 13893165251) (lf 1062977070778040516)) (node (node (lf 1220755) (lf 12483338298) (lf 1220755) (lf 1220755)) (lf 31339638579237) (lf 4058707078566841499718) (lf 130307900137643)) (node (node (lf 12684861589) (lf 15302008932) (lf 12684861589) (lf 12684861589)) (lf 105016045559963) (lf 1108007568553853078) (lf 132507192090799)) (node (node (lf 15369347237) (lf 131956025983066) (lf 15369347237) (lf 15369347237)) (lf 106115691405487) (lf 123710025195679) (lf 141303956300009))) (node (node (node (lf 1286277) (lf 3309861) (lf 1286277) (lf 1286277)) (lf 4228243495) (lf 127557309087940) (lf 135805726941351)) (node (node (lf 14429905047) (lf 16107217008) (lf 14429905047) (lf 14429905047)) (lf 1499191) (lf 12396644407632502292496) (lf 68726792478797)) (node (node (lf 12819095707) (lf 125356405981236) (lf 12819095707) (lf 12819095707)) (lf 68723839311931) (lf 122610379350219) (lf 132507192107241)) (node (node (lf 127005875298467) (lf 136354877866086) (lf 127005875298467) (lf 127005875298467)) (lf 292768064398032928) (lf 436900846807679008) (lf 68726792364093))) (node (node (node (lf 1302663) (lf 3227973) (lf 1302663) (lf 1302663)) (lf 11879702701) (lf 129206509461699) (lf 15638257893)) (node (node (lf 50031738724379) (lf 14362402902) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558581) (lf 6107586627) (lf 130307900350637)) (node (node (lf 123708011454621) (lf 138550679928886) (lf 123708011454621) (lf 123708011454621)) (lf 103916399665325) (lf 68725718605853) (lf 9445818464107209818288)) (node (lf 1400875) (lf 9445602264933595545760) (lf 7181475939) (lf 1153060608667254972)))) (node (node (node (node (lf 1597575) (lf 3260675) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 1614019) (lf 59930430971941)) (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (lf 3959840787) (lf 15906480331) (lf 61030211084331)) (node (node (lf 4093911069) (lf 12215001142) (lf 4093911069) (lf 4093911069)) (lf 16711622837) (lf 48934106587207) (lf 62129856897103)) (node (node (lf 1351717) (lf 119861129461846) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 9298167940976811278492) (lf 16712130743))) (node (node (node (lf 1368199) (lf 3227925) (lf 1368199) (lf 1368199)) (lf 12685025453) (lf 15503843527) (lf 1062977070777794724)) (node (node (lf 1286293) (lf 14362386518) (lf 1286293) (lf 1286293)) (lf 33538930286613) (lf 16040730831) (lf 9224444023324234498250)) (node (node (lf 1302559) (lf 16107044881) (lf 1302559) (lf 1302559)) (lf 105015911276699) (lf 189124053827673) (lf 131407411994799)) (node (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 122610245099679) (lf 140754200477928))) (node (node (node (lf 1679517) (lf 3162411) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 1663051) (lf 9076870068535266394278)) (node (node (lf 7896026205551422750854) (lf 16912523388) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 279253966913847318) (lf 15101206735) (lf 62129722662957)) (node (node (lf 14966841503) (lf 136351522422836) (lf 14966841503) (lf 14966841503)) (lf 68723570860061) (lf 122610245001371) (lf 141303419363561)) (node (node (lf 12416508069) (lf 138554169589866) (lf 12416508069) (lf 12416508069)) (lf 141300197744829) (lf 123710025113761) (lf 68726725247036))) (node (node (node (lf 1695903) (lf 3244363) (lf 1695903) (lf 1695903)) (lf 16174686383) (lf 1053955576194228418) (lf 16175145191)) (node (node (lf 10404368998033204142098) (lf 15033491552) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1405189058732695606) (lf 1728707) (lf 132507057823949)) (node (node (lf 2617548835) (lf 123157785346106) (lf 2617548835) (lf 2617548835)) (lf 139100906021021) (lf 15101305051) (lf 811059)) (node (lf 58827831861283) (lf 1597507) (lf 6913024067) (lf 141304224686305)))) (node (node (node (node (lf 873787397950718084) (lf 3178765) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234859) (lf 1679557) (lf 486444291670442020)) (node (node (lf 12013707411) (lf 1187845) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 14832738501) (lf 495455339820105770)) (node (node (lf 6241624093) (lf 12886089792) (lf 6241624093) (lf 6241624093)) (lf 2039993) (lf 423386749323591702) (lf 7449960551)) (node (node (lf 10773348923200854310916) (lf 128657222615126) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 4362592287) (lf 6510338139) (lf 1117028512710705334))) (node (node (node (lf 630801) (lf 3162395) (lf 630801) (lf 630801)) (lf 15906349229) (lf 127008023109831) (lf 495453140528414758)) (node (node (lf 47832446984211) (lf 15033475168) (lf 47832446984211) (lf 47832446984211)) (lf 270245118056103956) (lf 14966972615) (lf 9224435015574619766954)) (node (node (lf 2080595991) (lf 16912449553) (lf 2080595991) (lf 2080595991)) (lf 9224227824150620029098) (lf 51133398212635) (lf 1080995317645164718)) (node (node (lf 10847144907794593103878) (lf 138553498501216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 864796144299262110) (lf 1008928926440472734) (lf 140754200363192))) (node (node (node (lf 385041) (lf 3178801) (lf 385041) (lf 385041)) (lf 12819226791) (lf 12175256455500821782594) (lf 9076870067985174806694)) (node (node (lf 101165808402580) (lf 12080021511) (lf 101165808402580) (lf 101165808402580)) (lf 105015642742935) (lf 16174948557) (lf 68726792429613)) (node (node (lf 53330676293661) (lf 117659958689846) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311917) (lf 9224371956933029609626) (lf 141303419347177)) (node (lf 15637880997) (lf 141300197744817) (lf 1153045214564942032) (lf 139105067049149))) (node (node (node (lf 401425) (lf 3211601) (lf 401425) (lf 401425)) (lf 132504104607917) (lf 5436448843) (lf 136905372803301)) (node (node (lf 120407060603027) (lf 15436144742) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297269) (lf 14430134419) (lf 139104127590605)) (node (node (lf 3422871587) (lf 131953878499386) (lf 3422871587) (lf 3422871587)) (lf 139101174472877) (lf 14832853197) (lf 2023651)) (node (lf 96218878664867) (lf 5570650179) (lf 15772459235) (lf 141303956250817))))) (node (node (node (node (node (lf 286739) (lf 1157563658807279808) (lf 286739) (lf 286739)) (lf 102816082649251) (lf 13624729795) (lf 15504007331)) (node (node (lf 1204243) (lf 3277149) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 7315529805) (lf 1908965)) (node (node (lf 837756402579759250) (lf 16643981319) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622839) (lf 14832672917) (lf 9298240007368015970476)) (node (node (lf 11476967587) (lf 123158187999296) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401697964) (lf 15101305037) (lf 2056371))) (node (node (node (lf 1220741) (lf 3326221) (lf 1220741) (lf 1220741)) (lf 7315234853) (lf 56630687883331) (lf 130307766132933)) (node (node (lf 1243008891726479364) (lf 12214255621) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12550824083) (lf 5436465227) (lf 131407546245323)) (node (node (lf 10805813397) (lf 15033171985) (lf 10805813397) (lf 10805813397)) (lf 279256166205571098) (lf 999917328870719638) (lf 7449927727)) (node (node (lf 125905692565667) (lf 125358956118106) (lf 125905692565667) (lf 125905692565667)) (lf 4228341791) (lf 6376054863) (lf 8120893496))) (node (node (node (lf 1286289) (lf 3178789) (lf 1286289) (lf 1286289)) (lf 4228259887) (lf 15638077637) (lf 131407143526599)) (node (node (lf 14429642899) (lf 15704342533) (lf 14429642899) (lf 14429642899)) (lf 828761849185206420) (lf 53331750412365) (lf 68726792478821)) (node (node (lf 12819112095) (lf 117659824472116) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 414381199000682522) (lf 508967238281003056)) (node (node (lf 15503581351) (lf 138553766936676) (lf 15503581351) (lf 15503581351)) (lf 292768064666533936) (lf 436900847076180048) (lf 16846250171))) (node (node (node (lf 1302673) (lf 3277113) (lf 1302673) (lf 1302673)) (lf 62126769446957) (lf 129206375243971) (lf 66528037642341)) (node (node (lf 1269787) (lf 12885426183) (lf 1269787) (lf 1269787)) (lf 9076653869361651826838) (lf 6107619411) (lf 132507057873069)) (node (node (lf 123708011454623) (lf 128655075131446) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187757) (lf 68725987057755) (lf 9445818464107210014928)) (node (lf 127555698213028) (lf 141300197630113) (lf 1153045214430625952) (lf 1153060609606910140)))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 1597573) (lf 1597573)) (lf 837765199746654370) (lf 8338874188302428700867) (lf 59930430972003)) (node (node (lf 5570207763) (lf 3342701) (lf 5570207763) (lf 5570207763)) (lf 3691405347) (lf 14027432139) (lf 2040041)) (node (node (lf 4093878299) (lf 12080021521) (lf 4093878299) (lf 4093878299)) (lf 136902151184565) (lf 120960373522580) (lf 62129856929895)) (node (node (lf 12013854883) (lf 131954281152576) (lf 12013854883) (lf 12013854883)) (lf 9298023808193998979228) (lf 139103322218653) (lf 1126035161941164210))) (node (node (node (lf 319495) (lf 3326223) (lf 319495) (lf 319495)) (lf 12684992683) (lf 14430036163) (lf 1062977070778040484)) (node (node (lf 10537312403) (lf 12885426181) (lf 10537312403) (lf 10537312403)) (lf 33538661834789) (lf 14027448523) (lf 131407411962059)) (node (node (lf 14832345237) (lf 15435874321) (lf 14832345237) (lf 14832345237)) (lf 103916399648939) (lf 9076798001593970114710) (lf 132507192058063)) (node (node (lf 15369412773) (lf 136354072559706) (lf 15369412773) (lf 15369412773)) (lf 106115691405471) (lf 123710025162959) (lf 141303956299961))) (node (node (node (lf 1417349) (lf 3162407) (lf 1417349) (lf 1417349)) (lf 11879702699) (lf 15570878660) (lf 131407143297191)) (node (node (lf 118208171532435) (lf 16643981317) (lf 118208171532435) (lf 118208171532435)) (lf 279253966913945638) (lf 12396716465226540220432) (lf 68726792478765)) (node (node (lf 14966579355) (lf 126455917625396) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 138003676373211) (lf 141303419363565)) (node (node (lf 127005875364007) (lf 138553901154406) (lf 127005875364007) (lf 127005875364007)) (lf 292766964886405152) (lf 123710025212113) (lf 8389492828))) (node (node (node (lf 1433735) (lf 3342661) (lf 1433735) (lf 1433735)) (lf 106114751783085) (lf 129207314800843) (lf 15638257893)) (node (node (lf 50031738740763) (lf 14630469639) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136309) (lf 6107586579) (lf 139104127639757)) (node (node (lf 15101075617) (lf 105565599039546) (lf 15101075617) (lf 15101075617)) (lf 103916399665309) (lf 68725987057741) (lf 9445818464106941382832)) (node (lf 58827831877675) (lf 9445602264933595480224) (lf 6778806339) (lf 141304224751857)))) (node (node (node (node (lf 1335443) (lf 3293443) (lf 1335443) (lf 1335443)) (lf 3288703019) (lf 15369543875) (lf 486445941139456068)) (node (node (lf 3025491222364862709779) (lf 3219847) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12282405043) (lf 14027432133) (lf 59930565173291)) (node (node (lf 6241394717) (lf 12482723857) (lf 6241394717) (lf 6241394717)) (lf 1581241) (lf 48934106587159) (lf 62129856897071)) (node (node (lf 55528894275619) (lf 123159664394326) (lf 55528894275619) (lf 55528894275619)) (lf 4362592315) (lf 1826911) (lf 16577781975))) (node (node (node (lf 1630343) (lf 3277077) (lf 1630343) (lf 1630343)) (lf 15906250925) (lf 15503909063) (lf 1892455)) (node (node (lf 1482901) (lf 14630469637) (lf 1482901) (lf 1482901)) (lf 270246767524986916) (lf 13893198023) (lf 9224444023324234498218)) (node (node (lf 2214846491) (lf 16107315312) (lf 2214846491) (lf 2214846491)) (lf 105015911211163) (lf 1794139) (lf 1080995317913796814)) (node (node (lf 56628540137507) (lf 128657893703776) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309471) (lf 1008928926708973774) (lf 1153058410315186360))) (node (node (node (lf 1679533) (lf 3244331) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 58829979623499) (lf 8781695141208057757862)) (node (node (lf 10805764245) (lf 139271) (lf 10805764245) (lf 10805764245)) (lf 279253416822489110) (lf 16174948559) (lf 68727060930637)) (node (node (lf 8191210140627843104918) (lf 138550545711156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221977645) (lf 9224371956933029675210) (lf 132507192074417)) (node (node (lf 12416589991) (lf 136355548954736) (lf 12416589991) (lf 12416589991)) (lf 106115691389089) (lf 141302345490593) (lf 68726725247036))) (node (node (node (lf 1695919) (lf 3293515) (lf 1695919) (lf 1695919)) (lf 132504104607919) (lf 1053962173398221003) (lf 16712016103)) (node (node (lf 102815008792731) (lf 15301640199) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719541) (lf 1728659) (lf 132507057823917)) (node (node (lf 2885984291) (lf 125356808634426) (lf 2885984291) (lf 2885984291)) (lf 106115557138605) (lf 123709890977997) (lf 679987)) (node (lf 10994520702001000833058) (lf 5033730115) (lf 6913024035) (lf 141304224686273)))) (node (node (node (node (lf 1089541) (lf 3195149) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 15369609413) (lf 486445941139210276)) (node (node (lf 10403111059) (lf 1089553) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 15906480325) (lf 495455339819909162)) (node (node (lf 10805813403) (lf 14362001425) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 423386749323493398) (lf 61030076833871)) (node (node (lf 11611185315) (lf 131955757547606) (lf 11611185315) (lf 11611185315)) (lf 34638576148527) (lf 53332690034719) (lf 2039929))) (node (node (node (lf 368645) (lf 3195163) (lf 368645) (lf 368645)) (lf 8707709976289488486564) (lf 8486466157489704943750) (lf 468430992672604198)) (node (node (lf 47832447049751) (lf 15301640197) (lf 47832447049751) (lf 47832447049751)) (lf 270246767524872212) (lf 16040714439) (lf 9224444022773874507946)) (node (node (lf 4228112411) (lf 16912621692) (lf 4228112411) (lf 4228112411)) (lf 9224227824150620029082) (lf 50033349713947) (lf 1076488969238724782)) (node (node (lf 11745419427) (lf 126459138850916) (lf 11745419427) (lf 11745419427)) (lf 864796144030826654) (lf 1004422578034032798) (lf 16980599019))) (node (node (node (lf 647185) (lf 3211569) (lf 647185) (lf 647185)) (lf 16040452263) (lf 12175328513094859710530) (lf 1908841)) (node (node (lf 10738647188) (lf 12080701492) (lf 10738647188) (lf 10738647188)) (lf 7010591510958326464662) (lf 132506252353741) (lf 110016382146554406048989228)) (node (node (lf 10625756950164884652048) (lf 119858981978166) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 68723839311901) (lf 9224362949183415074970) (lf 141303419347153)) (node (lf 15637881009) (lf 141300197744801) (lf 1013431976714698912) (lf 141304224653533))) (node (node (node (lf 663569) (lf 3244369) (lf 663569) (lf 663569)) (lf 16174817457) (lf 5167996997) (lf 16175145189)) (node (node (lf 120409073885339) (lf 15704342535) (lf 120409073885339) (lf 120409073885339)) (lf 12953526455) (lf 14698569923) (lf 139104127590573)) (node (node (lf 6644097059) (lf 136351925076026) (lf 6644097059) (lf 6644097059)) (lf 139101174472861) (lf 16980353243) (lf 2023635)) (node (lf 129204361732267) (lf 6644392003) (lf 15369789635) (lf 141303956119745))))))
set_option maxRecDepth 524288 in
private def p2443927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc0c17e891d164a24425d1c081019a0c240714ba180d6019c2bf85890b752e7e042808101c603942918b9d8a0e112a5cdc4f1010a236c450843714be112c0688415003a28cc150878e97331c3c2f9863a972f0a1415b4b9581ce150a5c9c29f06792e360528b8c9723020417582f116da24525c7c0cd14a52e36208850c971710442254b89810a020c3b787df0ed52e1e3448b858f261ed25c1c6670f45295652a844a97030c1c3dd4b7f8d82185a5bec43712612dee4988085086e19dc2284b79850a1de25bbc6770f692dd6371873e96e702045b8c0cd0602038a5b7c08105d62db606680e29467236c450860514652dae04082eb01c52da61a387d296cf10942254b658cbe114a5b1c08100ce236c06a82fb01c92d860418307162d2d7e2f686c30c312d7618382e496b70d1c3f54b598b42171a5abc1cd0cb12d563e085790fd12d4e041865f03d52d461428b3a969f0a341684b4d81060c1c0f54b4b8cc61e8a5a4c083039207825a3c65f0f452d16274880c96871fd43f64b418d8e1f4259fc28d0ef12cf63e087e496770e641674b398f860cf259bc5ed0d86199c30b4b3580122144407c897101d2cce0ae882b90560192598c28505a12cbe38e863c965b0d241e44b2b85e60a1c1a482b696531b045244b278cf6194a40ec81d0089286e3b58936901b203450d4b2586b61f4a591c1ef03ea150c2a080ed01e2116c22b8a14964317b4439c6c70c2d0e2644a8872870f0e240298386963f13cc2ad4a938fee2c7453d86f915252c763f487e70b262b2a58dc5eb0bda273439489d296330bfc58bc1c903d129ee1bf8a7a962b126c24b862c9627072c32c4b118e62072c32a4b0f85fe0b82586c741086e2782584cb091617163437e87e496132a5c3f287e70b1e29ea583ca3108e52c1625080590b1e1c2257fcafb0dfa1bfc57f4b03918a2304580c5fb0c612bfe512805915fb0dfc3f44afb8fca1f9c1be8a2495f31f042ce89ae944b16145124af7862e2bd60b780e295e710d43294ab78256128455b4af184fe0faa577c4170c612bb617987a695d7141c2294ad783820b92550c4210a212a460da82ce918f231c36388be949b08e402c489d8bd206d432a47ad919e29343d68ad705d61ef23d6ca4d05d6233c05d88990046008444e8a910ef61e043ca87910f5a229c14282ed115e1fcc46982bd068e0d4445580e307be0f9c19e81eb03d2061c12b81d0913b293417588a3113a233c5268a9185d62b5c3dd4a4d919e2934453879515d62a82526ca4d15212bae52688a3004600841848a8f114d2ba634787bc949b2b5c18a87bb113b1e0444e801f016e2934573c2c504720b1a572c79314e52b8e0d78ae18d0218ba56fc4e114b92b762fe878e950b0c2c542482f85320d94161481b80ca206c4174adb8f2a1ee256cc35106492b5e32f86790d0a230c53588be94c7298c4554ad58f161ada55cc4f915712b4e37a805895a307141744acf860e2a82548ca9111452b36210862c95971be455b4ac98e262b1e2f5863a8c7f17ac31f4ac58bd61c4c330863c95470eac5514ac383921952560c43314a52afe21b8652957b097403c4abb8ce21ed255cc5a90a512a063c98a80956f1bec02c4ab586321ee2559c4210c61190e38e86429563161c557c41d0a112ab614682ce95571a3c3da4aa990ba20f644a883c907f225c41f4aa7853e0dac19f4aa584fe0fc2551c29f05c52a8634787ba953f14243c287e4953b108c02c4a9b8f2a0a5c17e82e295330d343e94a978dfe016254ac3190f6d2a4e2c887e49523008c0108a8f850a0aea546c68f14e92a2e3e0855a94e71a3c5394a898b2e14a2543c5b50a5d2a1613f83f2950710c45074a818d1e1eda53fc02300420afa53ec27f03d129ee1be805894f30a5c53bc2f905c929d63c987ba94e70c4c3dd4a718be629be38e863a94db16242844a6b8bd60094011861a94d3159c3e94a6785460a8400e4a6586061eda531c28714c3008c01082ba94bf10dc5294a5d8842114a52dc6e90f7e1f9a52cc4370cb1295e2f9877894ab109431d4a5389e214aa528c2970f2a0bf41724a4f850e0d4415b4a4d8f021dfc285850d058a04c4525c49d00b129262f58618948f0ddc02c4a31892628c2522c24303ed290e439889510d52906318862f093e1bdc02c4a35897e28d251fc20d0d7d28f62f686c30d3928ee39486be947317b4363869a946f1b1c5054a3584c201e2519c607003928c624a87e4945f1e34198855a945b02fc05e8a2b836e06e4503ca07001128a619f81550ab5289e082855a944b160c02c4a2386ea2842510c2a5054e007250fc6b70d7e08f424a8058905720ac40fc0451023204440f4a1d8e1e18f250dc80b0011286630484710d79285e304860b0039285600480451016225440e4a138cce1862508c6f10dde0162507c78b0f0227e2506c6d114170d6c3e84a09886e1492235c46b081d281e032880f112e20aa502c82b00c9280e20284030d69280618280e293ff070c32c49fd819a14aa4fdc6650f4927e60e4865893ef199c3d249f583420b1a4f9c0b70a1927c617887a693df19943d149ed884206bc31849eb929e19944a949e985e6256a4f3c4210a1127964f1895b05e625024f1c2ef05e225124f0c9df138a273433089d693bf277c4df86651385277e3318667139527764cc85311365) (ReplayFast.packedGroup 6 0x305614683a30649304e0e682e8982301540298704981f13cc2bf87e907772c7c2ab823d024628c402c43b9886a1962173c3bb00e60ee216fc2e70f020b7a561c79915852d5e303879916ad30363ba863a98170edc51a4c098b26164402c4c078b1a163c02c4c0587c20f541704c0382aa0ef2600c6630f492ffe1468393059d2ff60d1862e957b00d455e4bfb804e00ac2864bf98cfa18d25fbc23507092fd6143828512b12fce278850a97b717ac2f689c8905322544144bcb880611d25dac027025a2b2a5d3c0270056143a5d0c59917de2aec023893b126224b419885630a621e8c49f893b0cbe199c5ed893692330a1c15b40478b3215fc48c89370662011c2898ac98d122dd251dc6c70f9d24661988047126224fc2898a21178e24b42f586d114762464533c4110c2d28ee02389310662144c5648a218cbe2dd248cc08516cd0ce63308616808f16642bf8bc70cee2e9c30185990f8a1e4431188a111b6158c49f84f30f1e0ce45108a67008e1eec18d89188673180c3e28049009611c42b0804706722e8451d870a975b15d42cc4ba78cee1e442b18abb127e1ed45d387fd123a2c945cdcb9b12212e9e4998abb127e24dc3628a178ac61f3a198c5990afe24fc2b18bf31222285c5d385630b322f2c49d862312421e4c27c852917ea149404180811142236c5108407080215842868331066a03641f48b251239285e2b18599179624ec49f862312421e4c27c852917e624445fa8085010601a402488a111b601ac02580c70f1e28cc50b8bc7125a1c2439f8bad176a286a5fac7c9174d2fce5e58b9b12752fc63dc87bb0d12201a5e5c92117961e6c2cc84f90c462eaa5f7c57512512f2e5e5862317a52f2e4988bcb12292fb634681e897972a6c5e587a497d717f43164bcb8cc62f2c49646b38d660d12050c7130e2224c43018932808f019c02380a1020d2fa6387863a94cf228446d8a6697cf0a5c3c74be58f362eae066852897130a7c3c74aeb862e0fa255dc57f0b332f344968623175616244948abb1276166449b866715d624c42f587130f4614c4490863b13f6109454d8bbf0f362452575cbd316ee24822ccc62315d616645e989208b332bac3398abb12762eac2c489290a6224942cc84e7010a146c212845095d71a345758b75810a236c035845108a6105421f4aeb8d1a2aec49d8931179a24b43318bab16ea1fdc575891c96ef14c43d14aeb97221e9255dcbab15d62f345bb893715761a2c5bac085010601a40358b8916ea1dc255dc79115752f8e1428be189ce2f7e2f5877896ef24b40428b7716f724c45ee842517bd2dde3c88b7695d72eac5e6892d0c461fbc49b8aeb124213c43c98525084a2f745bd4aeb9756162449489250b3a021404084e717c2109429080bb01c6037c3d98aea97c302145efc68f08a12f763308ac897ab1e4433b87ba97572f344968623010a0204023804b0ac624fc2ca85e517aa2f5c5d54b198cf62c625ebc8010ff6247449d866b85e62e443354bd58c4602140408047009616542f28bcd0ac62f5449d8bd70cbe24fc5e6892d0ac627dc331893712622f6e3e78bd9810a020c36086c70ed61ca44994bd5927e2f544964bd78c4602140408047009616542f2893f179a24b42b187a512762f563fd8baa97a713c4504c79714112dbe54d8b6f12292f461c882e0979f17f43e3878e979b1a1c5e44bcb8cbe2f225bec0850cbe19945be8450979310840428452978f0214210868508a52f16336862c8cd719ac4884bc38bfa2f0633f8acc977f13c42924bbd86922eee14382b8977317b430c482d905a01925dbcb4708992d3e1d18b4e976b158c4998bb38d8a1f3a5d7c0a505712e863c6847114320ce42b04b9b81020c543ea4b6b832a18625b1c0b7061a0392335c2f116d6245406280b716c5188e311806b00ce16f42ba85be8c4719ac5d78623150224ea311c66b0c4624545d0893f0ac62a6c5cd4baf8cd62e8449f856305d62ebc49d8b9b973624dc52ec9f714ba24b25cdcb9b1763197c3d24b9b810a020c5cd4a5d810a1e9432f8a5c975f1e4c3da8685125a2eb63448bab926e2da636887ce8cd7188c5d0856300d6019c2e885bb0a9a15442a78b6912761e4c49f89190ffa0c6449f87bb0f9e24dc03580690d821b44362892d126619ac2fe8ba98e7a1ad248cc06900ce24741df87d3068e0d6c1a6891112322e7e14c833e96d317445d0879f100a0c5c5cf4a9b81020bac17789110fab02dc0724623974224fc2b1862312761f541758b91123a2a6c041808116d20fca3eac7d5126e2e8449f86231276158c04280830f4a197c54d8b9b8ee22dce36087ce9537188c5d085d116e620123eacba1127e158c3ea85d117362a6a5d3c919174b0d443e94b9b97360bfc48e4b9b964a0be44884a9b8106020454d87d30f9e0d1c36283f3126624743e3834d12312a6e3cd84f1010602043e987cf068e1b4436283f3125a24cc48e85fd164a1e3c14b89108fab188c49d879b00d6019c2dd854f173624c433287a505d62e7a311c79b174224fc278856300d6019c46d88a1174a1eec3dc85d10b76153c3448937100e2e9c14b878f0c460d1c1ea8a9b01a2285c49986c50fa9188e32f88db11420b1416180b1032a188c50b892d16be24ca5d3c93f0106020448887d3068e0d441f483ab12312e965d0893f0ac6)) (q (ReplayFast.packedGroup 6 0x146a684c5ed12a1341e4a98713129d34164a8871112a5340e3e087e90fce1bfc5124d018ce62afa67fc5fd0c5d2bf60c6820e95f72bf45088afa99fb039c2ad4cfb89f22f9257dc7c115f533e6389898a95fb1f042c28afc95030c6c54045f98bf21de267bc60b0406306267ac34902b60f22679c14907dd33c600a801100693226210850e981f1b4c265874487771f043f483bb0fc92e9e25c8bca94631f042bf87e90fca08f42798ba7181e33bc09680591462157c04d8c8899df13cc2bf850a998702946614ced8e52194a675c4ef102527f63cd89fc99d324bc47d882a971b186c5c682ba975713c45d54ce78bf23396276877899c70d2415c4ce18bfa1b845e04b8f8f362e3a66fc2f30f4933765e98a5f157e13040a985ba99b71bcc3b34cd9819a0b8a583c7bf0dd22c1c60487e4960f1bfc2fe87bf0fce08e411786330d6e1af420d84bb160d335e33e862e99ab0c6c3de4a658f2a2992669c5fb159933463c582e2999f0a1c666c4e70ef1332e468893b1976274a664c0a7102a20da663c79506121ee2662c0f11429330e17582b8998320d44104cbf80fe01ec2e64cbd8bda1de265dc7bf196e164c2c88a1114f61f9a492c925002a0044009888899730a1c3bc483f907e03ca65bc7bf0fca1fa41bf8a10907f20fc5024cb5996a26942d18996996b16742d0899495f32be44dd4cb383fe1aea658c4b3097a1142657cc93081614aa656c20d15a532ae05c8379058932a64b386c712c5329e03580670b75329621186329947096c12f81929943072c32e4c9f938a2d044e94c9d841a316c35b4c9b98b61ad264cc6730ca5325e25e84b9081d3256028804d0b2a2e9a649c037006614aa648c4bd087d2cbe2f98b2e991f26dc2b389aa991b0e5c1d1895a99171c3c34d4c89829e041a439cbdb10e5321e2f68616921324244e886c7138531f6260873d18d701cc2de45b98052009c16345b78b7201d42db4c4380e201b42de4c1389ea18243c74b09883a112a553c15301a92436302865292131b1436889c0920b1824305801c92031434097850891fb034417148f9917214c445a48f58806106447248f1974a1f3c368894c91db252c4a3853112a923a601b80350cb9239635a870b11c71ad411886be91bf1fdc63548db8ff22c2200ec8cd003922d645a88e891b322c447248d59152238a462c8d511bd22e645e88da9143234446c48999192226244bc8a5112d22564628894912723044494891915a2242444c8b91111227e3cc8c12910b0eac553487791422212434c89f10ed007e00f8868849f00a46214079849e31f200ac01500f1004e00980788023004403c401d920a0072474c8ed00392396474801c91c7238c00e48df921a007246dc8f500392366484801c9133240400e489791be007244ac8fd0039224e47c801c9123239400e488991e20072442c8db003921de46c801c80df01bc00e406d80da007201bc037003900d601a801c90d3226400e407180e20072019c033003901164348044801321a4004486590d2219242dc86910b5205e444881690ab222443b48199122206240ac8911029204e4498812909f224c442484b9126212a41ac8931069212644b88489067225c4194827912a2152411c895109d0116413804490432084022481990460112004c8190011205e40b8008902b205400448139026002251fc60b0f8e28fa569c7c715a528b60168a2c945700bc5154ab781022ada56ac7c715a9202e011880a8c8717cc3214c858f861fa2574c31d15d1302e01b8c0a952b1a1454a4c138542304a641c31d01c531ee3cc8c7a982f1e6460b4b118c0e2c42589c607162532062988aec954f1f0c55340c1805a0302135c07d04d5057e03d815e814f0084053426980fa09a20cdc02303350676011819c837b00bc0de41bb805e06ea215c0310855104e0128412899b01fc26644cf80fe133a517c787145d31fe3418a74988708b46214c7d810631f25b0c67916c1297e3cb8a5e887f00dc21f44e3810a138a522c217148928d601b8a3481ab00cc06a428181060a020b8c08102e1074601a81d094331f1450c41b3805206ca5e5c4911795202e2f585f50bee00240ce880b112a211a63ec22b050131ee14f8c1698f3015c1c74c778a621e9a63ac46f0aad31ce17787a698e311bc35e4c6f887a1972636c16f0bcd31ae3e1836b156e0fca634c16907e5319e26084b30edd31963b484b50ee1130e23784c2957f1e5c55f4c63862e0faa630c41f0c69317e0b783e898bb053c19f4ab78fce2adc3f44c5b8dca1b9c02c4c5994221f9a414c20506790196414806498af08c41084c558ae2314e1b187d298a3046c15c4825808a22244124c4f8b463136273851a989702ec169480f901e0022624c2eb0f49204613480451022217a56acad50679311e0228413104221b6449886c848f091c12282ce988b082c19e4c43830e06ca620c18f031a0cf261fc5670f9d30f634387ba98771b143e84c39868e1f4261bc22d067930d60db85f70c7930ce26d85de986306540f54c2f841a0cf2293c77f0a4d30b617787a49857104430d4c2982d20392613c2ef13ed309636887d098471b443a34c21900213843b74c1f885a105c2274c1d883e18b2569c345067a048c50f47038dee2b4a380c70100ae1c0a60dc6190c3e17bc2094c198f8a1ada60bc1c905c1) (ReplayFast.packedGroup 6 0x144342804e80a3002c006800f118a1d8446888ad112e229401580291a322fe445886c11415013e027802b00a200a43834b018602317a3b0c00f001a002c3b088d91602370400e8b030f45190638986409b83229417f86811b8d2c0645282ff1b82003c006800b1baa23e23b0c8a5060a00ac0148b011bba1a040f5876108a52c06006800b001e37bc44b8b01112a0bcc4fd801c9bdf22946d9802700520be4163424d849a37ba0bec17d02ea0ada6f7c245078d2c060158029160132560448a1491530dc416448a59b66009c01488a9114a2a0618882c6915b36cc013802906260b1a454c8ad116222a4013800f001a002c176828515020e6416880bb01be05646f7839311221e143e187c9192937be4548a81050a22b445882ed009a009c16880bb1bde037a1abc357056e087c1e34def82b205c40a38143115a22c445482ed1b66003c006800b07920e4c1a38dee9be7082c1a24df1909606726f7c33f112137b613083be9bd70d6c1e34b2d8f861faa1c9c2ed07262cb26b6c02b0d1a372a540c00f001a002c6b68a811189377e30887a4950335fc2b188ad164a22c2456c00b001a003c6ef88c5115a2a044684ddf915a23443e58ddf1bd30134015802700a214346bf84f30b29379e3fe86890f792bc63458dc6915b22b46d9802700522bc44528365059137963888a3c9bc71c840324de189121f3a6aac3611aa9375618b8dd495e32bc44548de10d1a378a6f0c2ef001e0034005801d13ee23043e5804f0056014401486870e0f18d438385fd0c61377601580290d0218d2578c00f001a002c57888c49bb313cc2874af191520bbc007800d00160c5c578801d16061e92578c8ad06d60034014827f1b8e2bc40f08675075a0742578c7f715e122b645488ad1bba3784007800d001622846ec88c49bc70c5c6e34dd9801a002c0078dd9112e0bbc1d1828d004e0c5c16880bb01c12c063378b0097f713c45fd4de1801a002c0078ddd118a2a063f9802700160c6c54080e501c2058c06a4ddd915a37846ee88a49bc32e942b18d7e9bbf1ffc18c8db98f7a1a24007800d001636e26eecdb3004e00a418682c69bb70fdc22e4b038cbe00ac01486670cca2c0a6eccdb3004e00a41bd82c899eb0bac0f04395872a33d26ebc27304c537560138d829ba707141d882de9ba3082c35b4dcf8e5234026e6c7a71141371e0148dc69b9713842294dc982aa053c1a04dc784fe07aa6e2c5ef0be220326e1c04f0052079c0f58251050137060138d0c9b6f36dc00e4dbf863a1eea6dec35b056d36ee1ad82b89b7300743428679118236de11288949b6b0394070814502e134f62278d3d08a536ce3c68bfa9b63089400e4daf8972157a6d6c199177136ae37686eb00b136a618a8da7816e0b126d2c05500a61c22204c409096210fa6d1c38107060162525c7e70fca0e041c18a4a949b1f9c3f2862f026229326d0c37306ea302402c849f0fc928c6518857f0fd21f941b98375093e01626cfc4e108a13676200843e9b3708c41a14d99867e08bc1a24d978286177a6cac24902f607da6c9c5e90f1235f430b4d918c32363e3ba82b69b1b11fc20948b99252004c00888b899db180c6764a9786c21b743e84a6b8be20a243bc42258e2619842f586d11492185c5358ac50f9e1f4454b8747044a05d42448245023a207c412885f109a09a4505819a9b17072418381e69a331ff468c4a9d8a1614340988a9c948f32ac5234d898d0e113a50ec5f31439361e20e8d4e9b0b004c00a80329b0705bc0724d818e5219526bfc027005614426bec4110a1135ee2c48575136108660bb821903f105e60bc819c9af31c4c54b4d7781e203b40534d7582de17826b9c23d070935c627985750a1535be2c787e89acf1b0c3a24d618cca29c265bccb70b1e359a57fc5b10b5e33c254bc07f00fa1d2a37ec6fd152d23266b089ab11922bfa6b2c1270bcd35866b085fd0dd200a401586328c47188c6b24d6d804e00ac2c485108c47020404286230bcd35ae2c48bf29ad305bc5b84d67996e31641be8c069acb020404285e498b31efc62c4aff8f822bfa6b1c5790b5217826b0c7bf14b60dfc46d4d5f882235762f68d5b8d86185a6acc57509e6279a36bcd571ab220742b786d70f9d35662b883550fa5355e1a98d558db21f425adc56316b5334e3368cd28917132c24587449aa7039c1944d518842353e27885089a9b13cc2bf89e698a31efc6284d4b8922157a6a4c6830c5d351e27884f31969351634487ba9a871e443ca89649a830384071812702e134fe5f089889a7b12c42714d3b868e0ae269cc0a50a15349e69385569a6f1b843164d35906a029a699c50105461e3a695c5691a5534c64e985ed138934be1508d2d8c161e3a695c0ed0a8534a62a184810a912afe2fd8abe9a4f053c2af4d2588aa1ad21a7c287069d2afe3368abe98a31ba43f5434f869e3142691c3530fa2087419143a5874e0e945024d219222004400a8013112d347e278850c9a3b04ac0724887819a1e6c171413d8ace2e92048c13d012203d22b9c5731032221a68dc0131141330666080a69a3319f45324d178e3a273256dc79b019a0b8c52982df05420a8c284840100690c0e1818ada9a2b142c689c56317493446210863497571e6c5d54d0f88421432686c0cd01c1342e279850a8b4f106c284451b8b4e))) (q (q (ReplayFast.packedGroup 6 0x191c49846ab8c9224ec30185fd126224b41128663126e1aac311864912762f5c3d246ab8c0624c42fe892d044a24dc304860b10ee192449d8a2112421e243c1877d010a020c65385090a16026c04c855f14a61aac35784430ed53816042867f0c4a114a5ecc0490096180c2fd8708954f21f42674a338da2185a324c0470f12021404180490a162f645538607146619dc0588451036619240f24aa797b224b45538937010a2dea5ecc789008e279a553c789008e1424042808300d201ac553892d0bf617f431086251c352a9e55387ef127e1ff43c480470a161a247028a3317b2385a702c04b0f12011c28484050c1a1a2455387fb0fde24fc3fe850b010a020c034804900d62b247028e1710ee182c3848e1b8e7e1daa70bc93f123a01a4033806b0162282c6904e058f121e0c3be80850106019c03586c10d8e1dac49986af0c1621dc04d80990abe16ec2944bc9820a157a58cc6831b7d2a9e3be8aaa9443144c042808100ce01ac51089311c0a14c44948623179224b45d08b190bbe197c33387a10b7e24dc30f87f5123a24fc70b8e19154e02646b84e198106072418281e89c2f0204034806700d6038c06f8311060a029469089151c2b0a146dd4bc98cda2f222d3c4f50b4d384e07280e30132035232dc77d0cb538463cc878e9c0b28844988e050cbe2c62702ca211262144c042845108a610043d380830102019c17580e301ca026406a8877039a07a2510c513010a0204033806b144214c44948e05125a35642df85990bbd288628987a30c6e2882707c0b70a1538360e181e49c17186c3ba82ba9633144c041808100d2019c03587a505d6039407180b7015a348406a82f316322472704c4511b3a114a703c85303753816331808100d2019c03587a50f460bac29889290c462f5c49b8225127e1fe4072891d016e0bcc6904e03869a2562700c27f0ed137fe3ca868b060e1eda6fec37105320cf26fdc6c30d3537e63e3820d0d79377616382c3025a37726fbc299058637d61b6836f00b137be14d86011bd30b1c161862f0c6204b424f8ddd847a01626eac3430aaa1af26e8c4a102620162675c4ed19d5373614c8da6921b1e5c21b8a5f1a02196c48680c70c0e00d26e1cdc30f86163c6038acb1b8f0dcc3f3483f8a92150409f8111107d370e3e187e90fca0dd45654dc18f7e28441c187e89b7313842ee4db78cea36ce0e386549b5f24540098011002a23526d5c7f704fe1dc230fc4e11002179a012c0250046187a447c045111e1b7a6c7c6131b1d368e2798daf163d368614282ed059d10262298409089d292e1a383ce8017002c5254a31801628c26c5c00b1b41291e0058a469b0b002c6d14aff80162bfa6bfc00b1b091bf600586fc9a07002c6d54c598016316265dc00b197529360058a4c953b002c54e43bb80160eea678c00b1a052b6e0058ada95f7002c57d4caf801633c2583c00b160d32760058c9c995b002c656406f801601ba621c00b1885326e0058c9a80db002c0364033801600ca038c00b00e100d600580349927002c6494037801600da474c00b11d1316e0058cae956f002c55b48df8016237a604c00b18111c0e0058702980f002c6034ad380162b4a623c00b18b52c760058b1c960b002c5824acb80162b2a549c00b1525236e00588da94f7002c53d4a2580162892520c00b148101660058058943f002c50f4a1180162842511c00b14450fe63bc87cf18aa0fe42b78c469adb02d42854d19892211ca5fdc00b0f021e2c01a80370cbe19945fd4cf58b12331e3fa87e49607199c5814cb7845a083a62fc0b705952fee32c8894960706bc4494af186f60f5c09581270fd21e1c1624ab986160faa468c7c30781233633388c199ea1e9245ec2f113ed229618982c48607138c225402b80161fe465b402985fe0eac63d4027832e0a2415d400f85fe0b7a006c7ff0605002e014800f001a002c6bf8563004e23143e7800b001e00340148027118a00ac46086d1119a35b46f480279afe003c006800b0b122fec47c88a5004e2342452c00f001a002c47c8c5f11a1009e4528309004d1eae3e386030e6a37421aec6dd06ba1f4233cc14b0211176e3a885e2809b1ca43018675158500a6007800d0016229401483070bb500a601588c1114a003c006800b00521e543cc88a116962252014c7ab009a00a4007800d0016373401588c1001e0034005867915e236da3d5c04d0052003c006800b118a1eac5818dcc8f571eac34788d08f57197c01487aa9163139c55c45b989b21d9a026c029001e00340058dcd114a003c006800b0f2a013445e85b9118a1fc43dc45b9809a22f4006800b001e16e444b88b11b721fec00e802b141a2302026c5c1004f01340138db49573168c28e45db91421e9c014c00f001a002c0148cc7112900a6175800f001a002c2ed88a1114a00a455c4cc7801e003400585db114200ac5a588c08bb70bac2ed4c5f914a0c0c3f98de88bb722940268027198e03940708d7f028a176c6f487f302e12c0e3f987b68b7336cc2dc4679914a00a433c8d8a957307245a381e6915b155c26086b48ec3094c1404707860201460668aa2809f033455c402b805600a43b088d1009e014446686f317f101463b088d1009e22943ca874100a21c1c3db87f31b851c1e3b088d1060e2292028c7610d062342027c76111a2) (ReplayFast.packedGroup 6 0x38de3be877f1c4538d617887a49beb011c6fa4e33808e369c1638a471c6308e4098838a9c5f08f411d82ca9c5b011c50886b68bb71d3c2ed4bb7808e1e641728659176e195262ec15518b938ae02385870b160162714c57d0abd389e35e86b504b6083a41cc6b51c4e1aea419c8331071389e3058e2584b2083a2c2c0470b0616146c28c589b83011c6e087e495f7011c3f98afa9bfb0c64650895317aa253c6fe877d0efe1a3c3de87f312ae08944a68e23808e10844f3862d0c622404250823b00b137f618c8bd5129e32844a987b9187a1fcc6fe4e21896e101c239446d803611b41084a598cf6296270fc0d105d138760d18ca29c370a9c152889698b7052c62d4e198d8a254270bc66d0ca9381621985249bfb253411289569bf7200470048479046211a6fcc16f0bc9374e34687709b7f033c0364db787460a3416b4dad818601b26c6c22512a5175602385d502da311c3b64ce9838a2c3a65bc09301e532be0e181e6994f12f455e4ca18632379a642c943051a250263fc49308e9316e04f810697df011c0088d7e867317ac19c4be9895e123c2714bd9838a0b825ebc171024e03825e6c12d071d2f1e0238013002a00444624bb782a228d25d6c25f15912e8e06985289593011c56448738d2221ca5c8c6cb1b5923f63be8b908e730a8c47e465b808e048402c46578cb6195a39bc73700ee1ce247ac40511e92e864618ce8973717b46fd4adb89e22b6a5c8c78918b52e263988db6970f181c65048fd8f3623f25c2c7c31bf92dee3058df8809f1e6c0274b7585fe374a5b7c3f71b192bf612b8afc96c7061c65b4b61889e12c42294b5f808e004c008801511292d4e02380130022005446c4af395e623a60238011002a004c4744b4d82a60ba25a4c1c913992cce05680a2957b011c55e4ac9802632ba55dc8090fd12ab618e8c7e926f1e5449b492d86d63212023c047179a24b254dc3a3155929de1ad8a6f85da2e5a510c2a50f1d24fe0ad8b3292770a5c3cd80cd14ed24de1848c3c926302dc540492986a21f42490c3991b4124761b887ea922b083435b47d5816e0b22169c1c105c105d618887d481030a1416940698be205d430c404b8cce2d7a024c86f0825011e023893b009624a402487a30f4a14c45b7892080930204034891d0c1a012432f8317122a2d4a040c069123a02045b14047808e01a448e8a6f12622a6c49b8225127e1fcc5108793170a2fcc6a787b901b2110c5294a9b8ffa2e1c5644a6f80d2247452ec31b17a916663608b6a81070884135406980d2166432f80831276198c70c8930810701a43ca85990cbe18340248307169a020c53981b2922b020c0d949118bd618f22ccc9110b3224ec48a8a218d1e2dd248ac59912762e8c034491180d22d842cc893a917b1b1c2f68b410c320d1c0ca82c28c471db434488048107020c0f5818503d102160f581e9030a06ca034c915009624a4042806912760bc43d287a70cbe198c298893108a210dc490406980d224dc345891507322e6c0418da1036a01ae18e81e880d324540428069117a24ec3c88b7a80d3245403388bd1275019e3478dbe8097012c49f862300ce24ec3ff87fb178e247449b892d044a24c43c88a0d14e62442033c081175a02142ef806700d601a42df8a2117222a6c48e8d69122928865d68081010a177c035806700d216fc27889e7125a288421b8c01126128860428bb108a1286e14282b893f31e6c5c448f5883623d2499c73d1831233617882d490ef0bfc60b466b869a1f42025c6230fe2012c49d464988e2155a312c66f13f1012e3fa804a83b31f043f54069810a02040ec85de8097189449687f9123a24dc025808300d201240358a5d05d60bc41798915122206bc0f58b49052e0b0c0f0865f12621cf43ed87e106e206d457e8b2f0d6e24ca0ecc5a903b1189649b87f9123a199c2ccc66b0f490cc6205843e8447088c1e341d9944224820c5c2e903b20b8a025c789009624fc55d850b0b3210140c5860b015a21da0c5c933119a24840c5808508a210dc4988425066224b4324893b0cc617a4537418b919a24843c4804b127e2aec2858599080a1df42218a53013221dc0c581910d1a1892466c649144224ea312c331125a192449d8083119a24da2ccc04b127e2aec3c48508866317ec49885fd126617a404283310cbe188433f844b126e10945f443318bf624c42fe89330bd20214041833108a6114431284250c761c343878a1a866317ec49885fd009624fc324893b010a020c034806b0cca24dc3798e1a8097012c19886370bf62e82198c04b0662144c035893117ae24b42ff843f0c9224ec2cc808508422eda5ebc6491276012c2cc8b4a8d5f04141a145998b320cc42988bee8097192449d87cb17ae24b402586630cce24c449b8bd90d5d012e3c4850900962f5c496840508222df43be85e90c2e1b4436389371266180c3058877013214a43468b7497af1e244f34b7d8f12142a355c6db0f9d028636386188097192449d8a2112421aac4998bd71252012c49b80a116fa1b143d187cf0b861d12025c6ab010a020c034806b009624b42fd867f1c0a386a025c6ab12661f2c024804b0c1a1b1c38486af1b252f5e35589330c9224ec3e587890092012c311850913ce10444968709166e24dc5eb87a50d5f192449d80850106197c331876b08a2)) (q (ReplayFast.packedGroup 6 0x134e2788e5113361e2432f84f50cf2268c114897109ee134c45a49f589e22acc4cf8e5113361e2472b877f0cbe1954394899d09ea19e44d1822912e213dc45a84e5051a1de42f6899909a7334c21086c10c6224a40d4894687a713c44fa895d15c2260c61283b109ee13d445a83b300262acc4cf8679134608a44b884f3132a0f4c4a3813d174a265c2b1880109b231b21e9c4f113ea25745708983184a0ec427b84f5116a0ecc00982eb1566267c33c89a309e626543c6877f1772369c1a38c0507a6291c3e98a6909a6158c2f38996984b13c44fa895d05d613dc27a88b50f1a1dfc1694ab395661e942788679134608a44b884f709ea22d43c6877f0f120bac4fa895d17720b841c88e55128e0d44143832303da064c0d18c249cab1e3427884f70cf2268c27a88b51b4e02dc1a382c7035230966128998977313c44fa895d09ee13d40e088b493eb0bac27884f709ea22d43c682ef128e02dc4fa4ab389e213dc27a88b50cce26640d18ab295c313c427b84f5116a0bcc4a381a11cc5082610480128cf313c43c68bb91cca260c33c837b0fa919e62788e6513062ee4570899f0cf2266427b84f5116a1e343bf8789128e395417582ef12ba0704587819303da37944ce8cbb07ba0782732c4f10cf22664570899f0cce399466f89469ccb13c45dc867913322b844cf86670f4a398e3c68e64977313c41148971032a398c4a38bb91656260a5dcc4f109ee13d445a8bb9033e30225dcc4f10cf22664570899f0cce1e942788e63128e13dc27a88b5030a065433c899915c2267c333878d0f0a1dfc3c482eb05de25745878e6707aa1f9465d86c117722672733c7eb0d8229244cd867b176d398e27884f709ea068445a4e5589e219e44cc8ae11bbf27dc4cf4ae189e213dc27a88b515c21be45658ddf128e36140d08e549bbf13c433c89990f0a2a4c4c1822912e213946ef4ae189e21e1454989830cf22664114897109ee13d445a84e515c230242828e631bbe251a731c78d034a0e041644ae189e21e1454989830cf22664114897109ee13d445a878d09ca1fac1a38ae11bbe251c7318e6585d602dc1634e63872e0f24730c15902e9377e14382f31656377c3bc4ae1832a068459589468cf313c427b84f5116a068c278822912e2139472f8947050e19e473086e9133a2b8452b899a95c313c433c8e610dfe08a427b84f5116a1e343bf878915c2070c0c94ae1831a2b841094e618f0a1e243f585030c652b866518e168cf313c411489711cbe251c14384f709ea22d43c68789068e19e41bf898315c2267c71f899b0386064c0f6839706452b863798ae08cf313c472f89470f121bf433c862f06fa260c32f8cde9cbf397c1c083830cf1397e3c687850592395428286fd0fd5396e1a1814d021139563c680b90591393e1b4836700b1370e3f58ca586ea2e5e1b9805897131fa43f283750df92ace3c4865f156519e63c480590dfa32921b2c7f51b8508a611484f109ee13d445a878d0f0a1dfc3c483650cbe39444cd867912ba395c32a86591caa12fc727899913ee267c5c48729002626745cb81930402396c19f80f700b2107472ec4dd08a5396e2788785068e2d044d18375159630243f280590eb210742294b97832a061c0d0833d128e0d1c5cb4e4f86ca197c278878909ea13dc72788b49cb3068c3184e5789e239444cd84f709ea070c45a4e5589e219e44ae83651ca2266c32f84f709ea22d43c687850efe1e2432a86590e1a28d41d7814d130639540c981ed041a08044ce8e571566266272bc4f10f0a13942f687790d3a0a1436086c7128e268c604891c9cab06540c38343068e29bc0d089468cf313c41b28e511336197c27b84f5116a1dfc3c481cd16ae195460583650cbe13c427b84f5116a39444cd8b570f1207343bf8655097e13cc3c68785113e39540c3833d068a048c33c4e558f1a1e246518e5381922fba728c65f09e213dc27a88b50f12198c4cc8e4f83462aca1b2c7a5045313c41b2895d05de08a44a3436585d613c427b84f5116a1e343bf8365128e0bcc4c181c11c9b0eac170436585d613c427b84f5116a1e343bf81c105ca02dc721422985d60bc44c183651b99088e11482229c97042402c814d06e6080419e4dd1815a142a023c0471ba137760238ddc9bef011c6fb4dc3808e370a6f7c0471bdd00ae023802a8017011c0054a31808e28c26c5c0471b15291e0238a469b0b011c6c24aff808e2bfa6bfc0471afd1bf602386fc9193011c4644d03808e340a62cc04718b132ee0238cba949b011c5264a9d808e2a721ddc047077533c60238cf0960f011c5834c9d808e3272656c0471959326e0238c9a8027011c0094011808e004200ac0470029237e02388de9813011c6044703808e1c0a605c0471815301e0238c0695a7011c5694c47808e311a5dac04717692c760238b1c960b011c5824acb808e2b2a549c0471525236e02388da94f7011c53d4a25808e2892520c047148128d60238a3480b3011c02c4a1f808e287a508c0471421288e0238a229c9319cc39784350cad391e2f586630c2d2db61828b6c9c8b011c2c0857d00b1390e3c684f509ee0b1c0d080329c8302dc094812b1b4e1e342854e3f85e627ea71ec0b71c6502862f680a09c7708e40d94cd9860a336268dc047002a346a71cc7c50d6937a602381af1bd1) (q (ReplayFast.packedGroup 6 0x22665e388931642226276fc5b30f3600540088c928cbb1e6c2948bbf17de034421c80368c47309427981df0822197c1de82e704c2097477986231dee110c76f87950a16041c75487830cba11847078ee49dbf110c27984110cbe3b2c77c84611dbe105428580b100dd3be63cc865d0f063be277bc0770b7a1e6c221841514a6034403743d985ca0bac1ec46238d1230941de826104a60b9c311825d03be3bdc77ccea9020e35c277bc4f30822197c3c3877b07b20bac28582e501323bd620a806e8c47111c3114c2580ea3092779c4f300ee01cc5e58ef18ab23bbe083850a9ddb25dc4bf89f712f93bae18882c49dcf16ac7734ee98022007276dcedb11413b9e00a80111a363b6e44c8893166e007275fc2eb13ed27a64f4896b05da26424f4c9e313d10f663d28ebe87af0f641eb41078136041a1ebc3d70bcd356e48487d0970f273411289d683bf077c6128013170e1f2476d8d5a9dcb0cdc76fc9090c2e1f4476bc98906b625326adcb870f923aa419681df01fe3094009825304b2107402c819f047d2e1e0ef8c25002610845c34c2582aa053458f85590f8a2f2a5c3cb870c161f142ae4b878d1e01cc12e82591dc6005c0ef8bcb1dae2e1c27984111dbe197c279850b032a1184612861b12ee26fc4e0899914e2356c28a8779016e0a1c4a64c258f8221cc0ca84610b52186c4d98d5b033e3092771c4f3002e3b7c109c78304253b5e2798ed70ab12e1e130807309e6005c2218b870ef63b7e28581071d5139c64848e71138d3b6e305855c840f081c0c94e7193aa1b0c4ec455d84c2096435b45598ab21e142ae42138f0e064a0efc1df09e61074109860b0f8a11bc35a8e710aad084e03a807707820ef427980170426368c76bc1070a15084e03b84f30a161e0c15081c105fe084c0cf8bb8820f048408342138326084c0f04ad9850e2b6276ac5dd07be177a766c4f90f361492763c7c114f61faa17bc37905ee0b0a75fc9d3138a2c844ed430d861a369a439c9d3138a21cc4ed4d5b88c2356a68bcd1713a5077e34681de9ab7186c76b4679862619e2611c7110d352f6e766899883bf1a3c0ef446197b627042f989be866f27644ea8d5b138d077e34387c91b46077c2aa84af066e17742ef83df1d7d0cde27987c91b460cdc19681df096e155423080ff00b23b7c23787eb0822197c33d8ec7033e08fc132827918463b5476289569dab242476d8ed49dc326842d089ba9dbf01dc03a85250f360efc0cf8edd84f208fa0efc7c91b460cb43f580ff066e13cc2088b7b0aae16cc2d5841d00b23b2c32f89091daa19ec0cf823f04ca077c13c8df718463b6e3d187a511da2774179822513153b664ee89c49daf1e8c4e24ed593a2321c4e14ed38fd61f941b588089da308944da4ecf8382064a766c5a113651e763ce878e9d9727644ed89d5166e271a764cec112a93b1e3e481a11b46107419b80ff1bee01640ef823e9d8b27644c989c71d870bcc4fb4ec19282254c4a689e313ed308e4e689d3138a275c4ed870f18453afe3e484f30ab60cb43f5868f10053af611489e69d770bac17782e51b5d3ae63cb852a844308842b94eb78f9e1d1424285729d6b03fc0968342945728ac1674eb389f235b26d8cdb1112537e612e83be8d77052c04f80d48d731aec3c186b8993b1f1c64e4d6f900237e2513c663122119263e284ff0c910e862808a26873f0e7c1d08a0491b71fe46b788da9d63125c24e85e69d5f09cc1d883f09d5b09fc33a81e89d570e0437d87e691530a644544ea989e6368c5e5855e975f2ebc2874cf18afe13cc67887e50dd21bf4091812d1b46157c5e5850e9d4f06846574ea5893a0de2751c4e10bc93a162088e849d431e2c1634e9f8452383a74ece97016e142c24e8c091b0a3a6e0d582ca9d33032c5f74e97816e347a70bc5fb1c2d33160768cc49caf10dc72b490d8ce6243274ac5fb0cda388a749c14f053e0d1462e822f04213a460528bf29d1f207441e80f295672acc5f24e8d8fd20dfc37e4e8b819a003a744c35118753a1e0e282de9d0b158c2844a838cf62a0a741c5d10a113a0613981e09cff032416f4e7d86b60f22312c5fb0c4939ae21e83b3076239aa73dc2ff0a5939e61d5833e9cef072417f86751ceb2edc43b4e7384a61db2738c4c102aa0984009421384f2084a735c0131cd539be42588209cdb0a5c17c8c169cd710ec21e8011006d22d600a8011002622d2734c29705f214b222fc3f508bd33f654c83250ac633f2140c1e903ce08cc1404e67852e0be45ec4e6580b2108c2844e638c0e18140194e578cf6195a72ace2b0a15394621985269bc71cb40c7c2750ed506260c7818903c932562af8557029e16f23b1c7231bc514b60e4879905c9149e293852c8ebb1d8c3ae823e86f30de41bb8058984b17044ee84f10a12142c20e8bb9816a0162588c4f315c32c7c2ab80ff08d20162423c35b049a0adc1ab81bd108e0672523c3990bea291a559c531045120a63e3837310510f4e58e83d30fce1f942c88d84948f0d6c1768285059e0b445928a0b06ae0ae40be811b091a32524fac58b188d19e60d082c289a71fa43f283d38df23612114c4f10cf2268c1e987a513ea25743bf84f709ea22d4559899f0cbe39444cd8b110f12395c32a872f00261ca44ce822912e21e3426989990d8e19ac4c183b3161d) (ReplayFast.packedGroup 6 0x2e963d18ed9174a23b2067cbbf1966149c3be878108de033c5f781ff1832097c77880c700dd3bc60cf8192819f01cc067873d1df93b9606f80e1062e05c2771c7c50aae11bc2858ef51dfe3ace039873c974b3acc5d286d11c8e25e2540c1ab15013ace4be8ba512a521ce368892883fb13cc0fe43539de2071419bc30505c107f634684110cbe07f42b1887283fb3acc73884110cbe14dc0fe85c10cf611847658e33066e185c3e888bf125625dc4e1811d06a63ada6bfc1ab058507f63bd8411088619ec20e850b1dca2efc52985b50b663c2404c8d7f037e02d402c819f03fa3b8a772c65f1dc93c564b1822512d13c4e112898e9e2327a47644f0f9252252a768c9b31da226e2759ceb31d523be42854f0d92de0e644ac4f0b86a20ca2784c52b0132324a783c60b04123062782c60b04061af2781c059041e02bc0374f018aae3be42af4eff8f8a156c77a865b01363bf667b806c990b2fd46424efb8f823aa46778ef9829e041a77bc7c11d653bce62482e09de300446bf8ac905d13bbe3cd852a95a31e6c56849e393c627a44a04ec592ee0e5c4c44eb38aae3bd403a8bca9c6738cc3898711139138ce4e5871d13a1069634781a495eb1b144c741a5882a0692439c67b07ad1abe3cb852487b31e9416cc96305de25320efc29f1c21077610286bc834b10840ef85750afe12743468e450a0e0b643e484110cbe19ec0d283ab06ce09e41ec8ee5040a2bd411f878b03ba0d0c35d80e087b339141b3857f09e61f242b183d7040a2bd4305877d0f161abc64941a58afe15d4722858109e6158c1ec81a510e62bd4305878b1c660efc0a881031d6538ce039817101ca0bac6eac7a5170d21ce73888731d921f3c76243d98aea16041db83d89b272f4c52f85b317dd19260aa8648834b1f2414c8df5065a08b40d2834302060414638c06f077d0cb614c832c95eb1f242ae820518321af4237873c9467153471c84c10e7920e62bd80588c4720e431187ce94071e0414d829d192520e65d2864592a62ecc4a8454b85f60b0a261c12f02620b2216cc68705b10bde14b82f68783064c037433585f63bc216cc1df1b261f1419a81550a9a20e416c8a030982005216ccd930f8a077c19a854d107205547228c710a0e15d42a8854b1baa16f41e08c4309822bd435c80a316c608ac16c82dd03c10cd66ea8d9303be12742218411088e13cc2ba85810a0e15fc72284150d1a0cd434784c302a2051c06f44c385ce15d42bf87c50ac6197c1e0855d0bd21e2c18b8e330c8a3b7c2618977146625f276fc9bd16ee268a261c7a3174a23b219ac4c30f8a01d40398eef0542182c67b83350f1d130e3e28563098609841de8c71118a0044237856105fe316e62d80e0918b224c76f88c498e31f1410180130c1631c2261c56309860ec41ecc17107b13bbe0a8814d00da0a8c05144c3898633dc5e3801111263b7e5b4801c9d9b0d441a689449d67028c0364dd59b261f140ef84431baa05542a685b310720f045f78e738f36294a6eac4f91b261f1422185251d9a149c3be81510aba0f026c9c68f1b25368e1bc82c49b27077c2bf856308221a3473887cf1d95352e1308e7299671494293877b18b6158257ac2a1054601c23aac9bd0a62268a324c075029a2f2c2b04645938a276c51989d687af118419bc3371ce21f3a0efc42103bd0cd6322873c865b37d416441df87ae0cd43e284f303be1fac1b98375065a352c02c41df984a0f5c3248cb3179213cc19a81df0cbe107420a889300e223143aa85bd0eba1a2433b801d044a2d7a3aec03300e213cc68d87a505d6383c0718d2102de0bcc5a94755979200cc3e28edf192623f41df87811d66016410283671ba9192661283d7066a1f140ef84110c920e845888b1f00de224c0388033006e081419687eb088e2f1c2938755183217a43018b5f044a00743448d1b0eba36e477b4755806e00cc293806f00e2197c57a8d1b1de6177c2ee83df0eaa200a3aec65f1b26186c36881950eba007257ac6890cee1cf21ebccb3066a309427987c51dea0f5c0088eef1b450f5e65981df184a0f041de84f3088e105476f803318860f5c57a4ef7802a004432f8ef29deb13cc777855a9967077c19a84f30f8a09845018ed497770bac3d2897f177625525c3c9c5170e276a41cc261196620e2773c41f00b12c863e483a11642155a5e4c0110972211e3e48501179105f60be88469d1325fc4e989db13ae3a244aa48e98e7623a244cc97f12aa0a1c19243358d0e0cd2311c97b0d8a25f2202c28706920c921ecc0df05b2039219ac1df0822197c2798c250c461f247548105065a1fac5908557066a0eb41ec841111323b9a1ecc5b308090cd627986230f92077c75481051642155c19687eb066a309432f83d91dea0efa779c8f90f450f663e48411076a0f6444cc5ab080b005444c43d989e60f643ca878f080a324c62143d988220f64773c41518850f662d9879b157a2fbc1ec4b219796100c0384623984a188c3e08ea9020e33ba311c1df0c461a346128b21078213cc20a8ed59ba201ba590cc2508220ec45908ed5001a3b9a778c297058d3b565908c251daa1044347865f0cf63b9276ac3b109e63b7a590cef1184a2c845e584af1da93bc61d88c2509e6104432f867b0cba1a3c772c46110e60cdc3d189090c2e2772590c4f31de1))))) (q (q (q (ReplayFast.packedGroup 6 0x104432f868d0842105404e83d70f9215fc722832f0f16182c6cc81051de90cbe3e481dd040a154c2378a2f1b320cbc1a04c2f8d8e26225e4c22f0d792e5e7278340945f0a9410083449267130439d48ad8f8a064244bc7c514651ace13f82ff07d118a64a28399128115563f58419172d02c620a80b0892325ac1cc89908783071413143a184f60162199c4b309821db20c8c4ff1a4e22b4519801481631a3c0c8867b09e602743e480b1034a197c1d085550d1a12441e08629108e157c037807106661cf435c44918cf6124434681a5013a06441d085550f921acc31487eb108e3bd2359c19109e622b433d868d034a02741d085550162197c62145558f922dec2aa88c48c531e2c3e485550d6518861528c2e89230e840c8867b09e602c404e81a50cbe188431488ad0d0231041e0ca2f09221f245178555118a22b41978345040a082c02c812d112e0f045e4432f854e0cbc037893298831f246208c438f923bf42aa833f054e386c79188a098830a941068c41032528be3e4855f06661af2462c2a51e051d5e62185bd0783054c05143a1832219ec279809d0f92069420883a10aae156c5708f1f08de040c10287570d1a0f0419e82a5114201bc46243c1840a040c3e483a1145e08e41e0860b1de91d5e04e81910f9213cc57082050c423064314855708de19ec788823f0eae095439e4f11832202743e484f30aae11bc2ad810315c208143108629074219ec517867f0781064634681909d9706fc13148c192aa274c4ed8991146e27120c8c67b0d0e027479284f30f9202c40d28191174e157c07f8ecb0fd602743e484f3034a02c433d86871e4a06445d3855f01fe3b2c1b988c09d970a943e484111d96356c1a3833d0402230620e805883230a943e4865f1e52080419e8373046a0d9c5c381910efa3bc40e08f110f4906465c3819f0cbe1e3c0c888c09e531f242ab855b092203fc02c4f2792ce0e644c64f2589e6027405881a50cbe2c845d38847112f228444b8f238f4a00cc01a82eb05de0b7c46a4f2182060d1278fc4f3013a1f245708f1d86e61faa78dc7110e8d3b6e2088eda840f0a9430382068397072c00948e98f020a94037807100da23a278bc98b07322592781c20d068902c604e87c9034a0a64058849d0a0e39146fa8c37065902c6781867709e6142c04e87c91e0624740d280b101723c6c14c841d0d123c5a78dc2990c4218a4211878f0f6237da78cc9890d8e2632781c09d0f9224740d28f190ce60694781809c840f070c1034f0389e6142c78180b101720a643e48411083a37d402c833d040a080476d4f1989e6142c3468f03016202e414c87c9083a3c5e6fa8059067a080477a4f03816202e414c87c90cbe18a42118df71bea0164175833d04021e944504207840e004a77ece391def28cc39e4c6b80ee31aa77ac06f00e201b46d84ee3844a25da76fc1cf05c10276347809c9dab13cc7808ea917963b1e03a810697531f1451988ad175138663e98ecd12862c944b741fd9d9a07f44a1448595922fbc16f42218d8a30ec5d987110e8e1d1408e84850441027e04f80329b2f38644a94a8789f22a1a67cc9610b422572624c39912dd22b63e288ac9777016405a8e54915b11bc45641ff83fe09bc11f4ba5806600d40074b3399f2263a2a5c2970a952a2e11a838c943b31241f8490598fa155a04ec687013923663e2846f0b56155a1e0cc19175a0f0439e4895864604fc07a475d86520c9412581f883fb0d6c4b7419b936e28744da409d89e602720c5ce6f0335027604e857f0f821a340c580751a4e2f2c23487eb14f6111c3f288090b5a365c545418b813a15fc3e0868d034a197c0fe88950fd63bd401583470b5635c40528f01025a11a402c8d85046a08e4117867b11b23c1c716854d0efa1e2c0c58c850eba25544f482b88ebb37443ae48d9975a2eec0f04895813a15fc3e0868d083a1e763f28ec710111d7648288d9112a38fc44b454d813200ca0fec09d0afe3bec77b40cf92c6259c4b58b3712d1027627981fd0f8a033c2ba809d0b5a156c2238d96813b1a340fe80cf0aea069432f854d0b5616a43ae8db1088e02743058ed4813b15d43e28db1146611a45c3850b1666097c12a87a505d607845d28059033e01bc04c809d05be1e725d2c127025a179c1f4880296671f1451984691e0e30640ff8f0294671ad412d86bc8ebb07f4067854d0b5615d432f841d14660044009875c9467180c39a8f07183207fc781850a8a9b07f406785750f8a3bd2067c1fd0d1a19ec067854d00ea01cc2da8153029e1cf45d28c4314661e2c5994a33946637425d2c41d0c1633dc5198d6d00b1153634681fd0cf6033c3e284110cbe153463e85bd00ee11bc35a86b90f16182c5b1820f045e2e942838f00974b2e1c76f850b0592158c5d2454d8d1a07f4067867b0b6636c4221841d0f8a3b8c2858e450a9a15440ff8f050d7a01bc3c580c701453b8e2d98db11dc62ee413681ff1832097c77e87810a563c2406c8eff833e078277ecee31df936c60088db09dfb07fc60c825f1de202b40374db1978e2d7c0098db09dc71df43058f089503258c540894c996725a44a98a8185de0ae2462c011178e2d7c0098893003a1b4472340cf8d1a07f433d841d0886104432f8ee30ac616042838e45019e32cc540829b053a2312659cb871dbe) (ReplayFast.packedGroup 6 0xb122c2c0c700650bde05a8d0a84431c5c48882450e8d07fe09c815e83b3215422e40518cbe1a1c02889bf138a1a341108d6303b2270466f84f903fe0bdc53887a5084a27f416c42f785ee28920ffc6870d1a01444df89c51386262462f86870d1a088402889c51ac63d420ecc0510d0e1a3411089c51ac6197c0ff894d0b0a076450881690f461e9476c8b6d05b116164df89c318b627120ffc2210d1a07fc2c24d63937e270c55d89891dfa317e71f894c98b738fc4c4485590aa218a52acbe909c612d435a49e384ae06340e8405180a227340ec86c10d1a275c3898a548b33054c2de41d984420cbc76d40518442278c55d85990cbe317c4a781d918b60c5c3e0865f09f215fc3d282ef12ca142c6a780511da9076655d865f03b2316e75b87a283b30c5c6b184f9062e1f042bf81d906d629ec1bf84690abe3c0462d4d63942205a405a80e498bf08842f5809d89e615fc04e850895770c5c2bc87f902de2bdc2f08d630b5616b47098eaf17dd278e34689e313ae2aec4e986c3139a38cc52ac65f14a9278e3468c5f0d0e2aec11089e3167b08f46088059093e3b6a4f1c68d13c62cf276dc57f1e69278e4f18f2c98bf1a341108c5f10121f042bf87e898bf317c4f1c6870d1a08842bc865f0b322aec2798dd116fe1e9420e841505d6278c3828edb047608dc7a0c1c103c1317e110857903b12aee1108c5f15763d04508812d1a153d063468f41167b202462f8b3d04413d5611c823503c13d061108f2d1e822842796c32f16fd2aee62f82210f821a3455d8c5f04423cb47a0c0b51ae129563a284c50cbe17ac389809d14a93cb63e08e9f94221faa62fc57f04411f864c582f3129d16162c28809173e1f822ccc2210d0e197c7968f5508c20dec18587c105ee1fac2cc8c5e944b144c74f42f786160dec2c18a25035609e47a082f705860a6c0e8825d04ae0fac3ef823e9eab088479681ff86160dec3e081ff0fd628440598c2883ff16141bd8583144a1f7c0d582791e8207fc17b8f3103a13cb6110868d1e5a3d4640487c10afe1f943f48d85093e27ca796c2210d0e35c45bf80b90fc2118404e47e18af21f04508832f0fc21faa5cfc311016605ac07247e18f8215e46e08d850fc2136c5cf4ea58fd63bac0598a108b0b1f042c28dc09c5f06ac02c4ab3931e38d44b443f98fa20abc1fc4a039c5e3912110c68d0d0e2e1c32f822114062acc66fc9dd0f452ace3438a0319be1a345c3865f09f22acc3d28ea505b12ace27c826319bd280e110868d0d0e2e1c32f8a0315661e8c75b82251e9614c44de4eb7936a14c44cd4ab393722ddc4cf4a038d0e1a345c38cdf0442280c75b865f1566255c3d282ef12da33ec06685b30b6a2dd45e34ab3844a26d44a787a30f4a0bbc4b28ab3019a16cc2da8b7516bd3ade4a984f90cbe1e9417789691d4b33ec0668b71029216cc7778b75002210bc0098036940713e4131ce9704c6105450142639d2e383c752830c8443337c3468687170e197c29b85c104c622fc49589c3138e1e94175822109e615d44e08efd02de236416c80e501c602d40648bef04e60ec40e283e903c20d1c71d82390fa20e343608f2c84c7170466f868d0d0e2e1c32f85371ea224bc46189cb139e1b4477e894f0f4a0bac17784f30aea25940b780e30192098c3e787d1152e047475b42638e1a38cc46c826316bd3a060df8e809ea317ac7a842638762071413982631ea7093c0f04f51813a2dfa7a7c2ef16613436106819299bf1a343438b870cbe337c7a789890f4a0bac17882f312c625343d180b71a1a3b627a7c65f1e9e262c4da87a30f4a38d429882eb05e625944cd8f51129d3d3e7a789d913263d4c71f89569ea73d3c4de89930cbe1e8c3d28e350a620bac7a9896c9e9f197c112898f13723d3c112865f0f461e9471a853105d625a47a9cf4b1ea302dc6864f4d8c16064a66fc68d0d0e2e1c77e8f4d0cbe3d444c48cdf12993d4632f8f511326337c4ab4f51844a263c7a7ccdf12a53d364e589bf139e253c506898a9e97267c11289a2976b2ed43f24f49811e029a7a3c2a5068533ce0aa8cf29e8b096419f45d584ee1cb42ea4f438df60df43f648b9802a22e27a0c30b0356078279fc373040a07743c58342974b1e6c17f82d30e722e9279ec34905e60f1a79dc971050e251a79cc975050e252a169c2a105a501463cd80509e6f393c78f4f3589e61422799c36d03560a641614f078c163104009872d1e0d3cc60cf8203047d3cbe18b816f07e52c463e28b109e5b1f147964cad8c160a946564f2d96f618842348e4e8e4b1c94214863a9e570edc1da8c449623391458847078f361c1a794c07b00fa0f32254c4a90c753c9626e84a29e3f1f1419f833d01fe3c7a791c48d0c2d3c7e10280589bc31b6c6f08e46973f11a425146ab8ade1aaa5bfc4f3173d027632f841116fe0272751c80102de3a8a062c0c500653c462fa863a93e713cc4f94f0386a20a1c1914efd89e615d47074ef588f6016273cce4f1c730a7c73c4e1b9c8a2c7a68dc3b7076a004a622c0111a35310e2ae8c44907315dc41c4c4188de1cac71c4b9f8aea142257acd991c8928be11c8e448c8b2e7c1a1825904210f5e27f801502061582197c67b013906964c8835b12a902c63e987cf0c8a02c41ad8af481632544592898c813b02c42bf8563034a)) (q (ReplayFast.packedGroup 6 0x3d40bb8328a0473df4810c18503a1407e4b482ef12a540760e48e169f97181c7e5501b936a19944dc5019948206b402c4a7994f23482743c2eb1d0d0e361f583f11c9e0de411e81290719405e59f896a9fdb19ec7f64d738fd235cc3f25009a012158280ac1c703c9404e339805084e309c434681bf033e078a808c3051f4d2a067df8a80878309d41e0500f93d227944aa4e598d0e396259eccf1167940364ea89d91916273a805c66d0bf618c2804c4b7080e31fa803c31701c540164ec895306a225f2521cb6f148611fa59ec57f0fca2cf43f450038862103a800c9530cce2532588cfd116213ffe2fe86309ffb2d143bc4f1d8afe1bc478e4ffb8eee0c927fcc27b035607aa0d3c601034e18ba7fbc6fd00b21fac11c862e9feb09ec0f5823b0ed53fce1888de895170fb454583f09ae730446b94d8b9b161fa27f8c9d90cce271a0eac27907d2075411f46278c4e0cba787cf0f12e909be1b3826f07d12bae0b18aea9fdf274c4e286c713b52a064e38ed715010c0e1818415006e3e7a181c4f30a1215f418184e3086211227f6c1c70cad0db60ae83c8865b0a64196836d045a0d0a7f5cfe51c2536766ce8f9e9fd32d1440e4fe7814a158c2854fe582e2049c095850a9fc717f47114fe189e63f82501c4f31c1e02dc18a8a03062a27cc19787ba9fc33c042854f3386263cca518ca311db53f7e34187b49b671cd46d94fdd976e305a7edc7f10f693f6639a86be806b00dc01a806f1f86195c301873a9faf12642714fd580e601b41538f8a9fa712f426086529f173e2c1a24fd1840a1b9c35b4fcf8c9e1daa63cc05518f13f360e486569f97070c1dc4c238bda308a7e4c20106853f1e130873a9f8b1c445cd4fc3806a00dc32c4fc18fe624b27dfc94d050a258a7dec6590ca6097c39d4fbb8cb22eb4329406b8d1e01aa7dcc7fb1ed93c4e7898ed69f6f311c35c4fb58be61a727d9cb7912a53c4e789898a95a71e043be820b15a530be6548f27073230ba7d8c2350ee13ebe11d81b29f5b25dc4bc897d044a26027a5cf4b13353e267c4898a8c6318c411d862c9f573c544b243d780e601d41eb482b917e23dc495882a9f533df40f4824f030a38ec19e4485877a12127d3c2751f4b07140f44a218c0228827a2cf4506853e8e363895081a7034c5f74d2d854a34b27d0c68b1eed3e7e228844f092e138a624c2d1169e312263fc56118fe156a5ecc29f076a2f627b1cf6312a52cc61768b309f3b258c4b386c312d12b5e0668ad6806700cc01a82e49f370c745464f998fe62ba27cbcb6f0c393e5614888129f270c4c34782809f2337d43e4805901fe19127c7c685062637a27c6c633065e18ba7c5cd9904213c462138f10948f0a141768a4716f12d763ca829f16b93636142839905da28aa6a2c94f129a36344ab43d788e20f5a184c3091a893d2e7a589989e2b3c544b64f899e2626226f7c1af1bde3e1e0f581e704a2074269bc5fd1a6d35163ca8d449f0b0c147434f838fe22ba2523ca4716753db63458f6c9f031a3c3db4f7f85da29bc15c819719913cfe24d84e29df71f0446d4ebb84f206b47be4eab82ca178274ec6d5033229221fcc02307f1392e00b8e4a9d272fbc75d48e9854e23a26e0c57f1d25175e0aa85d68aa31bc42a84c1b86223a72456c47111592c2e3df8dc095e30a8c5784b0799e22c1a269c7f51d56301c26948db8ff2236c5858a7a94570b4405f80bd1455291e0178a46804b009460d4e4b9c96042a75dcac91d753b4e3e18ed28a3710a428d42218cc20882752c7bf1d4915563e1855491d31e2c474464585321912749cefb1db51976278865c9b6300546d845d780e63a4a2eac5d70ba915463df8f3e8a9f153c2a84c438f8e310a1ebc7c907ad3b562838ed495c31f1c5704e9d89e23a72518c7c114610bde2c082f684c713c41314a1f8f8a287a456c609115907763e381dc9dbf1e6476f4f0b850e3c2a33cc29b0cf1374627b8dd09d6b1f2475a4f4389e23812716c6630f5138763008e1c99b31e6c66c4e2989e638a270fc7bf1c592bc63cd8e1e94b31e5c52c43df87be2bc26c5c7c31b1523263fc88c8993b182c64e4ddb8fee3d0a310c7c70c4123163e388c493d30aa44f446258f321892678c7c119e12b3e3ca8ace88db01dc236491d8f86247223fc47f1bb534662018d18808f08f40234f7d862e07aa1e7c07b00fa0f3a67fc6e919fd3dee13583ca9ef3022c3ae4f77863a29d27bac39708093dce24a87049ee312dc22847ef8fde2ba27b7ca0b12852d162758b449bdf06a46f746398c720b5a67ec34d19f93db618e87bc9ed728cc5b186bc99ab201c57447b78ffe335217ec79505fa1eda7b4cc850ef13b4676889bc9ecf3ce43bc4f65894212643b84f63929a1b0c4a84f618bd62cfa7afc68f00a13d7612e81d09d6701d47594f5b89421c2a181c03700e20c0a774c0131dd12bd60088af49dc73b8c4be4f59830a00d21ddc4f30afe0eea791c1af066912262448f229eaf25342f5894e9ea306ac2a54f35931e0d244a94ecd82d6177a645c5f31915287e23788e291cb11bc472438b943e08bc1c54eb7828e0544071485590aa09a26d1c30b1b453abe13c83e89ac7311c6204af58026005444945518aa22bd266fc16d0bc5317e18b83f098b73b343e84aa981ea2aa413541918c1211c40c847178f02) (ReplayFast.packedGroup 6 0x5400880371592195c47e88a10f221ed47d287910cbe00540088013006923f60088ac900262fbc00a80370cbe23f481f844f003a199c2108af491fb23f43cb865896072bd4210844e94f32b243d387a305d6197c53e8b5314f20bcc5af8d210cc6079c0d78af494fb1e8c32f82eb15922c0c5af89ef14fa3ba2581c65f05d60054009801117de2b2475681e7003a2c0c5fd8d2105de14b446a503f80260054008803711f21384339845094f3005400980110f4e27c417988d50f3229e281ec58913cd40ee02982051c3d17e627485f8a073206c6905021937a3e6c8105037863a2fc2810c5c115d2201c347834180ce2ba418e877f1fd601d40398e090eca2fb481081ea86770d043c3833aa06b093c03c81e09867161c6194fc38f2e148c0a98fba95e33f4c7dd81531d71227e312843b039219bc3cb85fb077240745788fc30542227c70e80d2a06712fc2284bc98452142a38fc4590e3e1a6a201c0470262182424e840317920162818c4f50836143c0238632a05714243f287e9093e29ea811c62716fd405e0298594a01b07cc1914fcf9c922fba7e4c9971346159c4ca4fa58eb21142793cf27073240aa701c95b1c0625b2786c343067a05346f64c8d991a3c32654cca912d93d664d389b10d8e26aa77dc95f07322612773c36f06752f366cc8bcd067d3a0e3e48b1e9ca3029428585631c3137464be897717ba25e26e0c98917ba263a6d1c94b130e25846c9c399166135361528fc899e335fc02c4c718fd21bc46034c23839229625e2c6f317812e6e0ca82be96ef391c3d184110a6208a4284418b94921d1c034821f03152cf63bd87ea962716bc7284a358f8628d255dc7c30fe228d63f387e506e6301a3afcda9016e1f8c6c2844d883a14421eccebb1dcd07560f481e704f206ca06ec5fb158618941d98a348187016437e8c1c81530c5c423827f1d5a3df45648163015208ec11682391d6e0752054c81b04fe0c5c7568f7d03862aec0b18059036602a47ac8431082e11340618c5f07e6054409680dc81871d7c1ec40a9862e02a40614abb80aa015c26e81b3083e1c0c7e7844c95671b4461f49f3969626624eec317204607a240dc81b062e23a605b80e090b7405c4bf481b84c6206c14b885a90f310b4225485b862e02dc721850d1b461274707481b862e05d405b8e4302c6143470780d5093a206a42ac2731f49211e0e3827303d120be21a84d10899206e14e8da2894f01dc039827303d22af41f44493834207040f3448980320352061c0c302c6037223ec7870f06305c0e48bb688bb02840cb8b910bda28ec5a08489055e0d8c3bc83fb904233ac2b943d98bf62f12181c6831c6d099e3f887e70fca16346c24207963a1d3c3f541b18bfa340c31981b10352389c249805883b31fd46dc413b8f823b52074ca432019026607480990276276c77d857f0f823b6c6778dc11d523b4c09086fc8277076422e8098827304ec09c82d083b302640ec896d09e6081c3328e95139d081e3d282ef084227cc4ab41d99a9a0266074820713b62aec4e983c30a6e26ec04c89d70e22271451e8b9b0d8627844e68f1b181e1d141108bdd042e09a426483fb03b1026627989c513a6275c3888b9b08aa1f042bf8d270a6e099c32f83d913ae197c2d98797161a297c6c98b1319de026418143d989e6274c4eb8711173611543e0857f1a4e31ac2de8933097a195c0e1857f1db610546e8807084cf26ec3888b9b0d861d142648a431ab9081e07483c30a6e081c4ea89d9138e3fc4253420781d220bc10389e109e615fc133896910f21e92133c57f09e62784133847d144a0f6223ec47d1035099e4f083c30a6e129c4b3884705520c2c133482f957603a2253c7111aba17b43618f1b0c322e6c51e8745043e129c23f824310a9081e279857f040e216c32f882f09e615fc4b48879137231dc4cf487985de383c4a9485b937225a42bf8b77133e1e941778a2512a5081e2bf84f3040e197c333847d103620be2da8797086e364c6a78b1319de1054784481b93ba1e9a23ece0f05b1081e2bf820708fa033c2088d4e88fb03a43d282eb05de099e2bf87c11db633bc6e084111d523b4c24f865b047620bc4a68d5d12a1081e103896116ee2572103c57f09e61e9417787a31c1e23b2074c0e9040e099c4ed420781d2081c22ecd4d13b1081e074820704ce25b44c989cf06970bc44fd42679ab2202467840e9840e14dc4f088e9119e241c49c89d312d6275c4c889c5139a1c3c3618a7112223c6c61181b904ce12ac1fd8a3d0e8a11f422e887910b6206c0228d9501d20d2c60a48e9840e2784559903113c23b6c2089032840f081c47489db12da264c17885fb09e61e9432f8e2291d3081c2fd88e890a7214c0de48e98f8213cc678857f10123a0c6e084231d52189c07f8ff6908f30b44a843d987b22712103c2071b8240c2103cb3d206215d43e482071b163b6a103c5ad0b5615d43e484f31d062e9c7548d71108e105420e88e9194a196c3f5823104760cf41038c70a067033c8198d5d138a38d44c4503393a638d44c64b3d967a40c64ed896d13263fc471a4b3d90121f2459e4ee9802a3ba253ccbef159229e2817c0f50eb940b64fd899a913b1de444e82ce90cb13341348865110140ae2f6898898bf058c62f502983ea0c8a63fc10318fd409e18881e2a04b))) (q (q (ReplayFast.packedGroup 6 0xfca5dac95d09ce257a58ecb1d0b122ed447e4fa580ea01cc39f4f8f930a0e5c4b94f6f8efe142a051c0a300d93426684894c9e8f1e444a782851a8522a612f82510ed1027614c83710f8622a41a1809b02420272789c16f10020fca5a1c589168538463018e109d3f1efc74f4b0b8e221d1256ec7f90fd9296e25d8d18870702cc68e429d8f7e2b7214dc7f104ce3c4c1c186fc83630a6c14e806c80d702cc17d82c4801701ac3df86e91616296c005813103613c4e3f387e90dfe301a458c0bb116139fe26085bc9bff1df43c08f8e99af17f43708cd696ef1a0c06142a7854e01b2575c4bd0e9f054c00a474d982e14b40a881c90cea392438acfa700291aa61828e7e8d4b38ec575463d9a3212ec35b45db8e561cb400a44c3885e27f2254c6610e2a12a43a2436f80ea130a17ec6e10dca311c37186a50e5a1aa439587290e9a1d3c3a98015029a051c17e836f0bb618f41738e1503a23ebc0f2463d828e0c5c1f945db8bb62a1417345db85320d0a1b7c6c10e1a1d343a7875306de18f41db83b30d8225bc2ed8f6e8c7b0ecc3608c5b0bb7051c0a686c10f9e158c05c813286df271c4e78dff0bd6276c3318a490c7a1e940ca81b505d6078a17ec14702aa1d3c3a686c1068e011c2ed836f07660edc1c382fd0fa2276c4de89c7139e0f463318b7686df0d1c1b78f1307a21ef21b7c34706de0de43e889db138e273c4b6895705de30021b7c34705ce0dbc3e889db138e273c4f28c009e271f448104eef8f0a1e24774c6b709761af2637c73318dd3ab635b86bf092a11ca27ec4fd09f601b2749c15500292a8e17f8aa29be71f1c1da8df29ccb01d403b83bc8dab283c296418b8cc23a7436a818a9cb70d0c19e814d077d39667eb8e0895571e4c55540af815e01b259cc36b167138961ad8f129c2b1f1c1068f4699bf200466f46b99832388435c4ce58bea33926e6c4f709ea01b43c48db18842396201ac19f006a3bc26d7c4311b0310542244cf18c0a10ec64dc6af0b5e326675c8fc30d5d324e7158e64828b05142ef4c718172162c285466d8bf619b4622cfd31f752f5e5eb89a698430ebc19e4bfb8e661cd400a4bf59c4a09645f7c3af0029076e0ed83f2877319541dc873a8a03140427f806c97af199c4d6406f8e22275a025c9a71356012c4d6406d80da01ba038c30b19560de4678406f80e201bc00a4bc7893e143a57ec7290c06015402b86e50ed6123c57e40f98f8a03e42af4afd8d6a2b8c35c877b15f92db672783af07dd2bf657e8af48e631cc4397801496bf1fe453d83ec96bb10d464c4af58c063602571c6030f8e326a564c2fb110d2a964fb898894fb30044c44a798de62b8a539c0b711f929467228e0e8233143424e81310b29009e0cb8007004e0adc08c8cc0949b2f940668b6d02922f5a51ac0cb14bd28b6016802f0102238246ac5890fd122e618b8aa4916b14c42e448a58d0e2b32450ccb91281224e3e18a350dfa163c1ba87e891230c3c3ff87bc91132fd415b48698bfa1ba43df87e50c5a127452647b192d2258c33089648ecb1efc3f4858f18b119de66689468a3719dc28d877f14e519de3bd8a728a37229405c851b181201643f58645893e142228dc3131afd130e03b83be890b02e445242098a12142c24f865a824f0dc418a8dcc824b1e44033409d85320dc43e18e5b170901ae14c83710f861f9c3f48a5b0dfa1bfc09284c30352191201bc60b04121ada009c013146900d611581e480230044622812714fa004462281270f4d00ce33d8050803f13843468450803b09fc3468c20802b0044622812714f1004e5118c7080230044690801300d62b247c9401180262d4c00888b917de2ba43f88bc7002a36bc3d980a5063a038200ac033002700447c088b88023004c008801500d6007401a8b5f0e2617040088013002a01ac01a8b5f006e007c32f8f9e806b1e4433b8034803f170431b801f090a22d40358013002a004401b877309ce22247cf8683112602746d8401f890a22d478885a10026004400a812710d2007c5f78ac90a3614743b2863d145a23545288d2119722d7444847658b8201ac0098015002200dc2f58af50d063e7a242c01300220054242406b8d12004c00a8011006e2b24574806b0eca11423d7c68900ce1e441a044858f261ec2019c3070065049e09387af1dd23284450412791420c743d78ee911422fbc07180e1024e3ee40b84033802a004c008879500660a7c24247b385da38523d8c4f119251ebe3a088a100260054008803717f61ebc3d887b3089e3e7c7ed8421006a36c23d8c8a10e822fec55587af9142004c00a8011006e1dfc18187910f621e4c3d78f9f1b6228c42c488fd0b7e036c2f04bfb8e82228434788a111f22f540098015002200dc3de8f9f0fe236c247cc303187923a61cc83cc914323e43c6877f188a22845f787a505d63a4c4744b03816a05ac06f4a5389b62c2247ec5890a1523e662288f911421e9247ccbef05d623e45a982f311d323a469048f980260054008803717de23e47778daf05de40e247cc015002600445f78af711f122860098015002200dc32f88a116be23f46228663160523f64508b5f0cbe004c00a8011006e23f400e8661160523f60098015002200dc5f788fd0f26294a47ec013002a004401b865f11422b3c650845109c20d02450c65f0026) (ReplayFast.packedGroup 6 0x24dc58c89590f2637fc4b8894309ce291a5f8c31d12f2106427989431c4e25bc160898117e23ee46b88ee3014a24dc3d9895897e3250c4c0896f17e21e544ac8e510f650b0617b831d0276398c76d8cef14220b041c2832f2041389e18e810b1942260447c8ee2860305bc18083f09bcb04b4508479d8afe1e726abc1c90f320a8c1744cdf88ce389a57fc4fd12762f940e28afe802309fc270868d003a1dc437186f30df62b2c5828cdf02da130467983ef04c2004264dc1ad180d320e72f81a902112c3633780dd10ed2a761828a4c942f258c33389689413105428449ed8c0a181c2a6439f8f0a1e0c7114355851a204c407882d073e40320c5c7850f0610dc64d41818cbe1e143c18e230316274c3df89db03020c7c4eb87870f0a2714368866b13222a743e780710ac62aba0c5c69106aa062c4d043558cbe275c3bd87850f06388c4f08b0d17a63f4c7de418b8cbe1e143c1818b12d6388c348865f03020c7c4e289e10bda11f417c89551d120a1c3e08ccd135d062e4eb87110d22197c0c0831f119e241c49c828d031626bc3e089db1d121b144f689c50f9e355c3e885ed1bca28e41aa877903ea12047f449ed8cbe1e0c4f6418b8f0a1e0c0c58e231389062e2738c828303233c48389d712721e143c1897f0f861f1c3e489db13a626bc38886c5031626842738a1712d6282432f8e23138a1f3c3e885ed1bca28e42b6856b04361de422d8821052206044094a099d3a25fc3e389d313ae1f0c3c28e9514113a764bf87c30f0a1e0c7428b86942f25fc3e389d313ae1f0c4ed86c50f0a3a745048a1713cd3a764eb897f0f8e274c3e189db0d8a1e143c1865f1c462e1c3e8802908fa0be40d2418b92fe1f1c4e987c313ae1e143c1818b14123a163438e229413276c50489c483171e143c1865f1c46062a504c7851aba3a1451d418b8f862e1c21b87c70ef61e143c1865f1f7a3f4c50440438086062a1a0cca106813a1e2d0851e8f5f3ee43d7471f8be61c7a6f9c2cd1e4d2b5e74389e485430a8456b4cf182023f52590c6611d392bee27e8f0895c71404590406b852e01aa564c72915c513ee27d8cf094a313cc52841d98b12076227fc2991dcd11ae27f846a95070a7c6f944f7852e2b22151ca8301f5042e57d813a821313d408540fb85420422036c0fb00d90406080806c81a3034403640ad815a01b2055c0ab00d90416082806c821713dc036409b813601b2084c2a300d9021e043806c803300640844017802e042a7c3c0170211035600b80d49eef02d42c58aa09deb30fc4a54bcf854e2f3a75ac6851b6737347f141298252047c70a4d33803610fa5cdc0f711892bce3e287991a6634bc036475f9b661d7a39cc79b0e720b4c0364ae98176401a07ec0fd00d92a764ed8955125225fa546c7c50d8211c435682a718720d0a501cd0301fe1f1437684f31c8a157c23886ad054e0d0c75a8a9c854f0a941534807868e2e6a3f9c16f0bbd1d7e00a873315e51c5e1bd830c89430eac3e1836b125a1f9c1f6c4a107da0fac095823700b1045608a811d1169074e403875f1eee26b409282f7063623e44e1871712a6272c2f589351206232c16682850ef22ba47c0868f00ce2a343f989b90f021dec4cf89d918aa13a42758a971406074c355882083a7254c48188cb106a204c0538173057a07547c38f5d200a074c7d44a03832a065c7be881304f23bd4410471789e60c6c5288a03016e0ddc38b4f778ebe0c6c7bb88f913853dde09289cb0bd61d7c18d8acf12d23ddc1428a8d199a267a7bbc75f1036254a77ec4e70bd632e23afc75f100f2b3c4b4475f863a23e440389ad059a0c743af81251396270c2f58f771dfa254c5468067133e1df43c08ccd051a1f3c3e98ee30d8224241a38c430cf207447c94efd9eee1d7c592898e900f2ba43af87cb131e3bf44034f7795d21d7c3e5898f100e3ddc4d68efd9dfa35c44a98fb3814a1eca7bbc563024a272c4e185eb0d1e3ddc033899f0efe139c7078fb29f23159c592475f8ebe3e6c4cf475f93b21d7c7c889528ebf2ba43af878100cd3e465678f90a07f1f0c81f8373144630243f2503f8fd2164c62c4f91931e25a41768285024a272c7c889c30bd633344d68cef1cc6029469d4f9186062c62731c13b0afe33bc05a8e9e818f031c731459f90d621bc4138065101a0114522859f09de34aa712c4f31c8a14242858ea9083a196a6bfc0b71b6928be7dc80e888330c4c2798a03016e383c3c08eeb145e0b1a074c68f063a1eec0928419027603a4738877b0f7a201c50b8d7e81d304ec0744d7f89e61424285841d1d52105432d809b00da09e4254c19f03d510662548d7116fe15d43de87bb0f021dec76a8ea9013638946bf86791f2210640364e2596fe04ec09287ff082239c46a2903f1c4a1f427b8cbcb095e3dc281fc9d5138e27644e786611ab940e620e8df4a04308d40f544a9868e04ec73887d109513f0618c8806895304ec09280e99ce211844e3813b0a6e27644e7866113aa357425480e89b8f1cc432b4c7f8f9231fa641c5ed167d0b06096823905820e1209dcc831db604ec6774c838afe1f0427985091d5228c43f8810502063f0407f81711f36320c56780d497132e2460486ff1b8d3f6e3f888929f133e244c94fd781ee0d125c4c7c317113eee0e18a589f5f163453d4ab7956e)) (q (ReplayFast.packedGroup 6 0x1952617c33d076e2f6e1da8014974701dc03985be926f16243f8877b126e398c6c58d7284cf16243f8877b1cc62354133849f1b09194e4c08fc111f1072e3c484fd0ca6195421e81ca96db0c745ea8e3295ff181430380aa8e2326b438889aa953b26142b3899293bf277c3d24a358f7e1fc40094a2994523d142ad855f09720052514c103145127c600689d7133e08a4165497b8f1a14224accee7002a3abc0e28f548b8f19ec58b42cb819a21f45d58b750b5e0052163c2c70b8e0b2a484c0a7000e3de2463c7590cad171e3c590310361166e3008958898f166c2b284c70b8d22f63e48344915306240e18034908b0a8457f451f8c0a0342281cca10a06147c4ad896312ce045434587bb0f0222f450589408d9b1fec3de451f8a06197c4ad896312ce04543dd87bd0ef61fec4b0866b147622ac2b3895f1416389479989408a070c4c4a0895b09270454505430990d62dba08ac7cb1212045c7f78115061232a208ac7cb022e3fbc08a8909059a3e843d743fb862235fa1d0c4fd149907fe24984e11b3e114c20080ab018a038208bc1151e322424422865f022e1e9c17582f30a3d045e0ff88450cc604e432f879f12121b0408b84f109ea3b642708d9f08123824648841d0a0612fc2ef876b02d60e8208bc7a103fe198c49589c10cbe1e7c08a87cb07f6201476c8a9d0d9e045478c8139118e1b3448486c1185e045c40f885f11523e8c1328deb079a398474e48a9822a3c6448487410d82090413a88a904d62fb46f583111d390fee3d081ff0cc6197c1fd490d885e360245ac5af1e8521f63cd85b117450fee48484e10b8204542298415083a21f476b83fb060a22d405a80ad00b2070413d8bec87f7045476b8e9d13821b3c09c892b11ee3c640ff8461118e1b343e58ca9185e3ae45bc87d3022e06dc1fd48b59212367c27081151e3204e4072815902d60f2402c8c2f1fea404425f873e90fb02dc1888ff91ca9211608a8f1912121e9417582f30d1a147e74e8175016e39047fc80e11b6a38ac7218e0e8a3b0bec6d341158f9604547f78ca11211045609c81ff0a3a198c484827f0cbe045478487cb0a3e32a44f889dd1efa206c18b807700e6093c7df81e9157a2eb476581b51c760b3c1d1897b06761acc04f87cd815a0382359c42f0d4b1054227451f8a3a197c08a8f09074a242228ec1151e121f2c48487a50d1a098c74e82ef19520e965d58b71202232c40a48014822b21147c185310f4621145ed8f830a6207fc46386cd12121d04331827f138224ac3678c7705d627c41d283470f9a04545ac88b5103e056443e83e9099e129477343a58f9604e442281ff0cc63e0c63b89f1121209fc32f85130d821f4c2b185671eb213cc1d2876b1f4a39fc808873f0976155c2ac87c9020e342a1d2c8c703fe198c4e086cf0d9a24ac4228f830f962f6c3e98571103e20742b38f59027231dc4f882eb11ee197c29889090d82131426b84dd0b9a056448687590d4a3b9c35980bb1c9e147428f897b0eee2d1421483a5205127c640d82d8921b09fc7008fa304c20fc2422c6c112121d6e400827f0b7313846e942238ada314a0ffc1391f35057e7158d7482731f2c09c81251fdd04e62dc8f190f963f4c65482f1185e04e408bc35f0fa6045c1e441398b723f4c6178f190f9632a471a865f0272018c3ad8f831212138446385b91e321f2c7e98ca905e23ca43668223103e2114360815f079a39f41328e9d0ed60c446cf864f17d904e6484890d026a1cc446385b91e323f4c61787cb19520bc479486cd0446207c422881d104638d432f875b1f0618dc36084e10ed609941e681ff0272233414781bc921b231c2dc8f191fa630bc3e58ca905e23ca43668223103e217c422875b12121d040af826b07991d6e2dc8f190f963f4c65489f1121214c44868f09146a1cc226fc16710021d6c26f8b6c8b7316e403a8fe901522422486c9090a62243478445b99fa61b044848fe90b723f5478484370e6209fc7f6876b09ae00527eacfd510363a727eac7cb19520bbc7ea4fe98ce624224bdc97b0d8e25da366c6db0d9a27027f1c4bd096e155a7efc5af0b6200527e6c6751f993f5663b8f829fa724241828715839239241518673182e14b40a887148d4b2424360827f16ea3284028876b05fe3df45f684d703823b9c00a881b0d493ea62da85b300293e8e3b48c650e7d3e6e4df86c713913ae64c487cb195230bc6d045b990021cc42dc8731002a09dc3b4452b8f2e27fc295443b860a10ea063c79713fe3ae429280cb018e31124ffc7970f1227fc27e4f938e621daa21dc0cd0daa14b421d80fa9f073e0c4d94bdb8a2616845ed8f838d8e26da793c5630fa53c264ce86c713313b9e1d883b300293a767d1894c9d1319cc26b87669cc71dfc2844cd18efa334249fc27b1ba517262e385c9090e24fa72fc7bf152539465db82e09c4f19bc0284dff832e186a6e8c16f100222e25f8cdcd1c452bce3018af2915704944554acd8bfa1a0c566498186063f7a455c31d11f222aa4acc5ff015522ae45589591f7225d24accacf12b222ac34485c1068125667d088aa926f1fc42c4877f0ef640aa455c9791dc626047cc897912fa25dc6e88ac5084a06d47cd88ab063a1a3c2278d9d00ee0a02455cbf112e625e44558f83130122ae3e58fb9130225bc45589171dc6) (q (ReplayFast.packedGroup 6 0x19c44e288f7111e0b6410e804d065226fc04585f70bea3322338c3510fa6046c494848d00420b2c1438a970ce104c61438351057a008416589290fa6123408d86d7022a04c434886708daf092c1a88919001a275c1778969050e0af43e98563014a0bac28580878f121dfc3c681090346021c767424b85960d4414389290fa630ec6aa848d0dae15b412582bd004219c2125c6d706a230ec6aa87d312521234165856d0046209442c824b0a76213414381790ef11b5e49486d11aaa0d4461d87d30dae1b640888f0b049605dc6f888568db3008c49486d106a21f4c2468d5518760b2c1438819104a0244421884d10b21de40ce824b012a05dc44a46d786a21f4c494848d1aaa30ec1658287057a008408d86719032209441b8859121107e61a887d30ada24a424682cb050e07e4338467d84323c0a125c351050e0c94785824b043119c604887788c7b17ac4cc432f920e233c50341f98a7633ac0bb8f0a82632a5c36c89c28123089c7378178810f07b40c68bd1064500361a8828703f20ae4052800d0efe3452006c08702621ffc54a808702621ffc55a808706a20a1c0fc82b9014a35c4098800d01221f2c3be877f0ef61e44285850d1f56158c1d187d71e061b0408a81ed0c7907e604381310ffe003404883510f960aa417587bd0f721df43bd879103f23eac1d18f0303a607b447889291ab6158c36086bd0d6e398c7968a5a83f31ffc4c04131812204c41a8898f12521f4c61d86d10d82158c4c689890b4e17f458c82eb0d0a30f4317877f034635ca048cfb9010f04c404880871942261a043c09102620b2c1a887cb050e315449487d30d8212342b180870c1a19f40fc81950046089c3178bf919ae20943c1884d1942067454e81771aa63aa20fcc08706a2246417588f8810f0d443e98563125212343608c5514d202443a0813105960a1c08a8691010e26244d388bf0ffa223c1138d23057a0e8c05289631bb20cbc532408786a229a40488131010e32844c24087925204541a887d30ac6024414384f3010e34e415e40878f8a24a436083510fa6158c45684f3152e1a442468c5514d204c416582870046065c309882510322164421875d0ce21ae43ca8d2f010e03d403183a703f23c0a338c3a3167e3c0c04a86708d7332844ad4091812221cc0e946718432018c07a409192521b041a881310122263c4c48c3b159a2632048c7cb0122194c4d9409194ba1f2c32983510fa615c453482cb137e22fc4e18c3b1aaa1b5c41e8827159e0d444b18c15074602447818db7036e06e40fc4131872e282c46b860d022a1ae43e2828709e633f459285630d823c0c0f681310ce20d443458a4f0f76330c2854a4f8d161f143be87950f261adc2ed85ad06811ae65928a0b0d820e5c78181ed0262235c30681150ac61ae43be877f0ef61adc35e872b1a32142235cc1310d163e8435c87fb0f691ae6098868b164a1f2c7e48acf11ae2c941cb8ad90222282c2468f03050e348c16583510f760bac5308a4f1b1e28b440e81771ff919c63c886710c061ca457a8ced0d722bf40eb8bd491af282c14383971a462c9424682cb15b204446448a61104a293c781884d11ad32265928a0b0d8204c417682eb0ac60a1c1a8831f0d163ee4567896312c21eec09e877f1912257a098cb25072e2b640888a0b091a3c0c1438d2305960d4409880210116330246bc1770339226e0ce81790da2240c7fe899e82630af4011817703a62094506813085970b2c48d807d00f60d441cb83ca85970b2c49c8ca11136029449a82cb12720d4449487d30da2158c46b892a9633293c0ca8d4891af3dbc58c489b859624e402f805d00b600f401c803b06a20a1c15c82bd05d606546508935024a2e84112892b12521a1461e86c10efa18ba165c351050e344c05282b905e6246c1778913007a00e402e805f0076016c165882b057a065c0ca82eb0f3e235c44d89290fa62d0436081170da2184c2b189350ef209fc74889230a7633ac42b875c9d2322b480980ad0382078a6c1c07b00fe168429885cc9a9714ec3bc4d1386a2352c4918a69124e344c17582f31b06246a689cd4b124600f401c805d00be00ec02d82cb10560a1c5278e910ef2139c689891e9d23184c4944e7f8cea38026a5c3510fa6158c68542cb8f3e0d44143831f0596248c27989290fa61b042b18e271913322431ac0a5057a06547c686350f0617f476a42cb86a229a44938d4b09ce247c1a882870596246c1798b250572158c74842cb9a96139c48f8351050e0b2c0528d139a262fca165c4e505720bbc16589129a9724a414387790bd21b0445241798c2605e213bc277100205bc78983f1008e352a73ec68f13ba01dc72c4e53820a0d0a571c5010f922b8c5d3855e912f0eb444b84691e6d04c6426819c81f31404098812d01f211c405142e38f323b7c72982e29cc31f242ba81030b5a2c7a720c0ad0a1932a600d860b195138963e0857f0fd5374e11c812d00b1362e3cd82ff16ea0b8c7d48ee71fc614ba6c0c2251361107e26d841f08a535fe77b86b48c7b18f435e4b638bfa1efc67f86e91ed618b468c841f082e01dc5b18ca89aeb1f1c153878e95cf02dc6d390390a19294618a8a51016e2b9a2aac4f50a16142405a8a110aa935ce056850a99531adc35e84bb08e5328e651873c98a70cf47868e5b04ba) (ReplayFast.packedGroup 6 0x17c02e805b007a00e401d84c30c6b27dc41544c38d0e38da125c06d00b10676125891b05960c140ce877f0212130c16943a1846208220cec305033a0b2c3d2865f074224bc0e48e95162e079c11981b30c0e0a8c7ee43a18cbe0e84125891b033a243c3318e3f12562b7c49a44c387223ca21d0c24b124e1064298891f05b70c141d0424b84961062097c16f05fe1a1c57b80e51d76032420f8059025a04bc253801509aa32c43f9424b85b6092c4938f771b9a1a1c75d8c928497092c33e42db8596017c02e805b007a00e401d882b0c6a092c3d48663054624ba125c0fb0f1a092c49385310986247a125c24b05b62bda125c2ff033a243c0b786d9069e24d4715858704963aba31ac03b007a016c02e805f007220ac34b89270c6a1b642cb89348c6b00ec01e805b00ba017c01c882b0d2e249c0ce890f05960eac77389170c6a2e842f589fb126a136465c8d6f0b5e16ac48f84e7124518d616586cf126a18d43d246cf839221dc7248ee68d2f0b2c3d3867d8a62247c338c0cd19b239cc5d584bd1dcd165e16589f6833b067420cc2cb0f4d0e9e794891a833b0a5c0ce891f0a62021c493419d85f212a43cd82a1124e13f40ce8a4c85970bac1d389270832246c17882f31226243c14b82cb0a62247c2e68a4c85970e9c493807b00fe165c165891e8b2f106448d82f112260e9c17583a18f360a841d044198b2e24d433e8671083119f61d389270a62067448f890f09e20bbc4898b71019a2f944fe816316ea12f400a4597874e249c40d890f05de244c33e85970b42167448f8cfb124519f665f868d0a620e9448f46718f4618d63338665125624bc309c2a31619173649881a102110e9e1d3891b05e20bcc489890f095f0a5c043c0b7126206840d5808689531e6c42243a7874e106648982ef1036243a1d3c3a71ad2247a1d3c2eb0a26206c0b78af7121e039417780b5122603241d3841909ea12a4715895909aa21e2254caf702de039405a83a70a1110661d3854d03820f3c02c8c3309b6294c229867b19210f3e13c8efe874f107420a80590a9a0d7e13c81c11dfd0d3e07d841512f5092e53d8e4f127a092c48b4329853e393217ac35b079d0b2e2d085cc84c70e6479441f98bf6030a0cec53104c6247a09fc4150a1901c60d880708263180c6e74111822215b42b5882482231f4c3e7835f0db6209207ac27900b102563bf8ab0812301647158aae811f03fc51440618d1e0c7417b80ad09520162011c31d016e369c7078419023100862578d18800b1d6c023861e800701841a8800d00061f4c2b189290d8200841258287063e00142b88111069e15b41928f0b05d627a41798985072205dc4c788e7130e404c56d89830d9e18d47624005800624a41a887d3091a0084113802305960a1c40c809110861de404a83a7072e239c0478005000e409204ac3510fa600847818ad902ee0252030c00d000624a41a887d3091a0084113802304960b2c1438991072e3c0c56c81770222209444680610ef2025629d800480c3089c30986970dbd000e001802106a21f4c03080951e0605dc49483510fa61234010822700460b2c410800d120e0a1c04881f9000a1de204ac021004624a41a887d3091a089c165800300c22064433883707860a1c1d1809105ea0ae47a4877880c3003412589d706a21f2c14382a9063e04342b88111069e26ec19282eb100205bc1c88a8a80070f0c0108195001a0d4414387d30ce2000c2b8856d02220d3c192839104fe04c436b89a520263df2001c92906a21f4c2468021044e008c1658287103220844128843109621643dc80910ef2000c0478005000e05dc1918329074e03d2002c0211252089c1a887d3091a0b2c011882510b22084425881910860a1c0ce8b410eba025407a8063027e19f2001c00300c20014479819d14d22d0481747b98042008c49483510fa6123411382cb0ce20a1c2e0880102de02443bc88b907222b6429d85728ce3092c481808f0ce2092c4dc89ad1206003418f82a912520d443e9848d0042089c360802305960a1c2b9811b022232cc78589f102ee1b3c4e18e270c6b18d46b846cf844e008c5a086130eba1de442c84eb09d2205a338c24b1206023c4d6800d055224a41a887d3091a158c01082270d82008c165828718aa20644108825103a13cc41b884b10b219c430681971682356c44d89090f8a22b465980fb019a362a338c9ad0d8206544e18e271a210876360875a811f0084494822706a21f4c2468023059615b40fc8820810f042472a4021850e0d4415e802104960b2c49487d3091a046c338860d011e021c40c888f106e1de434b83290116029a098c2ef0f71021e1438351057a24a410e83290116039c691813f0722023c33887d302361b0409880a512320bac3678b2b05de1de405385e9106220f407a8a69010e1ee64b08dd112b51b6613f86d790020c02043c681010e18bc31681a3083603ec06280a28d9f04c449486c10ce200343678bc313a5023e1438351057a1f4c08d89290596023c36b821d1a460ca409f853b01ea34d442046d7811e046c2468021198119c61438351057a1f4c08d80210ce2023c05383510fa624a424682cb050e20c441b883d103208746918329074e14ec07a4671850e1de449481150d220d4415e87d30236123409880211232092c00682cb0552)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x237417788e10cf60a8c30981c910ee0a740ea4005805e241c01688fb0102094447980051206199c1654005824a239c01688fb04fe2004270801d0e62059c0028cf30bc9094601789070f4e00bc483802d11f614c412842cb8b2e23da128c03111d504960178907024a12244704125805a23ec0e4867b0546049421a843104a20c1417180c5053b181c5db4251805a23ec15183050a59049601688fb0cf607243cc865916ae181406283050da9031e21b867b05fe308c36a8b570a3d02060178642806319ec21b80c6805f00b409288fa805b00b401882f5155623aa016c90704a223840168903005e27ea016c25111c200b4017c2ef05e2237440d88e6805b00bc60088f704a2238401682d501020e6414e88dc84a30bd447580cd06022c4c1288a0102ca0b2c00a430185ea23ac18084fd060f1e6c18282a086030bd447589fd085e10cc07d830519b23b9c52642cb8f4a197c33290111205094617582f511d60334589825102ca038a128c2f511d603340188015059613dc56b8e8b04a20c02165cee7157a239c49d8318853b0c2c4734031860e241c2d0854b005e00c4165831b12060a7446e830b861619f434081af06f1152e18d829d11ba0c1c483865f0cca198c48188f7035e0c2c33e837986f21bd4630431b853a2374183890711ce19c4485831b11c20bc460088f70a96197c33289030de606bc688454b91ce0c1c483831b11c20bc4330431b85ea23ac14e88dd063623dc338890b035e152c3ed8f2305f21e6c15084fd015617fc5f3431b860e241c0178031063519c633888e1060e1f2c402829d11ba0bd4475868b85f212a2338c307120e239c244c02f005a1222330c3070c871e9448344898732233214ec307120e0a74473848905de190c47045a1805e00c42d0464385ea23ac320cb8f0c5f19c421780fa8b4319943204489860e241c60088f705ea23ac3d2865f0452388c21086b30eb90a761838907005e00c4179829d11e6122431789030fea168432188fe8c5f0c1c4fd89068b430c1c48382f30786200c1838907180223dc37085fd05ea23ac3d2865f1a6e18bc0d184e1082e13f46f180d110fa2c4c00a4489860e241c1798a2c853b0c1c48382f3145a0f0c18385c11012201448382f3180223dc17a88eb0f3608a4340848911fe0a7469b841b01f5122601780310c850c1e017848911ee0c1c5628902860f168424488f70ffa239c01780310c7e0bd4475802d0cbe29d41838d9311c1168617a88eb15ca2372244c2f5155a23aa1d3cd11035a302217ac2f511de139c01680310b46148217ac02d00620bd448383a711e614c474343a785ea241c01780311ab223dc18dc6630c7d0c6617988dc85eb0bd427983190aea0c6c4818467121608941d344678fe228c21d3c9e711ed0c6e2ba84f30d9a1fec17587b50f2a383c51688dc863323cc2d082f5005a00c42908777063223841d38ca10636042c48188f91216089447b43a7805e00b4473839905ad0c663ca8b8085eb197c01780310d0e0b2e31f88f682eb02dc0ba8087062205940d8829709120382162c78904c718042ff8e4080ff0a3c7ca407d8a0203f4051407b852e072473682f91cd22edc4f682c480bf197c31689e080bb0834102810101ee119c02c405b80e601d46178e5a807b1a34700403b82c636b4803403987c607a40f581c31c75008e03f8939063a0b2c1318039126a1a2c65087fb0f76246c3bf87810f2a008c489807d121d00e6165893d00b6017401d805f007200f403d8ba100fe0bd449c426380fe24e418e87bd1eda197c131893485eb089447c892a80fb01f4165c07f12721fbc49a805b00ba00ec02f8039007a01ec5d0831d04c6197c33087bb060624aa131c05b00ba00ec02f8039007a01ec6bc8ba080fb24f417682f480f701fc49c8bd500fe24e403e807b05d60c64183891b11d2244a03fc03b007a016c02e805f007201fc41582cb0cc624bc13189271b06247c21b865f018d098e01d803d00b6017402f803900fe20ac1658667126a198c497865f074e098c48d801d0c9e367a165c2cb0f4901fe03f8597125d01fe03f8696833b1994387874480ff1b7c03f8681033a1bdc3818e2b02da187a26fc7510bcd0676400827f074e06d40ce8913059638046328771175a137c54d891680ff249c340807b00fe360c48f82290842388c71b89e70a1a18042ff85630a9a2a242e547a988423734480474989b2319c2ee46d78c0e39022cbcdcd1d290e9e3d48935074e1c342cb892b0dae24bc03e807f0e921b0466946358cce359a1d3c6d7125e0e9c165805f00ba016c01e80390076385c31a47a984c61b3c48d46d78dae1b7a3aec6011c811b7e48d8263833a244c16582628db337344f346978d2e24d233ec687035e0b0c3c5841995de06c21d3c419122e067448982cb07460e9c02d805d0076017c01c803d0cfa1b620afc31702de2bdc709815302a2057c13c8c5e80231d6c00886f914f519f60ce89130832245c1d182cb074e19ec33e89351c9202a220cc4190f020b2c36f8797123e14c4493867b0cfa021c49a890f1c920d94054893d05ea246a36fc05f00ba016c01e803900762e8436f891b00be017402d803d007200ec261882b0cc6067471a89128dbf016c02e803b00be00e401e86d997421b5e34b89350d9f09fc18b8bec8d2f0b2c4fd467d8596) (ReplayFast.packedGroup 6 0x8c2e4447b800a008c2cf4355800a008c1aa40438046010a013c023004d1176011800508b911ae0118a2a88cf00145a243f9800a3dfa1c5c02310210e060118d8c86f3008c523434180460fe218dc0050046331218cc0051b890c4e00280230ec50c3e0028023107d0c2e0028cea8603008c2b942fd800a205a004c00500110b26002881485830014407429b800a204a107c005101906ee002802314090686002802310590196011800500c904860118818821f008c412404580460112085c023104103a6011881e811f008c40e407d800a202a030c00500462c8a017c7950ef61e043bf877d005e15d46b88b7f00c23aa476a810300fa082411e823b04620cf451790230b4e1edc04d8df9032501f63bd802f16fe15d40308ea91ae23cb451781210efe169c64981a7013501863c8802f1ae20294233800d1f720c0c0478d45050a018403e88ab1f023e241768ce280c30c0c0178fb90f2215d43bf88d916fe119c3bd8781093e1c2c11e80610e7a1a9c1308f1f1fc101860178fb908ce0c0c5bf849f0e1608dc6b8877b11ea0182047cb7f0f021dfc6388313011e127c7178ddc811f0c4c3c8877f18e23ee42ba88d91ae2119c3bd87810efa3cb40c88ba9112202ac23481a10cf237dc651838a80fb1e442ba877f11b2398400a820b1f7235c4233877b0f021df40c88ba90aba310c44b86b708d22f346e98ca3013500be017878114a100be017813501d2023c03e82c0811f00bc0878cd480fb1dec047807c805f1e4c3c88795194200bc72282791cf900be08587910f260c0c0748ca10d1e1dec3bf85090a1600bc780846f1b3904d63bf857d155d03a6074810f8d121e4c3c88795068103a618180e8805f1e4c3c8877b0efe1df4017805708d238a45708ba9192a31f425e849f147e3764235809a805f1e4c3c8877b0f021dfc3be8f37075a0ebc00a88e508de2412006c795001a25b4017810f026a042c160410f8f2a043c4b08793176a00bc006896d1a861dec0dd829b0d0632145b18a5712cd06ee3ca8793005e22ac5da8d4312c617ac4508795001a25b4087826712c1043e3ca800d12da1fbc3c9895d12be168c3c8802f11562ed46a18d2b0606043c4a081358f2a00344b680938f021dfc28d83811b0a3024557402f9a861e543c9895d001a25b43f7802f011e1e440938941021a0154029809312c22ed4181810f92d2229c4b187b1021d023e1ba877b0f021dfc2bf808e821f008c00285eb0e261de45358b211e220a2c6078a1481271fbc55d8a351fb61c12017c795001a25b43bf802f0ac6024c74f80fd955e3292049c0050f2a00344b6802f0ac6049c4a08d430fde25a4389879312ba229c3c8813b12ce2ed42f9877905160a2404987b1026a3c4459a40938ef61df45bb868300ae3fda017c0050f2a00344b6812712821fbc3c988a71a86024c07e895f176a00bc087896714ae116c1458289101e2144181813592d2258c7ce8ac5044206ea087c7950f2600344b6809301fa2ed44ae895f0b461fbc2a180e70f221dec3be8a110aa21ad46bf8059096a164420e84a281fb1fbc3c8877f0efa04ec2bf8a111751024e3ca800d12da1e4c3bd8455005e04ec234807d9e3a0162017c95d12be2ed42d18540801b1e543c9830b12c233e4006895f176a159c01780230f2a0c2c4b0800d12be159c3c98bb50632350c18189630bd60c044b4850319f2229c03e88ab01fa08141058015026a083c02c847b0fa61de461f85430dba024c0878e8e841f0c643ca830112d20c0c281807d115603f41058015041a08141858961001a257c2b3877b0f0203dc3e98347067e2fd44ad835b090a250207ec77b0f021df435e86bf188e0bf47eb85da80fb1e541858961001a257c2b3830112d22a6435c400d86321e54181830112d2140c18587cb0f261dec3bf877d06f2003464a86bd0ac639143e982051942380a006c7950606003418089690a06176c3bd87810efe1ac403e8509184a03f479088aa81fb1e543c0800314a2250203ec795060225a41818503001a1ac43e5877b0f02158c2a987d3068e0d0c4558e030006379c1878940801b0de43ca8303060225a4281877b0f021df435b86b508d211c403e805919ee08b41178205001a3dbc164856319423862006c8ab015600344a0407d804600143ca830112d20c0c281877d06f21dec35a84710d6e0c646a189630bd60c2c3c9895d114e04342c0807d11560c6c36d86dd103a03f40b98b451ede02e47b440fd8b02014c10780fd18d62c7a03ec77b0f021df4588820d0b3202bc03e437986321e54181830112d2140c18587930ef61dfc3608c470b02325418d88ab01fe2a3218dc795060225a433586b886331e5418089690606140c3bd877f0efa1cac18c8c411ac6287c23785810412157a18cc795060225a418185030e560c2c4b0877b0efa257c2b3831916e61ad218cc795061625844af85670f262ed467c802e86171e541808fb912d10c063e587951a861d041818f1485eb13042df42e38e52306216ac1150f9d0b2e7158bf284ef1a34224425192fe27344e28f6112d5075635f84b91d59053e33d86030ebd04fe30286071b7d00b60b7802d0c3d04960a7833a80bf1e7c02f87a4810306c43c680b7027d00be22a8540805b13846b782771fbd001609288e710360014175812511ce00bc483802d11f6)) (q (ReplayFast.packedGroup 6 0x3ed43a387450b86086c1e28864823b1c4c3a38245165d01be5b6806e81b31e6480e40bf853e064400a4099823a0c02017c7c900e6040c07c801b034e00bc14c8f8b02aa3a0c70d857d016e0cb2017c1a701f2006c08184f30f9200bc3e5857f0276349c7418ae308ca175c04c812700a3329437d87ea805f014401780d91cc240da028c1a701b2398405f80f90036040c03984f30f9220140c38fa91c361584804840d13f2403c0e987810f2e3e9402882110686315c11581dc8423069c0c380bf01b2398408184f30f9201cc7d4900901f2158420689f903a61e5c0288fa5201e386c4028235047a07763b489e11ba9074e0658a86834f03e427987c907ae11c43048d271c8a08140ee823d1b9106461db8f8a830f398405f80d901f213cc460818712ae264c4d18c811379061e16a8563141103660b180d882af274c4a882ef12cd03661d787c902060644741857d172e386c115818700ea13cc2b08bcb06ce055c1f480d90a1906460a48153200d061e1d780f9020613cc3e484711a4e38a47228205172d03e608180f91d0615fc05f87c91c360a9c6cc83af030e081402d8239008e0d1c2b181d3034e1df435b870d0322064c0da864d0fa6276c4e78a27138d06463e4810301f2386c1538d9902a213cc0c841a7820603e43e482a71c3636640c3815109e6069a0e9c10301f21f2470d82a71b32061c0a884f3005e069e6968191815a028a07cc187054e13cc3e4815502a6153c07c8d26830f13cc3e482a700ea31fc0aa854f02063aa4284406f80de274a08cc9db1682271205fc10300ea13cc3e480bf0232064415381a71b3222f43be8e451c36349c0a980f908ea33c424a81871f1903e63e48103067e366423488c501f201620c8c7c903a6280c50c8191040a39120e9c41b0bfe006c05f8119020601cc3e48f8b0532074c0938e1a83a7389c3184127803601cc27987c91c8a0844693850f1b921194652812d1c9e0e3a05fc10300e613cc3e4802f144202fc7228e1b1a4e0554093850f034e11942388059042204b46e441a794422f3c678412789e61f2420d8bcf1d5102fe017810309e61f2405f841b054e2f3c3248d98817f1f2408180bf1b321e2c3428630817f13cc0aa8683017d04663e4810302aa386c2798119024e02fc02881550f92040c70d81192016049e3e4810302aa386c0a884f30c4e192420d8a03054e069c05141198206055474187c91c3613cc2838e27017f01d43188fff0bfe31fa049c2e5036a244203fc20d1e9901f62a48545061615a4085400d812601f43c88267005e003408c81d280fb099c093807f005e00343c8807d117626944da898709ce04641bc894a80fb049c05f82670f2600343ca8119128a0a143d7807c817f049c3c9879502320a042b38b250f5e02fa140c119005e00343bf8949164a3f9c3d94119812601fc017811884cf1e4c04989a3005e049c4c1807f1f922c944a381198f021dfc6d480b70232383a0bfc4b52065049e0498793024e1e4465083031e95049e049817f024e0aa4017800d0f22074e181826682ff00bc0e9817f09ce003409382850f2601fc65a8a570f3e0a0416487ad017a1de467285f70f9e1f4c2a0829b06c60d84241810a8593049c03f81d3001a0a140bf84e714ae0a040498791059232841818ed08593139c0068285027a22ac3bc84e7005e1e4c03f8cb5001a1dec3c087d30a860d1c073833f07220b22140c17f005e024c03f8791191e159c1408eb513650a063068ca11da1074e03f8791136a05fc2b38303194226fc5b481d282ff024c01789b10f2226a418189a7044a32844d641279036328405fc07f01261e443298d44812700340498285051a22ac0938dfd001a024c14688ab024e0a143c9807f1e8e1fbc4a987950d1e0c743bf83031fd625340398ac5036a0a02049c0930f2a1fbc7cc8793005e01fc65a8791001a0e043bc807d0606146a03ec7950f2600bc03f8cb50f2200341c0877900fa0e6478b85eb0606262203ec7950f2600bc03f8cb50f2200341c08779017e22ec4da894b130e368c1ff82ed017a20c41ab807d14de0aec1ac80a6817f1de4006879f02fe02fc3d68d93115d02fe3bc807f0f2600bc65a800d0f2202fc1ff898b166202f418c8303137d0ffe2fb85f5041e02f4164c6390a4105fe3c883031ead02fe05f82ed07fd02fe16782d102fe02fc05e82c907ff262c52b85eb131a3ad44c442c990620d5c1b6808f014e0ae415d834900fa26a42b28d290a8203cc1ff82c910850e062a5855109ce13ac27489a5116e26a44c28efb135a248459882ed07021c4c0db85190a2e0d5c1b684c9041e023c5ac8481095915464598997132a266c4c1899f19ca13bc1cc892116620bb40db8357041e0b2441d836d011e132c2b285cb02b603021b6c35906d90c2610783088a97251c27389488a3f1dec74687e48a3718f44cd4503841e023a25cc065011d01fe7dc807e862b268c3d9894684cf273c4e389b117c6255a03fc02f001a1e4c3c8877f1f020c0c03f8f4b1f120c546a284b9050a0bb42b1850b014a36ec13343158efe383c03f85870f021dfc18a8ae71c7912e66a28285164a099e4e789c717c226c2088c77f1c56191402c407f86061dec3bf88fd0fe2099c2c487e50fd2379449b4005800a01fa011c02302210cbe011832e8913008c4474485800a) (ReplayFast.packedGroup 6 0xa04768827b0dce342c056819f1e623c1c7be80f9070d0a063cf803309e614c428584f3014a02b40cf81c315e607944b082790f66261a0cdc4f30336325423a8bcb080e113a0cdcb6119623dc42ab40518f3e062402884f300661f0476d8cef082a02b40cd8f71192a32c42ab419b8f82014c02b8a110c16080c67b87e50f3a358c17187591c1101460c4802f0a621b644d9812b134a01443df87c3136e3ce42f68ccc80a31e7c09588ed005e14c40cd898705e6062436c89b3050201444db428180a6015c74f8a11068e08bc6528ca91e7204245d7850b082a02b2028c79f025623b4179802f0a62269427385ed00ae1de44fb8f3900a226e20cdc02f0a622694273818900a604ac18b8ddb04f20df44dc8e9f136e0a043f586fd047626cc7be81e10cce19ec0da819a85031e143e189e71e7232f44d94189805e14c43cf8189062e0c144b082a9050215fc4d284e7058e26cc09588ed130e0bac14287791c6a27dc2f485eb0bda18444dc89b5136e2cac3df87291fa225d2140c02f0a62261c2b1879f02560a0447642a98f3e04ac476802f0a62062418b89870ac63024140cb250ea906262b1802f0a6204d40c48c0900b21d5420e849908a61a1c34689b316d226e20c4c1890f3e04d409588ed005e14c413c82a9061226d480d83310d0e00cc4d9828106a230b44b0435186fa00bc29889a509ce17ac4dc82790f3e04ac4768ac5197206d44ba81e1053e0eac3e18c368663396403b817113b90c2613c80570cf6171c0c88d3d12c206d4283828505de312c07042a983121a3415483d701510aa6017853103121a3475d89b30552065436781b5136a17ac3318c2b136a26cc22784250c7d06263cf8135025623b40178531130e0bcc6da85050a0e0624184868d0552113c0d6819f136639042188315980226d2184c057176234f2154c68d04f607aa0c4c79f025623b40178531130e0bcc02c849916ca1e9209ac0b51a3904ae188881b026a086a017c79f045200bc09588ed1c1e206c0a3c311026b0e0c1fd412b861204ac0528188825725741778135133204ac600899a825708a42858563083a051c02c8c090255051e33d841512ba04d44cc82a9062a064418b89830662267c13d81e5032a08ec116819f1c760d443988dad01be051c0a1833b165625c21a8c76b0882195a198cc2712b90c5620a82ef026a26641148ddf038e070c33d83d7015200544c18dad01be05640a180a3054e0e4c4b8418992ba0bbc09a89991bbe25741af899b0662105420e8229079e016413d83150a1602b40c481c30c0e00d218ac41d12ba0a1417783cf00b209ec1af899b0662105411483150df60d444c183ff08820ae41428347069225c43e18b3b0fce06d446343ff93062574177876b0ee2114432587d90c8e193c3c781e5054e06544b8834911110f5e21a84d708a10d4605484d71b550c562b1827b0552268c14083150fa6260c1a383510d9e3df44b881c3045a0a9c3e48e52879f02d45e485630b2604ae09589a301ca1f4c1ad831713050d7e177813518022662198c2ef06bd0c264ae82ef04520c24198835f8d1a19ec816899e8663113c5b0840b0dae0cc2184c95d026a2664114850912020c24227845316c2126402c84e304f630b4331899b086222a472043098cbe30b44ae414b8286052c0714135845210841318e84805f1e7c18283d70cf61a1c4cd8999005e032407180e102c602dc09a402f879e08a428683cf07ae1a1c4cc89970d1a267c33d899b0cbe0ffc01789950f3e08a405b88ed09060c2455989a286130c14284859118120c241af8e408613267c4ca88b307ea006420688851e7610244ce8a570672292464584ef032e0c22241c99f1c7e260a204c6f1081111963878c8b1f6a303c3a3847b16dd10364cf86c10d862674204c7bf0c122954225842d1c4228cc00a43cf87ae1a344cf868713320ffc3cf8305083a105402c8409016e02b447681c1079e3b0c4c14409860a03846da835f01890f5e1ff822907ae0fa21ffc0b5078a04ac5e443e9860a05c400a81c50322016420e8453093214221ebc79f060a3adc0648d5701c603844cd830302c602dc4cc8135930623b41798c00805f1e7c18282f7006604d40b8802f002a09b60648a0082e30c140b8805916c210540c881c1046703143e6419183ce08cc0f44171883a13442294135838a07a4136825300b2391409a834f05c100be3cf803305ee0c14017801510aa05c2017c79f060a00cc1dd82f7005e03240b180e113060fec0c880a511da3cec4d182f31b750eee65885990b7a05240714191860a1f042bf83bb19de3b6c17b8809083a10545658059015a06443f543c5860a03920ffc68d03fd0e9e38c81ba871f08944d343818fa60d6c4c24067884a3a1a006c00d00cd0d9e0b28dad01bd0d8e53d8adc86b329ec76e431d9a022f4c52f86730e5e3f0a18cc155194d0c0e210844f08a612c419884091c450bb675983bc858f1a1c16342c98d0e3544163c7a90dfa0e9a140c057202d099e1888e9a848b02ac28542358e661afa115c7df1ada284210dc0b70622383c72180e08423181480141dd8b221be420e8f2483a71e342e641a7816e0c440d782c6832307047aa4187816a04ca09dc949170a25ca093c5f30e2618ec2558c8a823b199408e85f30e261f3c53889fb0d36120425587a30fa2))) (q (q (ReplayFast.packedGroup 6 0x12bc4c280b7010e1e3472a837704cd12be00689af05e212bc4af443f80421e8a10dc12b071d051e0a3821a871f00344d7894905e60bbc282895f130a0a04136854b135a0fa433d8687071e26a21f4c28104da152c1f481710f1213d42788f9f05c610fa2a5c68d07fd09b60b1826c8a0b00344d782f3130a0bbc4af82eb000625cc1d58c7b135237444d68665025e14144d386d10c320acc3e8451b82de19ec1408c330322016220cc00312e5103634381af081a1062059c67f0166122c37b8052816700344d782f305e225244af81af01663c8a245c00d135e1e9c2048020837b01a40de438b8e8e122c1c545178d0e36ca282c5e90bd6269c3438bf089d713040e487350e9e0ba2268c00d135e0b6c0104113822600344d782f313ee38fc4d384cd8b2e26a2089c31f001a26bc1e18f8f01170d2414382f305720c8c20283c906ae0f1c0898243026e022c55444a9801a26bc25487a50cbe1a2c0188311135237bc33189a6895300344d782eb05e212a44af44b5801a26bc3d28e3505e6257c4a4829f010d12c61528d0c895b00843d344ab8c0236c224ac1a30cde32ba0a2c1530289123e08485090a1610740578058848b0424122448383ca40540e18015088f02b41b3444199161c7c22d8464883306bc20c8de8881b166c750440b85e20e643d385c50791102671586d887ff05c48088014816702cc2cd8a4087f732946288c9b19fd0f3e18b8c68872713843fa85e702b205ac565876d0fda099452540f3851603ca0d6c1ad1a210e1e1ce83c887071ecc1bc80a509ca142a1bec08905a10d7e0b280c901c5024e45880928203040419f407f838201fa1a8c4cd008a2202198c15515790c56278842104c6388a184c2fd10a500be01583170502284418a802f06121824070c0ad0b0a038218ace9f1b0e29ea184c7bf0b2200bc52a83091a3e038420a8584861302b42178b9c850302d414042f797a61e5c21b85b518890b8e17f82a3039239d2154c22d181108d60c480a5046a00842c4879f168638943f587ed0f0a1efc3e187f91dda29cc154899f13a2254c4d689c30bda333a154c9f7129a2ef44c44235831200842c482350fea0aa44bd85090f1204241718c1100421e7c3d2865f13c2070c01a845309b60162154c2a905c702d450842a9882a127c01082350fea06243cf8705015a08dc11d87a50cbe38344f04235831200842c4879f16aa1d943f487830f0a1dec28482350552111c26a84411f7a27843d242a98042179c2ee8149174600545d88cb0846b13846b28aca83130084024c5890db100263ba82890516186c004804882531644604857f0f8632947258d4c80a710841628bc0805f1644604857f0f7e080c6544021805e14c43cf818900a2014c20e802100b21b644d989b7016a0a0409588ed130e0bcc09482f7134a139c2f6823516f2258211ac6d913660c141a7874d0629014e01785310f3e062436c89b3004204ac4768511016a016411a89b900a63b0c4c34053805e14c43cf81890db226cc0108511016a016411a89b90cce01444db812b11da22ec029845d0ea908d63468e5c80a7008401785310312144405a805900a226dc36c89b30a1213943c28a931372199c029849b1612114c212867b173226d2029c79f005e14c40c486d9136601444db85ed025623b43f5836b197225d2028c021005e14c40c486d9136604ac028875500a626d42f582350a22142405a84e500b228447b384f5021208345bd8eef091e10fc58442358042107402c80b5046a0a0618b8c28846b00bc298879f00a21d54010841d00b20bdc4d281890db226cc02989b50bd61efc09588ed130e0bcc09486e30fd6329479c8ccc825327dc4dc405380a21d54010802f0a62062436c89b3025619ec029841d00b202d4285877f0212053c0e1816115ea039475f89b880a7180c33d87bf0a22142422980b50212016474f8a110386123c5bd87e51ed60e141f181e480a3008401785310f3e062409588ed00a2144405a8059025208d44da867b08a6126c2478b7b00a508d636c89b3046a134423184a316121b0425f8a3f1e1d08d631b801b087e113c584868d17d23cfc4dc8b7b0da23c3a094c1090a110146010802f0a621e7c0c4812b11da107402c80b500a208d409480de846b1f2c11a81298252014a11ac3c501ca1aec06a8317026605445cd838680a302d4028419b81be047c05140f9860a031417240518212142a019c1d113c61cb435b40218f3e00bc29881890db204ac47680510eaa00843c187850f0e142c2848411082a02b401987c700a7000c4ba40339366045c02980330069014e0e18e4713690086017853100a21d5402b879f03121b644d9812b11da00844db81170bda00cc02980f9137234f43338a6681f30f5c0548a37130d014e36c89b3136a198c4db88bb08b900ce4db88bb0cbe1172010c02f0a6201440c486d900421a3433d8ed0804300cc02b80531c42113c010845080a701440c486d9005e14c40cd810901f2014a0cdc189141200bc298818900a2066c02980ad0469014e0298057033e182c78288e3188e08dc69e8f9f1b3a193c0f242358312142a0cdc6d916c210546b980f980a6182c1018f05046a311c768403380ae06243cf84f30066066c07c8cb118e903e63cf818900ae00cc0cd805109e61d5436c812b11da00bc2988c9508e2) (ReplayFast.packedGroup 6 0x27ec0e5848a81b301ac4d8821b033a261400580d90cbe049477d813b06b604e209dc7d1078e1b0413287690ba61daa092c19d130a012c0928973022613dc4a441259fbe012c14f80cd15a10366035809983ae26c2035cfdf009602644af879b00d6399c4a4406b80d6067406c8984813301ac0ce89850132252406cc11306ca25ca04cc00d135e06744c282f100d6002c26987c312e62ffc3d281b5035e04944d3406b833a261400689af1fbe012c03589730226252404c895f05e22ffc0da84cc81331e6c733406b801a26bc7ef804b00d6257c3cd829f038a122c779406b863e06744c2800d135e3f7c02582f100d606d412b8b51027501ae245838e809706744c2800d135e0554025807704ba01ac2df848b013101ae025825d00ee05540ce89850b7e03644b9806b05cd06be00689af0cc6395c4d440d9833a2614025815500ee16fc06c83651362197c129800b09c21dac3608a0b027312a44a440d9833a261400689af013302644af82f107b902660ce898504ba0ed44b9806b822624ec4a4404b82aa002c0ce8fdf124a300c1df84bd009626b403589a70132067425a8984813300344d786631f9a26a2035c19d01662612025c29f001a26bc005874100960f745eb866501b226a2025c19d130a00344d782eb04360bcc4d8894906e20b0c0ca81af0356301c752804a801713042a8800a802725240898972801706744c2800d135e026400989731f1e002c4d8821b0f4a0d3433583c70d8209943a185b91359002e00689af033a261400989730226252404c806b035e002c09c895f05e22ffc0da81250e6e24cc3378255204d049609284d2827339b416a8737024b1e0c53c406b801a26bc0ce8985002625cc0898949134e01ac4af8e6d1352198c25787a480d700344d789a7033a2614089894905e22d3c71a80bb17ae198c4d4873102920c440714013833a261400689af0132004c4af8efb05e20e3c32f812500d626c44348139134e1ca4282406b8cbe06744c2800d135e01ac4d4872908922f5a092c0990026257c386819d130a00344d78efb071e197c26089ab05ea0fec4d88449134e3d645eb8b410bda1a74398834703da0492224c00d135e18dc178860d0bf605f44a482991fe505f61ad8da1050a05f21fdc00d135e224c1b28bd6871f00344d7819d1c6a261217ac00d135e06744c289a90e6e1cfc12a825b1c6a06744c2800d135e198c4d383650b7226c436087030f9e282c2b1894909be047c27f4013801a26bc260829f002626c410d87a50cbe0fec1c7846313523e9439f866305ea269c5688e1d09c2148c06884170891118e0e48799169a1cc21fdc06b13521e64275406b843600344d7819d130a27ec33189ad134e1cb47ef80b2802702643e18013013201ac00689af0f4a0d941c7c00d135e1cdc4998bd7113e2e8a16ac4d31cda1cda035c7c3033a261400689af05d60bcc63d894909a60dc40358c590e6d04e600689af0f4a197c5eb83fb0dd217f460e40998e1a06744c285c1001a26bc45b838f0fea26c410d87a508c6269c331835d13521ca409c89ab05aa1f4451c84810131118e00689af0ba206744c280b30833144c75e438f801a26bc2e884c1033a26141c78ba305ea1cf42ae800d135e0bc4236438f801a26bc0ce89851fbe097c2458e350f4a257c17580cd05bd067600689af033a0e3c23184190a3e1fe42e889b1043615763d286d917ad15461308e928a3f0e3c4d6800d135e067423184c11036252428f8ba305ea1cec39e855113ee145c4d34551801a26bc177846d88da257a28fc16f071e00344d78463033a3f7c12f825509162872266c7a5091726b400689af0cca2f5c4d485fb14b111b60e486a888c7118c4d887f902de16242f04463871e0f6e4d6800d135e075c33284cd17ad0e3e0ce875b08c626c41ed85630436200400689af09be0e3c3d244638ea21d4c40086f9159629ec2c7816d07de178c20cc26102aa130400a43db96e61d6a1c7c75b033a00344d7816d02ce1c0c398854e849726c410d87a483af086c1ee419d833a00744d6419d83ae26c43fc819d0b1231b202ec20b040a017400a846308da092a0cec19d1362075e00689af0436122a0e5c1c7135106760e5819d0aa600344d787f9098a1d041ed83ef02da176402c87ed0de21bfc4d587110c6a269a0cec741098a0e3c00689af103625244af82ef0ff2072c13c8c070aa60f6c2a887ed01ea232428f86c103ae385c0ce89a8871f072c17f84db01eb1fe453d8b5f07d605b407a41cb801a26bc40d894903960e3c17789b112be1fe4773858909aa31b20e5c1cb083200344d7848b8e82122a0e5c573001a26bc0e5855c8ae700344d788010abb26b4245c9fb135200344d787a50cbe2f5c55f8ebb0915072e00689af03962ec43b7455389b629ea20cc4e113590f6e2c6849b0fd90ebe1d68bee8397072c1c8800d135e206c4a4855309c226b41d788db0ef61f0c4fd897313520a1c1ed43af8396094c40d89491362135400a83af0831154e0e584e10aa300344d78bd70f49072e00689af04fe26b40e589f7134d0f7600687a5135d0f6e06c8e171522257a0e5c27f135a0f6c12983dd0722206c4a48279039605542f241cb801a26bc4fd89a901b2257c3378f4f091602ec3cb8fdf039614a22a7c9a70a0b198c4d4437784fe2ae210dc38f0436)) (q (ReplayFast.packedGroup 6 0xe1e0068802870300344dd437d801a233a1a5c00d13210cde006880885eb00344e942e7801a25aa16ec00d13ad0b560068804858700344ed42a1801a268214ec00d12a9098e00689cc84bb00344e24257801a278212ac979180225da0a0c5410a8e050465b424b92ae159c4a542458f4e2d2c179894c833b0674512423f8d1a3822118c53b0649086e006885a83cb0c1434683ba83af105420741d5801a327c4ed41cb85160442080c2a7020106be35b805d0d6906b610583b5078106a600688cf12fe274c07880ed0221067674b849d00ce24c460d8df51c610586006898b131e26447c489fb05d610344f240e3833a0b6c80881a9035e07040d68d4101c6334403a81611c12137480c41ad819206b20d7c1e705be1aa40d181ad96a6307c06241a9a0223adc5a98d4109ae2d8416e84510802079c0d180c4833b07243cc82a30bf639420c6c6631a1e25320c4c31b00fb01f42b28544828730d4220413b9b2e3bd209cc28507f1030641980c08253182c258412589e20a7c3e38c131a5a0342034c0690881045e0ad8386822722ac4bf411188b6115c28140b9981202e2019c0331eba1e2c19e40dd8d660a9c056858501be028c0a18fe480f309ec11f406b904e0e240fb847f0d3d003e0748aa6801701ac4a480791362003c4c2835b001a26bc00589a515da037420584d112bd0376035894900f226c4007838080f301ac03c89488167182c48a4079801a26bc007898505e6002c4d28c810f4a265401882c90a9d01ae03c8973053201ac1b88066811b02341be406b801a26bc4d8806b00f225cc14c8a251d2e12746fa806680f3003c4c2800b022604ac4a44067816e3baa009c28b0535003e00789b1001a26bc10d80791352045c03c89a90062002c2db400f80f226a40078013132a019c05981530cde10dc29540b380f226a40078013132a1e5c00585bb087a19b2033c0791352003c0058067135a1fdc05985bb04fe19d463340b38fee003c0aa81491171019e4d38013132a00344d786670165004e007800b0a2616da007c079135200344d7800b134a004c0928995022207243d1865f001e03747738e4917ad003e0e48877001e283c05d8066822301e44d48013001a26bc40d81111291049603c89a9002600344d787a700f226a43cb881b129200344d782eb05de257c0e480cd05423a2c27e8e6b0a5d045e00987a6822331cc4af40d9804227ba03cc00d135e01e44d3881b1292002c06c802102220bbc4af83e90d1a2e0c4d64111801a38b44d740d9801a26bc03c89a70cc602ce00689af103625243d282ef0c82257a03cc079136200344d782c7016627bc4d68a930f062f12059c00b134a00344d785311d7901e603584f1001a26bc0eb80790cc6269c2108262813b164c0944079843600344d787a50cbe198c71189a680d7086c005800d095a26ba009c00b001a26bc5e98020801706744c2800d135e01ac4d4801312be0bc403c89ad001607644d8819d130a00344d787a501b2198c27889a713ce1ea438180b31c5501e60ce8078813338ac05c4079801a26bc4c2834b12bd004e03589a9033a261400689af00f226b43328125002602642c4809d001a26bc4b9891d022d027600689af033a04e44c24013934e26b404e80130de23602009c09d134e26b46c08e2b0d8206744c286ef1422004c05cc1091412123a009c0130a22104419c40138cb604b405c8e15002502764d6800b0e0230442c4834f013a1c140888c33083a1424288810903820c1406b82e4813b00344d7819d130a08c411d809d12e604e6089813b13f5027600689af013a045a092c06b135200344d78079135a049436084090dfe1bb44d8811d1355049621089a9001a26bc0ce8985016638ac4f38789021218cc0d481179c7e2522059c687035901e603c89a700f719fc56f4079801607644d8821b001a26bc0358c01135101ae005819d130a165c4d3806b00f2076433989b1009a26ac7ac8b4114160d1c03d894880f301ac0598589069e06744c2867b039201e44b98113129204e473682f9053901e633d8079194a107426d845280f319ec08b87c30b1201e40e4867b069e1e6426a8fcb1b5e03e203cc1c90cf60d3c2cb819d185e01e412781e4822f0dc403d40b3801a26bc2cb8bd7049501ae00689af033a26144af82f10b2e269c005806b136207644fb89ac80d7257c0ce89850b2e269c00689af05e2002c5e983dd02ea2524142804b9b7a1854505400b833a261400689af00d6012c5d1800b09c204944d48673016605d46cf8949097a2bac229811306b62c0c68c89731592045c3e841258096002c0ce806b024904e60848a090489036610d80d8824b086c4c280d9801a26bc1ee86630166269a005c9b1033a2614025800b06ca35ec4b98113129212bc1c9404b935a06744c2800d135e03644d486651c6a257c092800d135e03644d489ad0cca0f6c4d8800d135e06744c2804b001635ec4f3834f0a12269c20884151aba26ac09c897302261e9409dc4af129104e66568829091d049600689af01b226a44d68665033a2614025800b0f121dfc3c2878d021213d471a895f066e06d40c68b2f03aa26aa06cc19d130a012c09283db136203644d64125801a26bc17882f312be39b44a440d980d600344d789f70f4e06244d3406b9fbe01ac4d880d9135a086c00689af0f4a) (q (ReplayFast.packedGroup 6 0x2c0c05a83c50bbe054c57580d504ea06cc1d842ed803e10d42708daf04f6120c11d819f0ed602b41b387308277071c6e3404180a211b4020813b1306101c2af413b80a211b409d804105d6144c346801f09c2382425f842d19223fd40b88e2b1d9905fe25e84cd05d90106236813b00a20bac020817f05f5157e7ef8baa85f70d7c00a855f08420bea2afc4d508a61a1c17dcdc113150106236805105d60d7c09d898b131e10945c789830082157c52985730aca112c6c484d5002a071481a8f890b12142417d85110f123bc45dc45738a2a27ba2b2c13b131610844c4841100a21094529898f0672262c2f5898f128a1b0436886c3090226343df85890fd6329465c896e8ac3112c6c484db09aa40d465284ae8abf014409d842503fa006c20a810914da3e22020c0fb03fa26241a785890ac62da44c9403f848600fa013c041004d0006144800082831ddc0a0455d950209720d7c0b3035d0476362811c82eb05d4095455b8f862e2223ec79708f914de29b85be8ab314dc2ca45578a6e16ea00bc537002d154629b8f86803314dc00c44778a6e11da239c53708e511e629b84788a9f14dc2db400b8abe002a2a3c557001514ee2ad800a820b0414005452f8afa002a296c581001503fe07f800a8207040c005451f8afe002a282c5830015140e2da800a8a0316b400544ff8b56002a27cc5a9001513de2bd800a89eb15e400544f38aee002a275c575001511be237800a89bf16cc005447188e2002a234c4690015134e280800a89a313e400544cd89e6002a25ec7c1001512d63e4800a88f71f1400540438e82095a01fc21708f5009e01f804280030004013403987c200e217bc2f719b90bb63fa8b1c835f1f1c0d7426184c20bb21acc05706b10c0e2cb830281f303ec07c42fb8212390202dcc2100b507fe17d81fe874b1a341d243d98d0e0f62054c67b01510ec633d9014865b015c19642a5876233a203fc2a500fd0f5e33983d685c719ec17144b189e2388a257c29f185d12a63978e8887db011c1f640118ff2004223fc72f16b911f63018c6e882f1a1c75d44078d1a4042137c3ad04dd0ffe3018fd887971f1c7e840b38f8e02ca1dbc4f11a1d0176106805c870f16446c3409d854a02720bcc22702f10cc63038fba860f285c17342fd8eaa0b0a170d00105390b663f08262859b3fc4161425985b20972119c9eb053907f620b8d8882ff11b4028898f02fe04ec11980fb082a07f2119c46d00a2263c0bf811f1306071409d87e10cca0bac599823305be0b843be877f0a2e3e2481a858911fa142405a841501223bc4062423384a630340f48f5f0d0e34fc00541fd8a2e25ec2c48f8882ff05fc212813b0fc219945cc898c82ff04ec3f0898d0cca2e6409d87e10cca27bc2368945171e260c4c6824102761f8445782cd165e109c28a8a5705160a2417e8e068277014423682eb01c70d7c0e4823080a311b4175805105e6038c4c5813b02b319ec0ac413b88da014417980e3131607241758675092210ec398898302761aa20aaccd9066211fa071c46d05b600845a3846d00a20bcc16d802102aa11b402882f305d6038a09dc13b076e1204001896e82ab27bc4c7405188da0bac4a2894b03fa00844a3817f02aa08c402887e084630a8c33d852d02b23e9c7e741fd85b611b20bfc46d03921f84289802100a301444f7895282ab05543f085310a260bcc5a5894d0d0e0c0a0aac46d01920bac151852c829b1584005413b8a26008423682eb05e6032409d898b0392013433a847d0daa14b416f84250f1a05340aa8c4f2012002a09dc46d05e60bac346813b01c70b6c01080e31696262209dc68d20220d7c2708d9f0fea05fc00a405188da1a3480882eb00a204ec1af84e11b3e1fd4690817f897e12f43b38cdb1fea17743718b04827711b43f082db077e2d2c245894c80a3013c4a2846d0d1a40443f0813b05b60144670824482b3072415185c703221d8460b413b82fe11b4175835f1a421354236804f09020bac09d8cb108a210b425b8159147e08ca0acc945128607f470c839718b6158c36085dd0bbe0e1c0ac876b04ca0f2a0bfc46d05d604ec1af817f1a4104ee34686871a89047e066830709fa2f944fe8fdf038a3e1423f825904c21e2c3c380fb080e1afa027c94509021f8423682eb12a2013c005813b023e1e6c066830709fa2f947ef81c51f0a2f6423f8391128607f41418a990462295a09dc04f0016251424087e108da04ec16d84a8823f047c027c95109021f8402783fe823f251c24087e10016254408f8425003e0ffe4a98d970239047e2d18c4d0f4229c2027c9450fc211b4175804f09523d7c6cf84e11c120d7c2d584b7097e3fd441c85590bbe047c1ff44a9877e122c122404f809e0b6a248c6751586123e3c5874c8917014c2108dcd12021c0a240c95705860bcc4c9447f8f36033418282e485d338cc16e82f5147a09720e7c78b0f36181c0e7860501a20ba2006c00d1a2d055e006815688db00348074463801a3b8208cc00d02310cbe006832e84a300341284457801a34c20c0c00d030111260068fee88830034795440f801a12420d2c00d0349103600689e8881300345c343fb801a2262067c00d019d0fe60068eec87bb003476943db801a3b221e0c00d16910efe00688ec8727003457c438f801a332a1c4c00d1635) (ReplayFast.packedGroup 6 0x10cc2918585002a2af41398e8103d2068c2228f150ff2179215ec46d1ba23a8c00f83190d9d0aa607f800a852b2e0c12c42938b2e026c058427d85ea0b745d982c281631a1c181409b85921a1c1cf84211a9e158c258878b076e166c25585ff0136130c57d8425086602c413e82c313aa273c6b089d884fb1f4c3118347075e0cfa058c3b70d0e12c4164859b0842353c2b180b10586273c4ec848113f5068627a84bd0341090626084e10d1a1d9a10ec7f50fda35ac54f812d13fa024427084431f6101ee3c28cc6800301ec00041f789e613dc02c41f388a212fc704407b8b1201ea0f8c1670e6101ee000807b0891075e10e8000839f000c16141cb8a22142405287890f0a320c31987eb053a11b440341a980021b040d484490aca1fd467a8589168613843c2850b025a24fc04841a980021b0403d855f058640f43c488a48343134c2a3418980060a720aec5ff083618b20adc10500150006000825d0d82108416288a4826b10bc0fe40fd8c022ff2076c4bd00f903ae28184df002902fe25e87e70fca141453d40638ce610ea003c197036e060a000c60d0aca112417a800115261e1c3e18113000e018c05f8287061a0a7205fc60d0aca11240008007152612f43c182f50bda02fc3bc406395261f0c08984bd0f060dec14e8063017f139c0d44063850e32f2003c60d089215940008a930f86044c25e82f50bda1b0403180bf06f629ec14e82870ef2139c00340bf8fee0bd43f68c0904fa02fc039868d1f4502fe3fb87ed181209f454987c3022612f43c385ed017e01dc07680ea81e71de427382a081db0c345d5829d199e0a82075c8d118c502fe3fb803d175a1b3a031c60d089215940008a93097a1fdc36080630fda302413e833319e6155a031c60d089215940008a93097a153c1c38a7a8003183422486c1000212f4266851f00c6142c032c4cd00fa0194284407d8a8e3be40054065974e2f2c763853a80c712f428f87eb099a03f2030c6070c0a02b2007c29d05ce11b450d4007870e0a82000c60d08920bd42b286cb0d920e04360806101da001c0078241002a16741a5839b00ca044c3e182f50bda000403e891d06e20a643ea8c09045a016a000c241002a044c3e1834b05ea0df414f844101e6032414e800105d6221c16f82a10382139c5ca80be801f0e042ce834b0736044c3e185ed06fa01d407580f3053a0004175854b06ea04d43f540018bda00041b681210216210c1858063001d03ce14f83710a3903ae1b7807d123a0dc414c87d505522e1203ec2e706960df414e846d16f200041b6830b021501962ce811305ea0df42b18569123a0484085829d108615a42f6800f0a7229ac031c1cb0ef1003e03186a303e20c2c03e80f30ef1001e076860d0892018408987c307020bd436586c90bda0df4360800f08b21a8c03285630ad21fac48e8121021e0d1c14e883710b207dc003828902ee029c15e406582260bd422c84a50f8616742a085450d46139427380e703da0a841c38ca508ee0d0c3c582a7085e075a007c06102260e042ce834b0c1a112417a86cb0d921b0c1be86c1031212140ad85cb001e133c43d887f00ca213c075854309ce14ca0adc15d02b612e20c4c7c306960df42b185690fd6043c074834710c606ec1ce815b1ef503b6306844900c2044c3e183810b3a0d2c17a85650d961b241be86c10e1a1c8400687230d2603b42a285630ad21fac48e80e9068e062408b81ba81db0bd43498723001a1c84386860d0892018408987c3070216741a585650d961b241be80e701da0e441ce840f0626068404785690a820a7c1be84e509ce0c2c0ef82a102e6073c7c540ed81ce1f0c1c0859d0d8203b448e85631812150419684e715fe06a618e82a081db0d2c1be829d01da062614e82eb09221032076c59d00020db4074810b03760c2c08b8b5b0a8101861a58397063e0e042ce860d08920bd436586c90bda0df436080ed0526018434c85790352158c29e87eb068e0c9a030c34b072e0e042ce837d05ea1b2436580ed05260c7c30684490aca17b436086a30aee07cc0fa85630ad2062403e87eb01d20fd40778321037601842528d8508f20772076c59d0e421c8c34a869301da15a407481bb01de15243bb832a85270dcc30684490fb21e1418f83810b3a0bd436585ed06fa0a4c35181f500fa0c842b9429386960e5c1c0859d05ea1b2c2f6837d0d3215e469583930a7a0cac14a829302210e4e1c0859d06960e5c2bc831f0353150c0d4877886e70d2c17a860d08921b2c36485ed07020df436083730f860e4c25e8113072e15d43f68563181203b42bb86990af22cfc2a182e703520c8c1a48f51053915e63bb853f065515de351854103ea13b40c440ed8e421c8c349854501de03b425c45758f8612f41c98785068e1f742b9ce0f00c10f4e69580ed1ff501861a58113072e1b2c36485ed06fa0a7414380611a9610121b9c34b0c1a112417a85650d961b241c0837d0d821f9c1e987e5068e0a742b1851f181216741b9811300c30e5c1438323080a01840fa84ed063506a608982930351159617a82dd0d8609722afc2f50d8a0b72243c29d0b821e9c3d283bf05920b82241c1110a910ec6417801485f700c44a742758f32181c0e68e5083671d1c243874a81ab0d2c010859709c2007c0ba8453083a0bb4715805902d6))))) (q (q (q (ReplayFast.packedGroup 6 0x253c26b80a8813701a4177802508da026c32f80c3028a0af4170414582ba03f40f48109015a255c793850a8187026c32f806905de00944a580c312ae1f4c2b1814502ba03f40568aa0828b1e8403482ef08da09641708b4b129e03be1eb80a88187026c077865f08da2a4c0a28593018503be3d0806905de228c25e87bf0f86055c642894319ce0e8c60a832301de03c40f781f50636131c1aa41458cbe00942368a930fd60dfc061409b80d20bbc01f87a304e6051401080311a8a145c04d414584e6407c01f806905de255c23682eb02de3c9c57b86d904b2351436880310e8a384c262814484e71e8c15e818588da09fc010868d0d9e0a0401886b31efa27740c280730b0a02b4772403f804a11b401f81fd8fee07ae0ed803c83d31fe42c48a9f08460d8a01fc46d0f4600fc01087f902bd00fe03482ef203e228c012846d059200c4017838704b23d5c0ab8f6303d2162401f894a83d329ec1b18b2d04e6252a061c06905de11b411982e10bf6105c061402588da0bac06c802504fe050a0d1c27f15961fdc0d141438d1a021411d81ea80d716bc21e847d0d5e070c27e40478f9e0b0a012c06b01b211b41758025012e00ac0238408812f05bc0f48700804b01ac16e829d06fa036412c86c100d20e04012809703fa055c037845716f20acc27382a11aba3c6c018826305d2088410b814285671394360851f0a12104464341fd88da01a406c825900d607f4012409788da01a406c825900d6009416e82eb0cbe06040218031012e0364034829d050a11b43bc81fd08ad025e15084e509ce147c140850914220eec7b88546804b0e0414e828506fa1b0416184090cf600c415080250302025c12fc779152e1f443558c5509d20114159886f043f104c30e409785420e04142837d05d61dcc2f785f1187e2a5c3e787d10d5631540858563056a133414d83bb0a7602f40738096804b0b0c14e837d0d822a5c3e886ab18aa0114159886f004901ae06c825900d211b417582ef203e01ac6a28031008e00845c14047806205bc57b8e131d6e054c10f80471d5e3d6a10fc67b0bc2177c01c84db1d5e1c2a035c0d900d20bbc170901f08da097c0ab8d051a1201ac4a5816f03d31fe40f4870509360b12035c06905de228c06c82590d8200fe139831f166e284c7e28a3d0e8e1d1460783f7043e2dbc1218177099221ac01f806a84e7228c642894316163f1426484cb0ef22cdc1fe8a3d0e8e290c5b781f5007d097e23681fd85022842099c0ff1c2a04cc26980af08e2002a0c3c0e5200e12542a6843103f903de14e846d02de000c3e781130ac603dc0c341e984f208f479741d18006044a0d1c37f079d04d623786b481eb11bc27f8546819f11a42a3406980d2097c4b2406980d20b9c0d1901f01ea11b4067825901b31a1c06bc3150605033e31b82e70c1a3eac53d838701b101a6067841101ae0b9c09a803112ca03d40d1901f08da01a40b481d11f561994017838702ae138c5b38b98819f068c1738135006211b4034816903a2033c7d540d7826a01a421981e9089612cc29380d71a3d07a60d182e7026a00c4236806902d207447d58411019f00bc06741d188da105c34383d900b2114c24c8418826b11b4034816902c60bac0e884170d0e0f6402c813504e5074617380f503d101a617381a3203e03d412f89650cca10fc0d1825f03a23eac4b282df1a9e302410a825905ce068c80f87130cca03d44b088a708da00bc6a781571f3a147c4888b37044201a216fc2eb05ce039423681a304be07447d5825912ca03d44b0802f0a0e3e741e840cba00e032c25389dd002a09e45b0843300b2125c22841d184be074423682eb0d0e0f642538273200e2d8474c427385ce068c80f896501ea036212fc59705ce03d401881e98042068c14a901e83a30a0423641a3891611b40ed82eb01ea1a34367827f03d606140e88259034602120edc6cf0d1a09fc12f89dd0e5e02a20d1c68d1fea135c05481a312c9074617380210d6603820d1cb4b05cd01de346827f00ee135c7c989dc826b211c1d840f585be135415e81db08da2bdc0b782eb026a03d401880cb12ca005413981e881eb04d415e846d05d6076c16f84db01ea05bc0728af703a20c347d5868703fa079c0d1854c861b2bdc0b78e1302a6146a0e8c2eb08da05bc16f84db01ca11140c88bb8826b11b417582bd03b60b7c26d80f509aa2bdc0b78135002a032c18683191a660742186c46d15ee0b7c26a82eb02de0af40ed84db01ea04d400a830d0cf6070c227841500750c362368af705be0bac0b782bd03b6136c07a8321026b01cc0e381bf1c263eac09a858485bf0af40ed846d15ee05bc175830d05be01cc13981c7037e384c1f889650b0a1fe409a8f1485bf2bdc0b782df02a63f7c70942df82de039416f85e50ff20c64190c1d109563eaa18cc16f0062070c218803b1c250c3657b830d12ca19ec423845115d6146a186c16f01ca07a413c82c51e2a1a1c20f845103ce114c02c81a3080202ba162c7f9180e179a0f4c1e907e21a1c3fc8f1483b70bac236816f01ca2bdc0a88e1300622594162830d08a2112c16f86870b5e3f7c78a8abd04e61fe475881da861b11b417584db09aa00541398abd03b707a40f086871ba63c543fc81da85bf2e743f942c585d611b40b78af702a2384c0188965085e) (ReplayFast.packedGroup 6 0x1e940c3830704ae31240a780bb02ca037a0dcc58900ce23f45578509016a016420a8e9f047202b45fb87a50cbe383412b418d8f7e019c0128555054e06243c4877f021208343d387a50cbe0c1c12b8c53050a32940c3844c831340fc3df8aaf0456370a039c05f00ce00944a689f712a5017e0338025207a165c2108f770dfa1e2402f403580ce00942c48ec100e6321464687a70f4a197c18382cf05a206d405d8b03030e11342858b7d00b21e3401a8108830f029469d823480e7019c76080250f86061c3c484e50efe1e3426681090f4a197c1838257050a070c7e583b900e637cc3bc407380e60b4444e80bb1f8e096c58185510689061e03380250b1223f45578ca5046a1e9a0c2cd090ced05a603384191a9e10541c384f1004a0f6c0b18c8507f20ae41a48aa51e69058e3e18ca5054e04b46cd87ea82a7097416e8d5d05e9019e0338d850b22054a0afc39712e905762c884bd099a01940ae850a80cb1334032850a81032dbc35040678102019a0abc7e902ae1faa02dc7c30402353402d855080cb12f4032415d88d201f20abcacb066d054e05b844c8297070416982e503c2054412983bc811b0234053412d8e0a032a06bc2f51732098a065c0591812142c09687ea800313c44f382c901ee145c2b18001008d015640d80d70b2201540a582f5071e1efc74f8a1107aa0f841f2836b0226054c06582e715d22d3a0a9c6030c6e015c3cc83c105a6337c07c414b8d22164414e8aaf0b2e139422b80f39972044c3bc828500520b9a06bc59115261e14557409b882a0842042c46f0a8d01a600d8c9d147e0154239403f8f2e2bc429240338d1a078a016c0ff02963274082402585d611b40348025007e0df414e8285013609fc01682a101e6054c1c08157091601d434686cf13ba3df40f58259010a035c0df87f704720b0c0018113096a00cc0eb825e82af00fc079809b00d20a74142802508da1dcc2f4807503b61b3c13189e314ae0bd423d86b682a70af404d40f388da026c01f802501e607f416140f388da026c13f803f004a054c08980f300ea1a340ed86cf13ba098c3b589e3037e17cc26e82f51c9e1f1c01940f3807e0a740348285005a03ca0a9c03f0311052e23d84710c121ad201ec72703722442016c46d013609fc01f829d004a0bac01680750d1a076c367803d070227747be89e3037e3d743fb82c3091638ec0a581d7187e000c089833b0d6604120a5cad503a103de28b8292813700fc06582c300d20a74142837d08da0bac04d81a901ee0964204845700620a8409a825f070104d614080310cf605bc0af8af681ef0a4c04dc03f0196026c01885170811026e01f80cb05860b7423682eb013605bc57b8e1302a2054c09a85631d56177c26d851704b21024368867b00723abc07b8058826b00fc06582c305ba04d4368851704b904d601f80cb008d026e01f80cb05860b74012846d05d60e04058825908121b4433d884707761f3c2b1856708f6133404d853b02960052072c03104ad032e2368025019629ec07280d904b200fc16e82810fd63a7c3c2818102ae357c28440e581b211b41758c0904f2039411680d70cf63df2072c46d004a03f4604828101b20964065803f05d60d640ca80e502c604d42f485eb08ae387c5fd8262826b00fc236851f01b20964034829d050a03cc16e8031005e010c0d4861881cb302453d8eaf200e03940a885071c2634f4017865f0352115c30c40cb80ae0154065867b03f21644065815d08da19ec09a805500723a7c01f829d00d2115c5bc40cb807e1644236802501961a1c07e815d07ba09420aec4e5155d035e4f18f528197035c06584bd08da04d42c88057004a0bac04283e30fd5032e01f826308da04d402b805500d20a7414282eb01ae09640428bdf07c60f9c27380cb054105163438bea826b1644012841d153d03f63fc80fd1f5e154c636413388de0eba080c7c702de07dc08084691c9e04cc02c41018f8e28cc5bd801509a614042a340ef8f56180c23d80b30d6a11bc2388469075e0054727810081531c6c1d3409b8c061ccc09a403f80d20bbc0778943007e026c1a3846d05d619ec0188145129605bc57b80770152384c35d833b049e079c0e183190d4a36b20a2c46d004a00fc03a901f00d20bbc01889470a62165c14a40a980623adc709407782de061a03ac0a900ea01da077c03f08da03bc01f803100d20bbc0a2894b08da05bc14683a3007e0bac57b8e130176054c16b81b50a35051603482ef007e17042cb803105c210fa07ec7f91e5e1fb413c8c06807f01a417780fd028a35146838233007d051603482ef01fa407c6838233129e145c0ab811d007e255a07ec06905de253c04d8347004a11b4175827f04e6197c331825903b6105c4ee84a70ed605a426e8058818711ec35a83cb08d2016204dc06905de026c061814502ba03f4683415d828a030c018843e828b05740a2809b0e1a01a4177802508da0bac0b78dfb1a0e0a0457b803102bf384c0a98151186601640af80391d5d0576346809b00d20bbc33d8d06828b026c03482ef028a1a043378d06828b026c03482ef028a165c6834145804a030c04d870d08da09fc3b4880101fb06143d140c381361c3403482ef004a197c061815d01fa0424056818d0b2e253a061c65f00d20bbc012846d04b20b84331827f0ed6)) (q (ReplayFast.packedGroup 6 0x1ba458385fd17820cda029c05b0036165c1318067053a0d2c0d482f5001a17cc0298113050e3dd434d877908aa37341638aa10a7e03b2029c01b002e156c19b86f300a5016e00d8067002e014416484ac80270a24009401b8036019c00b805f0efe133427881091a8e01bc1be834b053a0974089838100b60a841cb8349050e33341e985eb0bde101413180f10cf6070c09c8af500f60b9a02fc01b002e019c02f838100c2144c03282db004a01ca032c06100ce017c14e834b0036044c1a484bd0a3e019428580a500fa11bc03c800f069e055203cc51f097a14ec0738f7480c3019c02f829d0696006c0898349072e0a1c00b838104ba0df423182a107f6039c030805b199a0f4c07887bf0bd617bc131813905ce0a8c708406180ce0a741a58113069212f428f8065001614ec285846f0b7a166405281491402003a02fc067002e014405a805f131201843d2405f80ce005c00d80b500be01e40288a630f4a01fc143839706922cac2028f3d05720c8c0bb80f1048635dc4188827041e339c10c407f92ee198c018897880f301444a687a50cc60bea02fc0b50a3e142c033801700a21e9402f898900c3198c018898a80bf019c00b80510f4a029428f8d4f082a006c032805f00c22ef44bb8663015a0cc44bc4061929a121c3318131129d017e02889b312ea252c02f87a50cce022a020c4710135006e03080171a8e042426684e50f121f0c033806f053a097400d903f041a0cdc37180a316f63ba417384551a36152407388c48037019c00b806100de097414e837d099a04240b9878d09ca1e240d482f508ae2de4173801b04c6003452b828b0d3a1a6c0f6845b0382064c107819510d63e5a00dc067002e018403784e5053a133422b8b7905ce042404e801b0efe1e243e181cd008211fc33984790caa0774652820680831e343c4804080df13c404440618f86019c00b80bd04ba01841c38ca500f240fc19b81310dc6098c0658b2d040a0274037879b095e0494560406f8bd60a7401282e7050a01bc32f80dc80f3018400b80bd0702019c22b80c105b60bd40d4829d06960df4012840f05ce0db41428d9312422de41ab80bb09de297c131800d036e044434d4061802e02f412e8067053a0a842318061207e01e419b84e701460b9c14f807f017340fc3e1856318121f8c2a1820501ce0d0a051c6e316f217a41c4903b016602e2030c0bd002e118c150825d00ce0a741a5831f03520bd422b80db09ce29ac3bc828b00c20e6c1ce80a308b6116419740a3861e1c8434d406180ce0a7417a82a101b6139c3bc828b05060d2c5bc82e714d606a41be831f00c2003434e869b08b60a6c107885710d629145b7861d055e0ab41e340618542036c273801708c61f0c0ef86050c0e01fc03080c50ac62e5405140db802e030628f807e817b02d4033801700a21e9432f807f013a037205ac01700ce022602884ac80ff1f0c557850b194a02d40ab40798a3e1f0c81f83370dc62cb401b8ca480e716741a58113072e0a741a482e7001e364c1e98089011a0e54060406f971a065403c405f82be261a01bc469001600b601681030bb5005e00b803700be35ac2788589043a02d4565405f806e05fc3fa858903b213842f3816b02ca2b2c120853680b70a74150811308ae333a01bc0f700b604243c284e50f12005c0338037053a097402f8113050e01ec5ef826280bf097403382dd0b12005c1a7804100f6095c1318bdd158a17ac21281b502520c142b081951855010612e82dd03520bd422b806f147a07b40e0807b0326095c5b5403780ce016c08487850efe005c2c4805f069e01fc03982570f4a0bac02082d902960b4c1af82f3032a399413080371652253203fc34f00e6095c3d2830500820b640a582f3032a25347b18a4880bf016c03381090efe005c2c4805f041a01ec12b87a500fe0c1402082d9032a0d7c5ec82f3002a25345948eee80f70c140ac405f80e6095c71984610f4a0bac02082d905a60bcc31d8d1b00be109426a8b8a80e70d3c03987a505d60562039c65f060a09d202dc589002e0d3c033903d11fa142420a805b016a02b41828091038240d40cf8ef10efa052a02fc94d12a23d8c1708c8680b716242848415083a23f481e834f0f8632943f58189016a02b40b1812d00be016c11d823709aa13fc2ef80db1e81018603081de80bf1f0c3f583a1095d00d61798040802f162403380170fea0d940ec84e10bce05ac0b28acb16862a7c03d8cf5070a2fdc1178239082a23f4199876d015a2eb410940178b1200d46a78d510822017c00b80e502a5017e2c48bf31a9e105405680b5070e016427887bf0312284430582030d7a1adc774847309f22f4c29d8eb3020d005e2c4803517e6353c20a80ad016a02941c384f100be019400b816880bf01643e182a7194a080402d833d09f20dbc23a8546806b02c402f8067006a0a74173828505420d2c1be80250b820974039878909ca1dfc2668109167633340b98d9317be06d42f780bd04c60b044418535189e109433d865880e7019c14e834b0b1223f40c480a502260d24007405f80ce00d414e82e7050a0a8416e840f069600942c4806f059e2cc405e805f08423ddc37e81ca80bf0bd42fc837d04ba115c51e8779049205ec28c8bdd061100d603380250b12017c01a8073031a32140dc877f0f4e) (q (ReplayFast.packedGroup 6 0x4400289d900f2264c3d3806300620bf2031c0110cea005c176896d00c6364c20e80bb1606016203cc011009a2762032c67509c236bc198809f00c901a62b1831d0146297a031c6731b9500164a689f712a6001401187a700620efa011c4e1099a19d41768453083a2eea002c01112a6018c4a0894d1146255c04489450c521e940458c3f12960d740118c5b10b2218c4a18069000a1f3a034c67509c236bc15386030e5204c41e5894709ce168c00f83d708a61094034841d0a42042405680590176066a002c01112ae15b4451856b0216023c61f894b12a23424002870d06261c8c03285a500f2251c0c2813709ce0a441478482800b1a7434d8d9508b6001459d408b80222534031867512ae1b0408a860f0e5204c44a38ccd190a02cc3d587a707ae0efc00a84e11b5e111a044c01112ae022404587ce813f297c6df8730811700442b1824b003b187c0f8801c805713640b6802a8113004433a89570d8204543948dfb01960efc3d34063929a27dc4a980170f4e018c1df403b80760092041c011059a1e9203ac011039d0136041804d00e9020e17f848f05c5019e39480ee806709fc00e880105fe03f4019879b038a07045d68fdf09fa381202dc04d0eb5015640083ab0eb6007413f82ff161e0fb407e87491759013613f8317028501261b081991b2100b607f8c47005900e62708db90bce17547ef402f89f213442944017860a005c071402b86d2035a013ca0b009a06a200dc0111312124c4e340178ce6200413f81c905c60bfc00e80fd0c8e371a008c011004e006a008c0170036004437986811b561fdc13f8c6505fe3b9c01583eb0f062c5453d4027802e1fdc0d181ea8023006c078801b0022009c00b87f706f62a141bb83df159600e2013c027005e022201cc1fd002d00ae00b87f7005629ec37c8f650fc900ae00b87f7156d004600b801b0022005c00d8e5f15261e0c3c38e7708c212f43bd82ff04fe237c013802f005600e44a7899b199e25e201cc02113e6118427380390106253465c897680732d2c4e04027802e006c54987c30226397c22b802b053a0a1c013402b802e2a4c3c38716804f00bc1508ccd0979006e076804900360bd40d4801700aa0bfc12e803904c617ac12b802f0542009c273802b0ff212840898cb9053a0dec0e982971ea232ac048402b85ea06a416e826304ba095c1be8381165e0ba45cc8d5d024e3c6c0bd8249042e109c232402780920b746ae812714863f1200dc04905ba00e4131871300aa095c12e837d002e0f0c015838100b624440da801b0d822844110810d0bd6009c1c586168037006c06e80fb099a147c00b8cbb0f7e1fac53d8c0508d2022c20e84a30efa12cc6bf405b805e012400b802b0702097401c825705ba098c38980550bd60a842738ac517ba06d42148427181e1de401782a109ce005c015846305fe0a0c02d829d06f63d4465580e680b70a0c1be8017050e00240098113032a21d41b583ab065204a405c805b1679015602482dd0072098c02a82f50e1e06a4173825704ba00bc150837d002e0f0c597803d1e360ba40db821704d23c4442e886108ce001452b4055805e012412e803905ce098c150801710360a0414e828517c2147c00d80de80771e640e482e30c0e181407c40398092097403380390352115c33d8017062e01541408d3d00b2104413c8c310c3900e633d804900ce005c3df86031976206c18b8055050200e469e8a1100b2105452a82791e62064401d84510ca2053a033c02f00920a8400b87f900ce0a7404f82ff0f3212840e48113050e19ec17182a30bd2181c5878ee7086a195c25d84c1199a068204fc049002e1fe401782a1017e115c04f858909ce24b410d402f805e005c3fb81a30c8207aa07ec16707660fc2078c011002d035e1d783ee805f005c40d80ed002e1904024802f08ae144c14e82dd05ce00c4131825716f2035c25e851f01e1035e0d482f504c6049c1be80d709de13b42158b2f10e206dc16040f1802e0e1c53d804904ba0b746a787eb08221b0419c40ed81da0a4a024c0f101da0122078c293009103b62fe86e91149036e0ca8a8e8093005c06d80490c82008405e867b07d100be017801681cf302474f40e58c8210fa06fc15d14f63a7a06ec4cd0a3e105423880ed0a1d036e00b881b004a01243d2825701a300c425640cf89a203ac042401b8a3e006a042c0850a76040c00a401b802e0dac0678e9f0036134a067c01706d61efc3f58e9f055211c423786ad054e0ebc59c4041899a0102065c67b0c060bda04bc781054e10c459340498092005c0158097002d01de18b80768183197c0c54097812e03f205fc02b002d02f612b87a2816b0d3c1718e7b014727b45be409f802e1fe42c4892d005612f426680bf11b6235411e8f7314f603b45e3409d836e07ec0c1409b9a4a1502049c2eb0e29022e3df8505019d022601080250f4d020e331871d1c5a0bac049407f8206140429d407d8aa22312035c65f04ae10dc301806b13fe3262030c06104ad01e61e68083079101ce3cc814e80df01ec012406d80f61032029c1b300a5019621b8fed1fbe2f4a030c43717a60cc433d85b11fbe13ec2958fed054e027c068825b1bda0d1202fc0ff00b1016e3df86911422288c19f80e700da117c2a4405386a21d2a00dc0ff1c29005e00d801700a6) (ReplayFast.packedGroup 6 0x23c022806110de3e5a026c075022617ac32f8381017e0df400586dd0db6185462a8121106e0fa417382850ef23d2415d400780260e0414e825d017e001c16e80d1003601cc1c080bf05ba089436883c306fa2a5c3558c550fa21f3c61f808f01d20d1c2b18823009a0b9c142805d90be01743a3824704d1017638d80a9037a0ea4167404d899a1f1c30183ab053e38e4310833d02060174082820b17f6151c00a80cb192d001e00980210542118c1c0825d000e008c089825d053a02fc150803700160bd45c8845706fa03843558c55011e02840cb804c806f02fc36081a900ca180c39487c70ace139c04d402380ea0a72003c29d017e0df4131801b063e001c00582f5001a00da005c7cf187e158c0054007817e1b6c36e86c703520c7c2f5837d18aa023c413802305ce0a1401e81fb0ef2001c233402398aa1b6c36e831f0112159c0114089899a0222010c013004200c406840a384160ffc2388d7480e70bd422b8b910da218641a08c8680cf071c39a83ad0416375a010c013004201cc131865f04fe028c03340ef853a034e49480be80e7197c31b807280c7018c3bc4069853e1e6c55182a501a50086009825d0042098c07782f50026097405f8069147503be009825d004204c41314011802209f2023c011008d013e008804e81db00447d640e780220752071c01102c10386008811881bf004470140dd80220e3206dc0111e95035e0088faa81ab00446a240d180221022065c01111e9032600888d28187004416a40c1802225b205fc011058502e60088992816700444ab409f8022276204ec011139d01ee00889a280b3004438440398022271a010c01107020a74161837d0c6e00840d482f5001a000c01bcb910bd61aac62a810f10b22cbc6ca869c804300441c0829d0586006c0108c3f00220b0c36d86dd0702159c18f837d18aa008e3e981211086042c43685eb004633943bc84131bfe0c2a011c14105620abc5b78e0a804313c423d8037005a0ebc26f807a8037004414e81d10585004e0098005137e006c4fd89c28037004c4a680390036004400980230072262401089c7000a25340018b25141625dc2b186c10f8e1e9432f84e1003e08fc0f9842d096e02cc35a80ad16f9008e0098039129a006c008869109e2004c01c898900421d044a689c7117e000c5928a0b12ee123401189630aba29dc08d8227091100e602d8020801712d4266802d006e04cc00540218022004c4e3894d136601644c48f910022004c4e380591dae262400289bf129a00e40108244807326244d9801b002211ec4e38003164a25dc2b1840b0072258a02cc09d095900de3e38037005a393c5cb833f040a0a9c02c84710a5a002a04ec0050f4a197c039c27f062e1b3c1f486b300e5022625a8037005a39e2031c2850bd6042c087830b10b2065c04e4013800a277c0318005002630044da894f131612b400889cf06b6000c5928a0b12f2158c2b3840b022a12d401c8964806f12d429786e5006d004e600801280f711bc0a64039819e00b454140138072004c0028063129e12b446189b50d56315454b810b106a1e9432f827f0c823df47a480db12c9004e0028063129e12b400989b480e727740df80e080271e9428988c300061aac62a8a9712f2042c00987790c1e18443e782bb0ac602945e4401391860a14009896507ea0bfc1d5873880c700144ef8c0100c501ae2ed81ac80c7016c01c8005129e262c1ad88c30b82000c5a08a9714162c944bc89c90d821b6c2b187c700c61334180807f005a00dc086811b0bb614ec06180590f6613fc3c58d9917b62592031c005129e262c1ad8b411392000c4bc8a0b1186018c4cd82290f4a18540118a7712c9018e54b8a0b0db6088c090883706b6363c273877905161e9430a80a7057d00e600880051802273a017c801007227d43ad402380221f1c14f879b10fa22d42ed801515060ed4105833d024a304c63c8123005e11cc7db401790021334275807f1b72187c27f85d50029001600b8023000a01ac4fb89b3138231dc4cc867b14be0bdc5d989ed00c501ae06584ac800b005c01189f700d6262400b8741000a18dc03d80b912c501ae33d80888047004400b89f7138d005e01180d10022005c275809f131e2764266800500d602fc03f807312d23ecc28540bf80222764001897c80d700444ec8005013e263c1ad8d5a8047005c011806a815f01043948603096a133425480c3035e02cc296853b015e1d5a03fc4b500fd02e61cc817c80d712b4033c675063a2f4c21b8a5f027e04ec07540658d82019c08a40638ac62df2030c1970c22013615784670ef1005e0028061009a03444e180650022271c76b89891332139c3d280111386271c31b86691116005c42489631f7e2de43e881791b790136030804d138501863d380b90022027c3d28063000a02fc4c780c900d6030473880610cd625f2064c98f06b6267c273807b12d21f443078b78817f019404f87a70f4a197c031800501aa282c03180050f4a197c04f87a701aa0d6c36e86db0c2a088c53f82b7057e042c1458d34813f1e9c04f80b980620082051c01109e204c417b8bd314be04fc4f68b7d0a1a1cc42ab849d09ae15646d2876a813f1e94045c65f01130c5c1408af7026a211c06481710029007603c87cf0ac6007203cc6750d8204543948dfa80c7)))) (q (q (ReplayFast.packedGroup 6 0x4c01e807b005a00e404e8665019217ac3bc82ad0c321b4c004842717b900b601c809d169614545ee4019804a27ea00bc021005e00940978045004200bc012894f05d600b40068257137e1b440208017075605bc4a788c30b820f14140826d08ba1f444e483470f8e188471c80190159005e0b784cd09d6011c01b801717b22a0c137877d04120402023c8c30b8211744e44041808a01044a740458042011400680d5008e00ba022c02f004a0084097802d0cca00bc0248045009608943898025075600842e0800d01b622fc2d184e715ee355411180bb0a4210942148a5300a6393c1328b00809700bc01283ab05d600843cd8069174a0b4c2d7843909fa1492024c02f004a011401682eb001a047411280f7004212d44e084cd09d605bc01b826f17b202540074045805e00840068045008f04bc012404580063b8a020c00312f100de03f8017002900b60108037004a04bc006802d017900de01687a6806704bc010402d801a0084017802512a604bc01e899f050209b457b89cb138617ac3d088cb005a139c77e8ee307561de415682ab001a37846ad800907ea01f4062402d804200bc012812f005a00bc01283ab001a254c010812f007a13ac1a784cd04da272c4e185eb0f4200cc006899f0bd6232c4a985c108ba1de44e88515002e2b1c00a870d15a60d4a019c021055a13ac2668d7d0c3500b60068953000603b2010c021005900be009800d01ed00b6006802501ee004a010c0210c8202c2010c00d04ae0392007c05f1cf10036006802501260034007802d004a008434681710b1600da016c02d001e02c2016c00f005e09741c0829d017e0034012802d0696069420381e50006044c0198b4105e900ce3e38b250ac6159c2668084805b00b4006402f801a0144016c0250d1a0fa2007c00d004a00b4019829d005e0d2c08f800e805f00340178024806700b40068025008200be022800d004a1384017875b0c5e00cc13b849f04760162022c4e10eb618bc019862b04ed0106012811f006a013a01ec0251ad200d2016c02d053a0034012803d05b60e0405f8707027a044a01ecbab019a0bac28180eb1a8203345ba402d801a00941d2805080571a4424440278bf62b0c3128305181631ea007c00f017d0086270823e801b122c006401d8052031c17180b502260a842f48ccf09d50036006800b0cbe004c003829d017e00741a580030226008400787990c061ca457a83cb039a0262010c0bf0696000c08982e7007a003a00ec0070026007405f400d8026002c14e825d017e003417382850042012c1a5402180b6001a006c0070026002c32f829d017e01d4089800d034a039c05f81a5053a01d4089802d008200da006c29f10021d6c13f82ff0756015404a80dc8017004c14e825d017e002c1a5800d0016004c05f834b000e170414e825d06fa000c089802b004e0b9c33a8021007b02fc3d980a5124206d4301872915ea0f2c3bf8e54804f004c00580bf053a0d2c013802b8026002c1a5829d04ba02fc1be82630bd600ac150803d05ce103c142837909d21c94235403d8026002c05f81a5005600f4020cf27017d00f6003803789c21a3411f817119623b32015c01304c6097414e800b0e82001c015837d017e097400181130b820084016c4f110fa1e6c2ed806b1fbe197400a8bbf096e28fa015c34b017e0df4173840f050a00f449083791b7a06dc0cc802b061621841358dea805713ac1c1400b8026001c2e0829d04ba02fc1be800b0041006e1d58b928017004c003829d0016034400d802b017e097416e86d1009208941e1837d00520b9c14280470ad615b4074885100b900ae3e38603099a13ac03f801717f600541d78ad30145006e00980bf04ba0a74005801b05b9005e23d80f48017004c003800b002e03bc0898729100209fc33a8e7f0ede00ac623401780f202fa005c00700260a7405f803700ea044c00b800b0ad61f3a005c013000e097414e86911002098c01b80750226005c05f804906fa09fc0168c47021a05b41b4800b07e60bfc17340378d8200b63ad80068043117417a401b90e6044a005c03d050a17ac031400780260974003834b053a02fc005800d941a0b72005c00b000e004c12e80bf034a0e0414e837d152e1aac62a87d10242185441b82b7057e0a2c053400b800e030c00980bf034a0d2c1c0829d04ba0df400582a1001a098c00180e10fa22c9408982f50d82159c3018729012e02ba006c5eb0e4a003408b81bb0e4e0934488400b800e004c1c08013017e0d2c14e825d0036002c007c1a91415002e05f81a506960a741be87c7152e1aac62a8b250242158c2b38837019e00b454182e7081e0234007400780260e0414e825d017e0df401082a1000e002c16e80d103021b440698113006e0bd422b801101e615bc2b884e901c22a5c022808f10de018410f403781a202fc12e82dd0da20e040338037099a010415387d10f9e0d1c2b1808518ba16f45fd846f147e056a01bc0bf04ba0b743688567008d003654b86ab18aa03a2005c00700260084150846307020a7412e80bf06fa00340118113006e002c17a8457187e038454b86ab18aa12d41a38045011e21bc030861d009a0b9c14285f9082501361d5829f067a07b4040400d85420e0412e80bf06fa098c2f5804d03520bd40068a3b0ade15c40708a971472) (ReplayFast.packedGroup 4 0x206c00040078d8204542ed876c800b0014000800b09e2000c12a800918e21e9432f82570122138410a8057121a01c46468043000e003445f8a990cd615b42b5802b022900363318965051a0d3454c866b064a183c6a5400b800213c40018c710f3621f417c87a50cbe095c04884e1116a06ac4868015066a09c405540098002000c27884eb1c1d001e53e898a800b02746008038800704ac000c00d0002000c002829d00da002400380090c1a0014000834b053a02fc001863705ce103c0be4007800600143378007004e044a004c005001a0b74000834b053a02fc506825c800f008c002c003001a0004037802e80070024006800301ee0352001c001006a00ba000c0050026000c0008025003a0a72001c001004a000c00280070539000e002800d01a200340028381017e10840018567187e004436081448007001405f829d0006044c0008025001a0a4c2fe800f0dd62292000c001002601dc00580010116004a007ce4f096a003c102801a80270014004c00d01ee0342003c0bf00520742000c005001a001c1c0829d017e00040018113052637342fe87c7114a1b046818c3f06d203fc29682a90a7611bc3568dc90b7900060028001000d0016002803b001100160048597000900260068017013e027400c8033002e003404f80210166)) (q (ReplayFast.packedGroup 3 0x4c000808703a6069c05b8a251d2e1e040d882cb0802149413d82670b6217442e780071871004e05c82f10181004600081ff0005003e0a38000801b06740004005800a165c007800d0105003e00081a7000205d400881150012003c006800514be02ec3e880df169e1e944be866712ed00460008175000a180c21b84f1176200fa007c009000a000414b82f9182e39a40e481510461003600680050ce6003c008800109c2069c1888ff908a6127c02c40118002003c0068b9f188d003e0068005000213843398311003e3a9c1eb8431001e02ac1b3400f8e62063c00a400d895a00c4002c0d9000a002e0ba80008013) (q (ReplayFast.packedGroup 2 0x3c2868403000100560028015035219aa00ac005017d000613380008027021c000401183a60002007c1b1000100367078000801702dc000400785320002002c001000a0a640438002800b00040ba803100020014004800b000e038c17881a701ad002e0008297001200340ba4007801200440058005001e) (ReplayFast.packedGroup 1 0x2001c009800280030014004834b02260054001800b0022004c0068e550f0e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2443927 : (runProg 6 (evenMask 217) (s2443927,get4 s2443927 0) p2443927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  intro h58 h59 h61 h63 h64 h76 h84 h100 h106 h122 h127 h191
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u20 := (R u84 Z951 84)
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u106 (R u100 (R u76 Z2264 76) 100) 106)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3403 u207 207)
  have u145 := (R Z3479 u207 207)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2443927 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3310,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1035,(R u65 Z1670 65),(R u121 Z2523 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3696,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1213,(R u6 Z1914 6),(R u84 Z2686 84)⟩,⟨⟨Z618,Z3970,Z618,Z618⟩,(R u76 Z1407 76),(R u121 Z2109 121),Z2800⟩,⟨⟨(R u1 Z809 1),Z4088,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1525,(R u106 Z2362 106),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3375,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1071 6),(R u106 (R u100 Z1733 100) 106),Z2570⟩,⟨⟨(R u65 Z411 65),Z3902,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1257 121),(R u70 Z1951 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u70 Z664 70),Z3996,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1436,(R (R Z2196 u59 59) u171 171),(R u63 Z2820 63)⟩,⟨⟨(R u84 Z873 84),Z4129,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1546,(R u63 Z2388 63),Z3072⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3445,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1110,(R u100 Z1826 100),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z496 u12 12),Z3926,(R Z496 u12 12),(R Z496 u12 12)⟩,Z1312,(R u71 Z2004 71),Z2753⟩,⟨⟨(R u7 Z701 7),Z4048,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1478,(R (R Z2297 u61 61) u173 173),Z2859⟩,⟨⟨(R u84 Z926 84),Z4148,(R u84 Z926 84),(R u84 Z926 84)⟩,(R Z1586 u127 127),Z2435,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3547,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1156 71),Z1880,Z2648⟩,⟨⟨(R (R u76 (R Z577 u68 68) 76) u108 108),Z3949,(R (R u76 (R Z577 u68 68) 76) u108 108),(R (R u76 (R Z577 u68 68) 76) u108 108)⟩,Z1370,(R u100 Z2054 100),Z2780⟩,⟨⟨(R u76 Z766 76),Z4069,(R u76 Z766 76),(R u76 Z766 76)⟩,Z1499,Z2328,Z2901⟩,⟨(R u84 (R Z998 u68 68) 84),Z1626,(R Z2484 u108 108),Z3199⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3315 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1043,(R u65 Z1681 65),(R u121 Z2531 121)⟩,⟨⟨(R u1 Z370 1),Z3756,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1225 57),(R u6 Z1923 6),(R u100 Z2690 100)⟩,⟨⟨(R Z628 u69 69),Z3974,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u76 Z1411 76),(R (R (R u106 Z2164 106) u108 108) u122 122),Z2804⟩,⟨⟨(R u65 Z826 65),Z4095,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1530,(R u106 Z2367 106),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3382,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1077 6),Z1763,Z2583⟩,⟨⟨(R u76 Z448 76),Z3910,(R u76 Z448 76),(R u76 Z448 76)⟩,Z1269,(R u7 Z1965 7),Z2730⟩,⟨⟨(R u70 Z673 70),Z4000,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1453 u61 61) u157 157),(R Z2219 u108 108),Z2833⟩,⟨⟨Z880,Z4134,Z880,Z880⟩,(R u63 Z1553 63),Z2409,(R (R (R Z3076 u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3489,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1122 7),(R (R u100 Z1846 100) u108 108),Z2636⟩,⟨⟨(R u76 Z506 76),Z3930,(R u76 Z506 76),(R u76 Z506 76)⟩,(R Z1320 u122 122),Z2019,Z2759⟩,⟨⟨(R u71 Z721 71),Z4054,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1482,(R (R Z2302 u61 61) u173 173),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u84 Z933 84),Z4153,(R u84 Z933 84),(R u84 Z933 84)⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2458 u64 64) u176 176),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3613,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1184 u20 20),Z1886,(R (R Z2670 u20 20) u36 36)⟩,⟨⟨Z583,Z3954,Z583,Z583⟩,Z1374,(R u57 Z2078 57),Z2784⟩,⟨⟨(R u76 Z777 76),Z4073,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1510,Z2333,Z2907⟩,⟨(R u84 (R Z1002 u68 68) 84),Z1634,Z2488,(R Z3207 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1053 u69 69),Z1693,Z2545⟩,⟨⟨(R u1 Z379 1),Z3823,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1232 57),(R u70 Z1938 70),Z2700⟩,⟨⟨(R u6 Z642 6),Z3984,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u84 (R u76 Z1415 76) 84),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u63 Z2808 63)⟩,⟨⟨(R u65 Z834 65),Z4099,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1534,(R u106 Z2372 106),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3412,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1093 70),(R u100 Z1775 100),(R Z2591 u122 122)⟩,⟨⟨(R u106 Z457 106),Z3914,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1275,(R u71 Z1991 71),Z2742⟩,⟨⟨(R u70 Z679 70),Z4004,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1460,Z2229,Z2839⟩,⟨⟨Z889,Z4138,Z889,Z889⟩,Z1565,Z2415,Z3087⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3500,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1142 71),(R (R u100 (R Z1850 u68 68) 100) u108 108),Z2640⟩,⟨⟨Z516,Z3934,Z516,Z516⟩,(R (R Z1345 u59 59) u155 155),(R u100 Z2038 100),Z2764⟩,⟨⟨(R u71 Z729 71),Z4058,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1488,Z2306,Z2888⟩,⟨⟨Z950,Z4158,Z950,Z950⟩,Z1614,Z2464,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3644,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1193,Z1895,Z2678⟩,⟨⟨Z599,Z3962,Z599,Z599⟩,Z1382,(R u121 (R u106 Z2093 106) 121),Z2788⟩,⟨⟨Z789,Z4080,Z789,Z789⟩,Z1514,Z2345,Z2911⟩,⟨Z1017,Z1638,(R u57 Z2497 57),Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3327,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1063 6),(R u106 Z1724 106),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u65 Z396 65),Z3896,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1249 121),(R u70 Z1946 70),Z2710⟩,⟨⟨(R u6 Z650 6),Z3988,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u84 Z1419 84),Z2185,(R u63 Z2814 63)⟩,⟨⟨Z863,Z4125,Z863,Z863⟩,(R u63 Z1541 63),Z2383,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3424,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1100 70),Z1783,Z2610⟩,⟨⟨(R u106 Z466 106),Z3922,(R u106 Z466 106),(R u106 Z466 106)⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1999 71),Z2749⟩,⟨⟨(R u7 Z691 7),Z4009,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1471,Z2281,(R Z2854 u127 127)⟩,⟨⟨Z916,Z4143,Z916,Z916⟩,(R Z1582 u127 127),(R Z2431 u127 127),(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3524,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1150 71),Z1866,Z2644⟩,⟨⟨(R u76 Z556 76),Z3941,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1354,Z2045,Z2768⟩,⟨⟨Z739,Z4063,Z739,Z739⟩,Z1493,Z2324,Z2893⟩,⟨⟨(R u84 Z986 84),Z4163,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1620,Z2476,Z3187⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3670,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u84 Z1200 84),(R Z1904 u69 69),(R u84 Z2682 84)⟩,⟨⟨Z610,Z3966,Z610,Z610⟩,(R u84 Z1403 84),(R u121 Z2102 121),Z2793⟩,⟨⟨(R u1 Z802 1),Z4084,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1519,Z2358,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R Z1027 u5 5),(R u1 Z1649 1),(R u57 Z2505 57),Z3306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3312 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1037,(R u65 Z1673 65),(R u121 Z2525 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3726,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1216,(R u6 Z1915 6),(R u100 Z2687 100)⟩,⟨⟨Z622,Z3971,Z622,Z622⟩,Z1408,(R u106 Z2148 106),Z2801⟩,⟨⟨(R Z814 u145 145),Z4092,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1526,Z2363,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3376,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1073 6),(R u106 Z1736 106),Z2571⟩,⟨⟨Z417,Z3907,Z417,Z417⟩,(R u121 Z1258 121),Z1952,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u70 Z667 70),Z3997,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1450 u61 61) u157 157),Z2214,(R u63 Z2821 63)⟩,⟨⟨(R u84 Z875 84),Z4130,(R u84 Z875 84),(R u84 Z875 84)⟩,(R u63 Z1547 63),(R u63 Z2394 63),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3446,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1113 7),(R u100 Z1828 100),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u76 Z501 76),Z3927,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1317 u122 122),Z2005,Z2754⟩,⟨⟨(R u71 Z714 71),Z4049,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1479,(R (R Z2299 u61 61) u173 173),Z2872⟩,⟨⟨(R u84 Z928 84),Z4149,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1587,Z2446,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3550,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1158,Z1881,Z2649⟩,⟨⟨(R (R u76 (R Z578 u68 68) 76) u108 108),Z3950,(R (R u76 (R Z578 u68 68) 76) u108 108),(R (R u76 (R Z578 u68 68) 76) u108 108)⟩,Z1371,Z2061,Z2781⟩,⟨⟨(R u76 Z771 76),Z4070,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1500,Z2329,Z2903⟩,⟨(R u84 Z999 84),Z1628,Z2485,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1045,(R u65 Z1682 65),(R u121 Z2532 121)⟩,⟨⟨(R u1 Z373 1),Z3794,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1226 57),(R u6 Z1924 6),(R u84 Z2691 84)⟩,⟨⟨(R Z631 u69 69),Z3975,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u84 Z1412 84),(R (R (R u106 Z2166 106) u108 108) u122 122),Z2805⟩,⟨⟨(R u65 Z828 65),Z4096,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1531,(R u106 Z2368 106),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3384,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1086 70),(R Z1768 u36 36),Z2586⟩,⟨⟨(R u76 Z450 76),Z3911,(R u76 Z450 76),(R u76 Z450 76)⟩,Z1270,(R u7 Z1971 7),Z2732⟩,⟨⟨(R u70 Z674 70),Z4001,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1454 u61 61) u157 157),(R Z2220 u108 108),Z2835⟩,⟨⟨(R u84 Z882 84),Z4135,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1561,Z2410,(R (R (R Z3078 u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3491,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1124 7),(R (R u100 (R Z1847 u68 68) 100) u108 108),Z2637⟩,⟨⟨(R u76 Z507 76),Z3931,(R u76 Z507 76),(R u76 Z507 76)⟩,(R Z1321 u122 122),Z2025,Z2760⟩,⟨⟨(R u71 Z723 71),Z4055,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1484,Z2303,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z937,Z4154,Z937,Z937⟩,(R (R Z1611 u64 64) u160 160),(R (R Z2459 u64 64) u176 176),Z3158⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3632,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1186 u20 20),Z1889,Z2675⟩,⟨⟨Z584,Z3959,Z584,Z584⟩,Z1375,(R u57 Z2080 57),Z2785⟩,⟨⟨(R u76 Z778 76),Z4074,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1511,Z2337,Z2908⟩,⟨(R u84 (R Z1003 u68 68) 84),Z1635,(R u57 Z2490 57),(R Z3209 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1054 u69 69),(R (R Z1715 u36 36) u42 42),Z2548⟩,⟨⟨(R u1 Z385 1),Z3854,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1234 57),(R u70 Z1940 70),Z2703⟩,⟨⟨(R u6 Z644 6),Z3985,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u84 Z1416 84),Z2170,(R u63 Z2811 63)⟩,⟨⟨Z840,Z4100,Z840,Z840⟩,Z1535,(R u106 Z2374 106),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3413,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1095 70),(R u100 Z1777 100),(R Z2592 u122 122)⟩,⟨⟨(R u76 Z459 76),Z3919,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1280,(R u71 Z1993 71),Z2745⟩,⟨⟨Z682,Z4006,Z682,Z682⟩,Z1462,(R (R (R Z2247 u12 12) u36 36) u42 42),Z2844⟩,⟨⟨Z896,Z4140,Z896,Z896⟩,Z1566,Z2419,Z3096⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3505,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1144 71),(R (R u100 (R Z1851 u68 68) 100) u108 108),Z2641⟩,⟨⟨Z519,Z3935,Z519,Z519⟩,(R (R Z1346 u59 59) u155 155),Z2040,Z2765⟩,⟨⟨(R u71 Z730 71),Z4059,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1490,Z2311,Z2889⟩,⟨⟨(R u84 Z978 84),Z4159,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1616,Z2469,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3661,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u84 Z1194 84),(R Z1900 u69 69),(R u100 Z2679 100)⟩,⟨⟨(R Z601 u5 5),Z3963,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1388,(R u121 (R u106 Z2096 106) 121),Z2790⟩,⟨⟨Z792,Z4081,Z792,Z792⟩,Z1516,(R Z2351 u42 42),(R u57 Z2926 57)⟩,⟨Z1019,Z1639,(R u57 Z2499 57),Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3328,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1065 6),(R u106 Z1727 106),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u65 Z399 65),Z3899,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1251 121),(R u70 Z1947 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u6 Z651 6),Z3989,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u76 Z1420 76),(R (R Z2191 u59 59) u171 171),(R u63 Z2815 63)⟩,⟨⟨(R Z866 u20 20),Z4126,(R Z866 u20 20),(R Z866 u20 20)⟩,(R u63 Z1543 63),Z2384,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3427,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1102 70),Z1786,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z474,Z3923,Z474,Z474⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z2000 71),Z2750⟩,⟨⟨(R u7 Z694 7),Z4010,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1475,Z2283,(R Z2856 u127 127)⟩,⟨⟨(R Z919 u20 20),Z4144,(R Z919 u20 20),(R Z919 u20 20)⟩,(R Z1583 u127 127),(R Z2432 u127 127),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3525,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1152 71),Z1869,Z2645⟩,⟨⟨(R u76 Z565 76),Z3942,(R u76 Z565 76),(R u76 Z565 76)⟩,Z1360,(R u100 Z2048 100),Z2770⟩,⟨⟨Z749,Z4064,Z749,Z749⟩,Z1494,Z2325,Z2895⟩,⟨⟨(R u84 Z990 84),Z4165,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1621,Z2477,Z3188⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3689,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u84 Z1202 84),Z1905,(R u100 (R u84 Z2683 84) 100)⟩,⟨⟨Z612,Z3967,Z612,Z612⟩,(R u76 Z1404 76),(R u121 Z2104 121),Z2794⟩,⟨⟨(R u1 Z804 1),Z4085,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1520,Z2359,(R u121 Z2935 121)⟩,⟨(R Z1028 u5 5),(R u1 Z1653 1),(R u121 Z2516 121),Z3307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3313 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1039,(R u65 Z1676 65),(R u121 Z2528 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3727,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1220 57),(R u6 Z1920 6),(R u84 Z2688 84)⟩,⟨⟨Z625,Z3972,Z625,Z625⟩,(R u84 (R u76 Z1409 76) 84),(R u106 Z2150 106),Z2802⟩,⟨⟨(R u65 Z821 65),Z4093,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1528,Z2365,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3378,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1074 6),Z1746,Z2573⟩,⟨⟨Z421,Z3908,Z421,Z421⟩,(R u121 Z1260 121),Z1958,Z2728⟩,⟨⟨(R u70 Z668 70),Z3998,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1451 u61 61) u157 157),(R Z2217 u108 108),(R u63 Z2823 63)⟩,⟨⟨Z876,Z4132,Z876,Z876⟩,(R u63 Z1549 63),(R u63 Z2398 63),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3470,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1116 7),(R u100 Z1831 100),Z2625⟩,⟨⟨(R u76 Z503 76),Z3928,(R u76 Z503 76),(R u76 Z503 76)⟩,(R Z1318 u122 122),Z2011,Z2755⟩,⟨⟨(R u71 Z717 71),Z4050,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1480,(R (R Z2300 u61 61) u173 173),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u84 Z929 84),Z4150,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1598,Z2448,(R u121 Z3148 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3551,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1163,Z1883,Z2652⟩,⟨⟨(R (R u76 (R Z579 u68 68) 76) u108 108),Z3952,(R (R u76 (R Z579 u68 68) 76) u108 108),(R (R u76 (R Z579 u68 68) 76) u108 108)⟩,Z1372,Z2064,Z2782⟩,⟨⟨(R u76 Z772 76),Z4071,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1508,Z2331,Z2905⟩,⟨(R u84 (R Z1000 u68 68) 84),Z1629,(R Z2486 u108 108),(R Z3205 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1048,(R u65 Z1685 65),Z2541⟩,⟨⟨(R u1 Z376 1),Z3816,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1229 57),(R u6 Z1925 6),(R u100 (R u84 Z2692 84) 100)⟩,⟨⟨Z633,Z3976,Z633,Z633⟩,(R u76 Z1413 76),(R (R (R u106 Z2167 106) u108 108) u122 122),Z2806⟩,⟨⟨(R u65 Z830 65),Z4097,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1532,Z2369,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3385,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1089 70),(R u100 Z1773 100),(R Z2588 u122 122)⟩,⟨⟨(R u106 (R u76 Z451 76) 106),Z3912,(R u106 (R u76 Z451 76) 106),(R u106 (R u76 Z451 76) 106)⟩,Z1271,(R Z1979 u167 167),Z2736⟩,⟨⟨(R u70 Z676 70),Z4002,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1457,(R Z2221 u108 108),Z2836⟩,⟨⟨(R u84 Z884 84),Z4136,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1562,Z2412,Z3083⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3495,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1127 7),(R u100 (R Z1848 u68 68) 100),Z2638⟩,⟨⟨(R u76 Z510 76),Z3932,(R u76 Z510 76),(R u76 Z510 76)⟩,Z1322,(R Z2033 u36 36),Z2761⟩,⟨⟨(R u71 Z726 71),Z4056,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1485,Z2304,Z2886⟩,⟨⟨Z939,Z4155,Z939,Z939⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2460 u64 64) u176 176),Z3178⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3635,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u84 Z1190 84),Z1890,(R u100 Z2676 100)⟩,⟨⟨Z590,Z3960,Z590,Z590⟩,Z1376,(R u57 Z2081 57),Z2786⟩,⟨⟨Z781,Z4075,Z781,Z781⟩,Z1512,Z2339,Z2909⟩,⟨Z1004,Z1636,(R u57 Z2493 57),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3323,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1057,(R u106 (R u100 Z1721 100) 106),Z2554⟩,⟨⟨(R u1 Z386 1),Z3866,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1235 57),(R u70 Z1941 70),Z2704⟩,⟨⟨(R u6 Z647 6),Z3986,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u76 Z1417 76),Z2172,Z2812⟩,⟨⟨Z845,Z4123,Z845,Z845⟩,Z1537,Z2379,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3415,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1097 70),(R u100 Z1778 100),(R Z2593 u122 122)⟩,⟨⟨(R u106 (R u76 Z460 76) 106),Z3920,(R u106 (R u76 Z460 76) 106),(R u106 (R u76 Z460 76) 106)⟩,Z1281,(R u71 Z1994 71),Z2747⟩,⟨⟨Z686,Z4007,Z686,Z686⟩,Z1466,(R (R (R Z2249 u12 12) u36 36) u42 42),Z2845⟩,⟨⟨Z898,Z4141,Z898,Z898⟩,Z1571,Z2421,(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3517,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),Z1852,Z2642⟩,⟨⟨Z526,Z3936,Z526,Z526⟩,(R (R Z1347 u59 59) u155 155),(R u100 Z2042 100),Z2766⟩,⟨⟨(R u71 Z732 71),Z4060,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1491,Z2317,Z2890⟩,⟨⟨(R u84 Z979 84),Z4160,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1617,Z2470,(R (R (R Z3182 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3665,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u84 Z1196 84),(R Z1901 u69 69),(R u84 Z2680 84)⟩,⟨⟨(R Z602 u5 5),Z3964,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1400 u12 12) u20 20),(R u121 (R u106 Z2098 106) 121),Z2791⟩,⟨⟨(R u1 Z795 1),Z4082,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1517,(R u106 Z2356 106),(R u57 Z2927 57)⟩,⟨Z1022,Z1640,(R u57 Z2502 57),Z3304⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3372,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1067 6),(R u106 (R u100 Z1730 100) 106),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u65 Z402 65),Z3900,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1252 121),(R u70 Z1949 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u6 Z653 6),Z3990,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u84 (R u76 Z1421 76) 84),(R (R Z2193 u59 59) u171 171),(R u63 Z2817 63)⟩,⟨⟨(R Z868 u20 20),Z4127,(R Z868 u20 20),(R Z868 u20 20)⟩,(R u63 Z1544 63),(R u63 Z2385 63),(R Z3050 u127 127)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3441,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1103 70),Z1789,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z490,Z3924,Z490,Z490⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z2002 71),Z2751⟩,⟨⟨(R u7 Z697 7),Z4011,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1476,Z2285,(R Z2857 u127 127)⟩,⟨⟨(R Z921 u20 20),Z4145,(R Z921 u20 20),(R Z921 u20 20)⟩,(R Z1584 u127 127),(R Z2433 u127 127),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3545,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1153 71),(R Z1874 u5 5),Z2646⟩,⟨⟨(R u76 (R Z574 u68 68) 76),Z3947,(R u76 (R Z574 u68 68) 76),(R u76 (R Z574 u68 68) 76)⟩,Z1365,(R u100 Z2049 100),Z2771⟩,⟨⟨Z755,Z4067,Z755,Z755⟩,Z1496,Z2326,Z2896⟩,⟨(R u84 Z992 84),Z1622,(R Z2482 u108 108),Z3194⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3690,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1204,(R u6 Z1909 6),Z2684⟩,⟨⟨Z613,Z3968,Z613,Z613⟩,Z1405,(R u121 Z2106 121),Z2796⟩,⟨⟨(R u1 Z806 1),Z4086,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1522,(R u106 Z2360 106),(R u121 Z2936 121)⟩,⟨Z1031,(R u1 Z1658 1),(R u121 Z2519 121),Z3308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3314 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1041,(R u65 Z1679 65),(R u121 Z2529 121)⟩,⟨⟨Z368,Z3746,Z368,Z368⟩,(R u57 Z1223 57),(R u6 Z1921 6),(R u100 (R u84 Z2689 84) 100)⟩,⟨⟨(R Z627 u69 69),Z3973,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u84 Z1410 84),(R u106 Z2161 106),Z2803⟩,⟨⟨(R u65 Z824 65),Z4094,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1529,(R u106 Z2366 106),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3380,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1076 6),Z1760,Z2579⟩,⟨⟨(R (R Z443 u12 12) u42 42),Z3909,(R (R Z443 u12 12) u42 42),(R (R Z443 u12 12) u42 42)⟩,(R u121 Z1261 121),(R u7 Z1962 7),Z2729⟩,⟨⟨(R u70 Z670 70),Z3999,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1452 u61 61) u157 157),(R Z2218 u108 108),(R u63 Z2824 63)⟩,⟨⟨Z878,Z4133,Z878,Z878⟩,(R u63 Z1550 63),(R u63 Z2399 63),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3488,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1118 7),(R u100 Z1837 100),Z2632⟩,⟨⟨(R u76 Z504 76),Z3929,(R u76 Z504 76),(R u76 Z504 76)⟩,(R Z1319 u122 122),Z2013,Z2758⟩,⟨⟨(R u71 Z720 71),Z4053,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,(R (R Z2301 u61 61) u173 173),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u84 Z931 84),Z4151,(R u84 Z931 84),(R u84 Z931 84)⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2456 u64 64) u176 176),(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3585,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1178,Z1884,Z2658⟩,⟨⟨Z580,Z3953,Z580,Z580⟩,Z1373,(R u57 Z2076 57),Z2783⟩,⟨⟨Z775,Z4072,Z775,Z775⟩,Z1509,Z2332,Z2906⟩,⟨(R u84 (R Z1001 u68 68) 84),Z1633,(R Z2487 u108 108),(R Z3206 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1051 u69 69),Z1687,Z2542⟩,⟨⟨(R u1 Z377 1),Z3817,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1231 57),(R u70 Z1935 70),(R u100 (R u84 Z2693 84) 100)⟩,⟨⟨(R u6 Z641 6),Z3983,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1414,(R (R u106 Z2168 106) u122 122),Z2807⟩,⟨⟨(R u65 Z832 65),Z4098,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1533,Z2371,(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3390,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1091 70),(R u100 Z1774 100),(R Z2589 u122 122)⟩,⟨⟨(R u106 Z454 106),Z3913,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1274,(R u71 Z1988 71),Z2738⟩,⟨⟨(R u70 Z677 70),Z4003,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1459,Z2222,Z2838⟩,⟨⟨(R u84 Z886 84),Z4137,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1563,Z2413,Z3085⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3498,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1139 71),(R (R u100 (R Z1849 u68 68) 100) u108 108),Z2639⟩,⟨⟨Z513,Z3933,Z513,Z513⟩,(R (R Z1344 u59 59) u155 155),(R Z2034 u36 36),Z2762⟩,⟨⟨(R u71 Z727 71),Z4057,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1487,Z2305,Z2887⟩,⟨⟨Z942,Z4156,Z942,Z942⟩,(R (R Z1613 u64 64) u160 160),Z2463,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3641,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1191,Z1892,(R u84 Z2677 84)⟩,⟨⟨Z596,Z3961,Z596,Z596⟩,Z1379,(R u57 Z2083 57),Z2787⟩,⟨⟨(R u76 Z784 76),Z4077,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1513,Z2343,Z2910⟩,⟨Z1013,Z1637,(R u57 Z2496 57),Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3325,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1060 6),(R u100 Z1722 100),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z391 u137 137),Z3868,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u121 Z1246 121),(R u70 Z1944 70),Z2707⟩,⟨⟨(R u6 Z648 6),Z3987,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u84 (R u76 Z1418 76) 84),Z2174,Z2813⟩,⟨⟨Z854,Z4124,Z854,Z854⟩,(R u63 Z1538 63),Z2382,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3417,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1099 70),(R u100 Z1780 100),Z2594⟩,⟨⟨(R u106 (R u76 Z463 76) 106),Z3921,(R u106 (R u76 Z463 76) 106),(R u106 (R u76 Z463 76) 106)⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1997 71),Z2748⟩,⟨⟨(R u7 Z688 7),Z4008,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1468,Z2276,(R Z2853 u127 127)⟩,⟨⟨Z913,Z4142,Z913,Z913⟩,Z1572,(R Z2429 u127 127),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3521,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),Z1860,Z2643⟩,⟨⟨(R u76 Z554 76),Z3939,(R u76 Z554 76),(R u76 Z554 76)⟩,(R (R Z1348 u59 59) u155 155),(R u100 Z2043 100),Z2767⟩,⟨⟨Z735,Z4061,Z735,Z735⟩,Z1492,Z2323,Z2892⟩,⟨⟨(R u84 Z982 84),Z4162,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1619,Z2471,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3668,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1198,(R Z1902 u69 69),(R u100 Z2681 100)⟩,⟨⟨Z609,Z3965,Z609,Z609⟩,Z1402,(R u121 (R u106 Z2100 106) 121),Z2792⟩,⟨⟨(R u1 Z798 1),Z4083,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1518,Z2357,(R u57 Z2928 57)⟩,⟨(R Z1025 u5 5),(R u1 Z1647 1),(R u57 Z2503 57),Z3305⟩⟩⟩,⟨⟨⟨⟨Z35,Z3373,Z35,Z35⟩,(R u6 Z1069 6),(R u100 Z1731 100),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u65 Z405 65),Z3901,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1255 121),(R u70 Z1950 70),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u70 Z661 70),Z3995,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,(R (R Z2195 u59 59) u171 171),Z2818⟩,⟨⟨(R u84 Z872 84),Z4128,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1545,Z2386,Z3052⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3443,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1105,Z1798,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z493,Z3925,Z493,Z493⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2003 71),Z2752⟩,⟨⟨(R u7 Z700 7),Z4012,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1477,Z2294,(R Z2858 u127 127)⟩,⟨⟨(R u84 Z925 84),Z4147,(R u84 Z925 84),(R u84 Z925 84)⟩,(R Z1585 u127 127),(R Z2434 u127 127),(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3546,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1155 71),(R Z1875 u5 5),Z2647⟩,⟨⟨(R (R u76 (R Z575 u68 68) 76) u108 108),Z3948,(R (R u76 (R Z575 u68 68) 76) u108 108),(R (R u76 (R Z575 u68 68) 76) u108 108)⟩,Z1369,Z2051,Z2776⟩,⟨⟨(R Z761 u12 12),Z4068,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1497,Z2327,Z2899⟩,⟨(R u84 Z995 84),Z1623,(R Z2483 u108 108),Z3198⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3691,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u84 Z1207 84),(R u6 Z1912 6),(R u100 Z2685 100)⟩,⟨⟨Z616,Z3969,Z616,Z616⟩,(R u84 Z1406 84),(R u121 Z2107 121),Z2797⟩,⟨⟨(R u1 Z808 1),Z4087,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1523,(R u106 Z2361 106),(R u121 Z2937 121)⟩,⟨Z1034,(R u1 Z1659 1),(R u121 Z2522 121),Z3309⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2443927 ok2443927)
