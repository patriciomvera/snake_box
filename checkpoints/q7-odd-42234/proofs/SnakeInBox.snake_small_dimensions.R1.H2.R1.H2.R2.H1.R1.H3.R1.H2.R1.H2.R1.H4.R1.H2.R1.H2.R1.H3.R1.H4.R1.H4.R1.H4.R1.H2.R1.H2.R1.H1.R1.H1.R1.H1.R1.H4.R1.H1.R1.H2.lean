import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2312359 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3260675) (lf 286725) (lf 286725)) (node (lf 55528088969251) (lf 128655343566906) (lf 55528088969251) (lf 55528088969251)) (lf 34638576148527) (lf 120960977551514)) (node (node (lf 385041) (lf 3342661) (lf 385041) (lf 385041)) (lf 129204361732267) (lf 6644392003) (lf 141302345490593)) (node (node (lf 12282175639) (lf 15704342533) (lf 12282175639) (lf 12282175639)) (lf 106114751783085) (lf 12175256455500821782594) (lf 7047028777)) (node (node (lf 12684894365) (lf 15704342545) (lf 12684894365) (lf 12684894365)) (lf 35737953443865) (lf 132505178595529) (lf 69826438324271))) (node (node (node (lf 1597603) (lf 3260687) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 126457259802696) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117047) (lf 14832853197)) (node (node (lf 1695903) (lf 3195229) (lf 1695903) (lf 1695903)) (lf 3288703013) (lf 1630279) (lf 6913024067)) (node (node (lf 3246879176145877762056) (lf 425991) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 3557187603) (lf 7315497035) (lf 495455339820105802)) (node (node (lf 10805829787) (lf 10201366552) (lf 10805829787) (lf 10805829787)) (lf 2287666513556575436826) (lf 1777861) (lf 508966138500743216))) (node (node (node (lf 1122439) (lf 3244321) (lf 1122439) (lf 1122439)) (node (lf 100617059360931) (lf 15033401440) (lf 100617059360931) (lf 100617059360931)) (lf 35738356260897) (lf 123710025195727)) (node (node (lf 5570207763) (lf 3342703) (lf 5570207763) (lf 5570207763)) (lf 8707709976289488486564) (lf 1646665) (lf 57731273482279)) (node (node (lf 10404224882845128286226) (lf 15435874311) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 270246767524872212) (lf 15906611405) (lf 59930565189709)) (node (node (lf 53328528777241) (lf 131952670539816) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026805) (lf 53332287234073) (lf 679987))) (node (node (node (lf 368645) (lf 3244337) (lf 368645) (lf 368645)) (node (lf 128104447402149) (lf 17046683772) (lf 128104447402149) (lf 128104447402149)) (lf 141300197695665) (lf 1843297)) (node (node (lf 86321931657363) (lf 12214255621) (lf 86321931657363) (lf 86321931657363)) (lf 12819226795) (lf 128107668906183) (lf 7047274597)) (node (node (lf 1286173) (lf 12214255633) (lf 1286173) (lf 1286173)) (lf 855785096552431766) (lf 14966972615) (lf 131957302050988)) (node (node (lf 8264866511433774596240) (lf 105565330604086) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557187757) (lf 52233044189211) (lf 140754602934462)))) (node (node (node (node (lf 286739) (lf 3178761) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 109964048269376) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 68725987057755)) (node (node (lf 647175) (lf 3162443) (lf 647175) (lf 647175)) (lf 102816082649251) (lf 13624729795) (lf 141302345441441)) (node (node (lf 12282224791) (lf 1015813) (lf 12282224791) (lf 12282224791)) (lf 132504104607919) (lf 129206375243971) (lf 132506789159081)) (node (node (lf 14832607389) (lf 1015825) (lf 14832607389) (lf 14832607389)) (lf 106115288719529) (lf 132506252353741) (lf 110621361578709332567638062))) (node (node (node (lf 172037) (lf 3195157) (lf 172037) (lf 172037)) (node (lf 56628540137507) (lf 139651399532616) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309471) (lf 1008927827197264028)) (node (node (lf 139273) (lf 3162463) (lf 139273) (lf 139273)) (lf 7315234853) (lf 12027628456416746422278) (lf 59930430972003)) (node (node (lf 88520954912905) (lf 12482723847) (lf 88520954912905) (lf 88520954912905)) (lf 3959840787) (lf 6241755205) (lf 495454789460115498)) (node (node (lf 10671579287) (lf 10201563160) (lf 10671579287) (lf 10671579287)) (lf 270248416591036442) (lf 120960776175764) (lf 141303419347121))) (node (node (node (lf 1122313) (lf 3227941) (lf 1122313) (lf 1122313)) (node (lf 6715398561535624495238) (lf 16107044964) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 292766964886405152) (lf 17114603743)) (node (node (lf 5570256915) (lf 1105925) (lf 5570256915) (lf 5570256915)) (lf 4228259887) (lf 44535120437257) (lf 495453140528414758)) (node (node (lf 102815008792731) (lf 16107044871) (lf 102815008792731) (lf 102815008792731)) (lf 34638307581975) (lf 6376005711) (lf 68727060930661)) (node (node (lf 87046200935750735069642768) (lf 12482723892) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860085) (lf 1777865) (lf 8389492796))) (node (node (node (lf 9887797121271134814212) (lf 3195197) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 128105521225897) (lf 9445602264933595545760) (lf 53332555800657)) (node (node (lf 702645114753925252) (lf 12885426181) (lf 702645114753925252) (lf 702645114753925252)) (lf 35737416622121) (lf 128107668971721) (lf 62129454243881)) (node (node (lf 6241361947) (lf 12885426193) (lf 6241361947) (lf 6241361947)) (lf 3825655861) (lf 53331750412361) (lf 69826572574827)) (node (node (lf 2617548835) (lf 12214632502) (lf 2617548835) (lf 2617548835)) (lf 103916332482716) (lf 52232909905947) (lf 141304358904001)))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 126456722931776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 96114251527134608856825886) (lf 68725987057741)) (node (node (lf 9961593105864873607174) (lf 3178833) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 837765199746654370) (lf 55530505150531) (lf 9445746397716005126304)) (node (node (lf 13745439023113) (lf 139271) (lf 13745439023113) (lf 13745439023113)) (lf 132504104607913) (lf 129207314800843) (lf 131957033337000)) (node (node (lf 4228128799) (lf 92369177608216) (lf 4228128799) (lf 4228128799)) (lf 105565532897448) (lf 8855446076609906966672) (lf 62129856946257))) (node (node (node (lf 1220741) (lf 3227927) (lf 1220741) (lf 1220741)) (node (lf 88859811120685952419553286) (lf 128657491050586) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 140200551833775) (lf 53332690034719)) (node (node (lf 1187977) (lf 3195245) (lf 1187977) (lf 1187977)) (lf 12684992683) (lf 13893181639) (lf 59930430971941)) (node (node (lf 7969822190145161576596) (lf 13422362631) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 29140480991253) (lf 13758980293) (lf 129758144315562)) (node (node (lf 14966579351) (lf 102265856147496) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 14966907031) (lf 1153054011597586640))) (node (node (node (lf 79791760605864921497911300) (lf 3227943) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 131956831289446) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744825) (lf 14967070927)) (node (node (lf 10403111059) (lf 1089553) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 3837319124235667931144) (lf 128108608413863)) (node (node (lf 120409073885339) (lf 17046683655) (lf 120409073885339) (lf 120409073885339)) (lf 279253966913847318) (lf 6375989319) (lf 68727060930605)) (node (node (lf 106113677910169) (lf 15033172020) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977629) (lf 14564270233) (lf 69826438225983))) (node (node (node (lf 1286277) (lf 3211583) (lf 1286277) (lf 1286277)) (lf 8560118005452542083208) (lf 1597507) (lf 436900847076114464)) (node (node (lf 30238650327059) (lf 14630469637) (lf 30238650327059) (lf 30238650327059)) (lf 62125695672361) (lf 8560262142083443769480) (lf 7584161893)) (node (node (lf 4093878293) (lf 14630469649) (lf 4093878293) (lf 4093878293)) (lf 3825655849) (lf 62127843418185) (lf 62129856897103)) (node (node (lf 3422871587) (lf 12214829110) (lf 3422871587) (lf 3422871587)) (lf 35738356244527) (lf 414381199000682522) (lf 141304291786944)))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 1335431) (lf 1335431)) (node (lf 94569275629700) (lf 139650862661696) (lf 94569275629700) (lf 94569275629700)) (lf 106115691405471) (lf 12839492374438441746460)) (node (node (lf 1302663) (lf 3227987) (lf 1302663) (lf 1302663)) (lf 3288703019) (lf 13490495683) (lf 7181475939)) (node (node (lf 31338296188937) (lf 10200743943) (lf 31338296188937) (lf 31338296188937)) (lf 8855301943827497287824) (lf 1053962173263995074) (lf 59930565173323)) (node (node (lf 6375596059) (lf 105563317338136) (lf 6375596059) (lf 6375596059)) (lf 1531963) (lf 1522266157645053970) (lf 508967238281003088))) (node (node (node (lf 73735) (lf 3244315) (lf 73735) (lf 73735)) (node (lf 127004935774371) (lf 15033204832) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588483047582) (lf 69825364451359)) (node (node (lf 1204243) (lf 3211631) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 127007486173379) (lf 468429893160960036)) (node (node (lf 1269787) (lf 15033171975) (lf 1269787) (lf 1269787)) (lf 270246767524986916) (lf 14832771277) (lf 62129722712165)) (node (node (lf 35736342749209) (lf 123156577386536) (lf 35736342749209) (lf 35736342749209)) (lf 855787295844155546) (lf 122060287819926) (lf 1153054011328954544))) (node (node (node (lf 7379454313395251101828) (lf 3244331) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837174991453258285064) (lf 15704490090) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115557171377) (lf 140202699612319)) (node (node (lf 29139004497941) (lf 11274616837) (lf 29139004497941) (lf 29139004497941)) (lf 11879702699) (lf 128106595147973) (lf 127558852591782)) (node (node (lf 120409073868947) (lf 11274616849) (lf 120409073868947) (lf 120409073868947)) (lf 105015642742935) (lf 14027448519) (lf 110016824881924623630434348)) (node (node (lf 123705863938201) (lf 16107044916) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810925) (lf 123709622395033) (lf 141304358756543))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (lf 10994520702001000833058) (lf 6644342851) (lf 123710025179345)) (node (node (lf 100615582834835) (lf 819205) (lf 100615582834835) (lf 100615582834835)) (lf 91882494582086001678942224) (lf 58829979623499) (lf 7047258153)) (node (node (lf 10537361557) (lf 819217) (lf 10537361557) (lf 10537361557)) (lf 4362543157) (lf 101553901283135817486237712) (lf 69826438324327)) (node (node (lf 11476983971) (lf 119859250413626) (lf 11476983971) (lf 11476983971)) (lf 35738356211743) (lf 121510733373595) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3293443) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 131953878499386) (lf 55528894275619) (lf 55528894275619)) (lf 34638576148511) (lf 122060489179290)) (node (node (lf 647185) (lf 3211591) (lf 647185) (lf 647185)) (lf 102815948431523) (lf 3615931174303144902723) (lf 123709890961617)) (node (node (lf 100615985488019) (lf 15704563818) (lf 100615985488019) (lf 100615985488019)) (lf 132503030849709) (lf 12175328513094859710530) (lf 132506789404873)) (node (node (lf 14832378013) (lf 15704662122) (lf 14832378013) (lf 14832378013)) (lf 4362543145) (lf 132506252353743) (lf 69826438291535))) (node (node (node (lf 873787397950718084) (lf 3293455) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 128656283091016) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117039) (lf 14832853149)) (node (node (lf 1695919) (lf 3244381) (lf 1695919) (lf 1695919)) (lf 4094042157) (lf 56629748359235) (lf 6913024035)) (node (node (lf 88520954929301) (lf 1105972) (lf 88520954929301) (lf 88520954929301)) (lf 3959873587) (lf 5436448837) (lf 495455339820105770)) (node (node (lf 10805829783) (lf 126454038577176) (lf 10805829783) (lf 10805829783)) (lf 279256166205636650) (lf 1810629) (lf 141303419347177))) (node (node (node (lf 1237127) (lf 3277089) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 139653010145376) (lf 127005338427555) (lf 127005338427555)) (lf 292768064666533936) (lf 140202833862875)) (node (node (lf 1812127763) (lf 3252619) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 44535120453701) (lf 56631493189671)) (node (node (lf 10404368998033204142098) (lf 15436144742) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1499191) (lf 8707854109071898132676) (lf 59930565189677)) (node (node (lf 53330676293661) (lf 11275305000) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311931) (lf 6510288921) (lf 6577340466))) (node (node (node (lf 368669) (lf 3309873) (lf 368669) (lf 368669)) (lf 128104984289447) (lf 141300197695649) (lf 53332690051161)) (node (node (lf 10268876947) (lf 12214902838) (lf 10268876947) (lf 10268876947)) (lf 12819226791) (lf 128107132035269) (lf 57731273498665)) (node (node (lf 2214830107) (lf 12215001142) (lf 2214830107) (lf 2214830107)) (lf 104465886920854) (lf 999913480378728646) (lf 130307833036972)) (node (node (lf 8265006124671624773776) (lf 109963377180726) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187741) (lf 51133398278219) (lf 140754602934462)))) (node (node (node (node (lf 548883) (lf 3211529) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 119859653066816) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672815) (lf 53332555816989)) (node (node (lf 385055) (lf 3195211) (lf 385055) (lf 385055)) (lf 129204361715875) (lf 111063963566275) (lf 9445746397716005191888)) (node (node (lf 6715326495144419672198) (lf 1089660) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751766697) (lf 129207314784459) (lf 131957033582792)) (node (node (lf 8117414157133615939732) (lf 1187964) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288719513) (lf 132506252353737) (lf 110621361578709332299202606))) (node (node (node (lf 303109) (lf 3227925) (lf 303109) (lf 303109)) (node (lf 56628540203047) (lf 123159932829786) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866551) (lf 1826911)) (node (node (lf 270353) (lf 3277151) (lf 270353) (lf 270353)) (lf 7315365933) (lf 12027736546106338197510) (lf 59930162520133)) (node (node (lf 119309428007061) (lf 12483354682) (lf 119309428007061) (lf 119309428007061)) (lf 92484965266054652776169490) (lf 7315497029) (lf 130307900137643)) (node (node (lf 12819095707) (lf 139648178307096) (lf 12819095707) (lf 12819095707)) (lf 279255615845777434) (lf 14967054535) (lf 132507057660081))) (node (node (node (lf 40134926082057) (lf 3309861) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 1015908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691421873) (lf 15101321375)) (node (node (lf 3025491222364862709779) (lf 1089543) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7449485359) (lf 48933166948361) (lf 468430992672604198)) (node (node (lf 120407194837147) (lf 16107233392) (lf 120407194837147) (lf 120407194837147)) (lf 279253966913945638) (lf 7449747535) (lf 62129722662989)) (node (node (lf 87046201075363972919820304) (lf 12885426228) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570860077) (lf 1777817) (lf 8389361724))) (node (node (node (lf 1286289) (lf 3277117) (lf 1286289) (lf 1286289)) (lf 6789194545579406164104) (lf 9445602264933595480224) (lf 53332555735073)) (node (node (lf 1237015) (lf 12885991488) (lf 1237015) (lf 1237015)) (lf 62125695688745) (lf 8560262142083443769540) (lf 7047274569)) (node (node (lf 2214830101) (lf 12886089792) (lf 2214830101) (lf 2214830101)) (lf 35737953558569) (lf 62127843434569) (lf 62129856929871)) (node (node (lf 2885984291) (lf 126456051843126) (lf 2885984291) (lf 2885984291)) (lf 105565801250972) (lf 423388948615282762) (lf 141304358772929)))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 128655746220096) (lf 95119098552483) (lf 95119098552483)) (lf 96114251522628260181950494) (lf 68725987057693)) (node (node (lf 1302673) (lf 3211601) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 55530505183301) (lf 9445746397715736690848)) (node (node (lf 18143619768329) (lf 1187847) (lf 18143619768329) (lf 18143619768329)) (lf 7084346957107568115856) (lf 129207314768067) (lf 1925227)) (node (node (lf 6375612447) (lf 10200973336) (lf 6375612447) (lf 6375612447)) (lf 105565532897432) (lf 8855446076609772716176) (lf 62129856946225))) (node (node (node (lf 1351813) (lf 3277079) (lf 1351813) (lf 1351813)) (node (lf 88859811120685952352403462) (lf 131956025983066) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551833759) (lf 69825498701903)) (node (node (lf 1319057) (lf 3309933) (lf 1319057) (lf 1319057)) (lf 15906218155) (lf 127007486189767) (lf 59930162274341)) (node (node (lf 7969822186296669536392) (lf 13422878792) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538930286629) (lf 14832738507) (lf 129758144315562)) (node (node (lf 14966841503) (lf 105564391079976) (lf 14966841503) (lf 14966841503)) (lf 105015911211163) (lf 14899937478) (lf 1153054011597586608))) (node (node (node (lf 110512261243017) (lf 3309863) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663433) (lf 15436054630) (lf 26940786663433) (lf 26940786663433)) (lf 106115691323553) (lf 17114587355)) (node (node (lf 84672462880915) (lf 1187973) (lf 84672462880915) (lf 84672462880915)) (lf 4228243495) (lf 3837319128084159971336) (lf 15571148998)) (node (node (lf 102815008776339) (lf 17046757502) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091751) (lf 7449731143) (lf 68726792429645)) (node (node (lf 123705863954585) (lf 819252) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311925) (lf 15101272265) (lf 8523726942))) (node (node (node (lf 1417349) (lf 3244351) (lf 1417349) (lf 1417349)) (lf 8560118009301034123400) (lf 4765294659) (lf 436900846807679008)) (node (node (lf 10256524826167014998022) (lf 14630821978) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 62126769446957) (lf 8560262142083443753096) (lf 62129454227529)) (node (node (lf 6241361941) (lf 14630920282) (lf 6241361941) (lf 6241361941)) (lf 3825655833) (lf 62128917192781) (lf 62129856897071)) (node (node (lf 3615787041520735256611) (lf 139650191573046) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738356244511) (lf 423388398255423514) (lf 141304291655872)))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 119860189937736) (lf 1368103) (lf 1368103)) (lf 140200686117051) (lf 15101305051)) (node (node (lf 1433735) (lf 3277139) (lf 1433735) (lf 1433735)) (lf 3020251173) (lf 13758931139) (lf 6778806339)) (node (node (lf 3246879176145877778452) (lf 10201653272) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 3691421747) (lf 1679437) (lf 59930565173291)) (node (node (lf 4228112407) (lf 109961363914776) (lf 4228112407) (lf 4228112407)) (lf 34638710399019) (lf 14832836805) (lf 508967238281003056))) (node (node (node (lf 188423) (lf 3277083) (lf 188423) (lf 188423)) (node (lf 100617059377319) (lf 126458870415456) (lf 100617059377319) (lf 100617059377319)) (lf 9371806279240076607646) (lf 12913153249393756454942)) (node (node (lf 1543675923) (lf 3244399) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 15503777987) (lf 486444291670442020)) (node (node (lf 50031738724379) (lf 15033491552) (lf 50031738724379) (lf 50031738724379)) (lf 270246767524986900) (lf 15906513101) (lf 68727060930667)) (node (node (lf 53328528793625) (lf 11275108392) (lf 53328528793625) (lf 53328528793625)) (lf 103366643761306) (lf 14899789974) (lf 9445818463007429755056))) (node (node (node (lf 237585) (lf 3309867) (lf 237585) (lf 237585)) (node (lf 3837174995301750325256) (lf 139653681234026) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197728441) (lf 17114587343)) (node (node (lf 10182728842672787832836) (lf 11275378728) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11879702695) (lf 110514274869385) (lf 15503769766)) (node (node (lf 837756402579759250) (lf 11275477032) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465954168998) (lf 14966989007) (lf 132507057873101)) (node (node (lf 123708011454621) (lf 1015860) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810909) (lf 1794139) (lf 17181958366))) (node (node (node (lf 1679533) (lf 3178821) (lf 1679533) (lf 1679533)) (lf 10994736874783114616866) (lf 5033746499) (lf 141302345490649)) (node (node (lf 10268893331) (lf 1089636) (lf 10268893331) (lf 10268893331)) (lf 91882494649641645491191824) (lf 50033081278531) (lf 7584161865)) (node (node (lf 12684861595) (lf 1187940) (lf 12684861595) (lf 12684861595)) (lf 31339638497305) (lf 101553901350691461298487312) (lf 61030076833871)) (node (node (lf 93469629776035) (lf 123157785346106) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956087) (lf 122610245001371) (lf 3195139))))) (node (node (node (node (node (lf 155655) (lf 3326211) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 12483264570) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705591) (lf 1810525)) (node (node (lf 253959) (lf 3227975) (lf 253959) (lf 253959)) (lf 129204227498147) (lf 13356277955) (lf 141302345474257)) (node (node (lf 10671546515) (lf 16107044869) (lf 10671546515) (lf 10671546515)) (lf 106114751783081) (lf 120410416455883) (lf 132506789404841)) (node (node (lf 12684861589) (lf 16107044881) (lf 12684861589) (lf 12684861589)) (lf 4362543129) (lf 123709085556937) (lf 69826438291503))) (node (node (node (lf 1089541) (lf 3326223) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 131954818023496) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117023) (lf 15101305037)) (node (node (lf 927837191354318982) (lf 3277149) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315267629) (lf 56630151028807) (lf 7181459523)) (node (node (lf 101715094462613) (lf 12214255623) (lf 101715094462613) (lf 101715094462613)) (lf 3691405347) (lf 6241787981) (lf 495455339819909162)) (node (node (lf 12819112095) (lf 128653061865496) (lf 12819112095) (lf 12819112095)) (lf 279256166205636634) (lf 14832672917) (lf 132507057856721))) (node (node (node (lf 1368199) (lf 3178789) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 15435874404) (lf 127005875298467) (lf 127005875298467)) (lf 292768064666533920) (lf 123710025195679)) (node (node (lf 5570224147) (lf 3187075) (lf 5570224147) (lf 5570224147)) (lf 3288719403) (lf 40136939708425) (lf 61029808136231)) (node (node (lf 10404369013426501156891) (lf 15704342535) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34638441930791) (lf 1695823) (lf 68726792478797)) (node (node (lf 53330676293657) (lf 139649252048936) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504365) (lf 5973286937) (lf 68726792364093))) (node (node (node (lf 630813) (lf 3309875) (lf 630813) (lf 630813)) (lf 128105521160359) (lf 7121298999747529801888) (lf 53332690051153)) (node (node (lf 10537312403) (lf 12482723845) (lf 10537312403) (lf 10537312403)) (lf 855780697969082534) (lf 128107668906181) (lf 7584161895)) (node (node (lf 1946378261) (lf 12482723857) (lf 1946378261) (lf 1946378261)) (lf 1515577) (lf 1712209) (lf 131957301805228)) (node (node (lf 8265006124671624741008) (lf 119858981978166) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105565801365676) (lf 51133398278171) (lf 17114579134)))) (node (node (node (node (lf 548899) (lf 3227913) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 123158187999296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216672799) (lf 68725718605901)) (node (node (lf 647199) (lf 3293515) (lf 647199) (lf 647199)) (lf 129205167055019) (lf 1613893) (lf 8302034753247350751392)) (node (node (lf 1253401) (lf 17046683653) (lf 1253401) (lf 1253401)) (lf 132503030833321) (lf 120410416439491) (lf 131957033582760)) (node (node (lf 1302559) (lf 17046683665) (lf 1302559) (lf 1302559)) (lf 101717107875993) (lf 8265082710607389065360) (lf 110621361574202983892762670))) (node (node (node (lf 565253) (lf 3277077) (lf 565253) (lf 565253)) (node (lf 88858040197222780681601030) (lf 14630551642) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866543) (lf 53332690034767)) (node (node (lf 401425) (lf 3318163) (lf 401425) (lf 401425)) (lf 11879686315) (lf 13490512067) (lf 59930162520101)) (node (node (lf 6789122479188201341064) (lf 12885426183) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538930286643) (lf 7315628109) (lf 15839617226)) (node (node (lf 14966579355) (lf 11274715176) (lf 14966579355) (lf 14966579355)) (lf 105016045559979) (lf 14967054487) (lf 141303419314385))) (node (node (node (lf 79790579942186610048679940) (lf 3162407) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 17046683748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744829) (lf 140202833862863)) (node (node (lf 10134659219) (lf 1106053) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 3837319128084159971396) (lf 495453140528185382)) (node (node (lf 102814874558611) (lf 1015815) (lf 102814874558611) (lf 102814874558611)) (lf 279253966913945622) (lf 6375989323) (lf 62129722662957)) (node (node (lf 106113677910173) (lf 13422362676) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860061) (lf 15101272265) (lf 68726725247036))) (node (node (node (lf 1417361) (lf 3309885) (lf 1417361) (lf 1417361)) (lf 8560118009301034123428) (lf 9445602264933327044768) (lf 436900847076180048)) (node (node (lf 30238247673875) (lf 13422362629) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446959) (lf 7969930299079227113608) (lf 7047274537)) (node (node (lf 4093911069) (lf 13422362641) (lf 4093911069) (lf 4093911069)) (lf 35737953558553) (lf 62128917192783) (lf 62129856929839)) (node (node (lf 6644080675) (lf 128655075131446) (lf 6644080675) (lf 6644080675)) (lf 1564735) (lf 423388948615282714) (lf 141303419248833)))) (node (node (node (node (lf 1597573) (lf 3260685) (lf 1597573) (lf 1597573)) (node (lf 92370051022980) (lf 131954281152576) (lf 92370051022980) (lf 92370051022980)) (lf 106115691405495) (lf 12839366271999406604316)) (node (node (lf 1433745) (lf 3342673) (lf 1433745) (lf 1433745)) (lf 1053944579064422562) (lf 11953832472922519257092) (lf 9445746396616225063072)) (node (node (lf 48929945346057) (lf 1105937) (lf 48929945346057) (lf 48929945346057)) (lf 8855234388183685070992) (lf 981897982156300482) (lf 61030211084363)) (node (node (lf 2080595991) (lf 100065759117336) (lf 2080595991) (lf 2080595991)) (lf 101717040758936) (lf 6107586627) (lf 62129856913489))) (node (node (node (lf 1613957) (lf 3162395) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 14630748250) (lf 96218610196643) (lf 96218610196643)) (lf 7084410014100092207262) (lf 69825498701855)) (node (node (lf 1450129) (lf 3342701) (lf 1450129) (lf 1450129)) (lf 11879686309) (lf 15503794375) (lf 486445941139456068)) (node (node (lf 7969822190145161576584) (lf 14630469639) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538930286613) (lf 15906480331) (lf 15772237994)) (node (node (lf 8191210140627843104918) (lf 109962437656616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466222637226) (lf 14899937430) (lf 1085497268139327664))) (node (node (node (lf 6198790635083801870468) (lf 3162411) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 139653412798566) (lf 26940786647049) (lf 26940786647049)) (lf 141300197744817) (lf 14967070879)) (node (node (lf 1220629) (lf 10200743941) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 3837319128084159954952) (lf 15571148966)) (node (node (lf 120407194820755) (lf 10200743953) (lf 120407194820755) (lf 120407194820755)) (lf 105015777091735) (lf 7449862223) (lf 68726792429613)) (node (node (lf 123708011454623) (lf 15435874356) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311917) (lf 15101272217) (lf 8523726910))) (node (node (node (lf 1679493) (lf 3277119) (lf 1679493) (lf 1679493)) (lf 8560118009301034107016) (lf 5033730115) (lf 436899747296051232)) (node (node (lf 10256632915856606773254) (lf 15033171973) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 62126769446953) (lf 1663051) (lf 62129454227497)) (node (node (lf 6241624093) (lf 15033171985) (lf 6241624093) (lf 6241624093)) (lf 35737953542185) (lf 62128917192777) (lf 69826572574799)) (node (node (lf 11208532131) (lf 105565599039546) (lf 11208532131) (lf 11208532131)) (lf 69823350956091) (lf 122610379350219) (lf 141303352131776)))) (node (node (node (node (lf 1335443) (lf 3211535) (lf 1335443) (lf 1335443)) (node (lf 30239321546787) (lf 123158724870216) (lf 30239321546787) (lf 30239321546787)) (lf 106115691372719) (lf 123709890977997)) (node (node (lf 1695879) (lf 3342675) (lf 1695879) (lf 1695879)) (lf 4094009387) (lf 13758963909) (lf 6778806307)) (node (node (lf 3246879172297385738248) (lf 11274616839) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3959857203) (lf 5167996997) (lf 59930564976683)) (node (node (lf 6375596055) (lf 119856968712216) (lf 6375596055) (lf 6375596055)) (lf 34638710399003) (lf 1810649) (lf 508967238280806448))) (node (node (node (lf 319495) (lf 3178785) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 128657893703776) (lf 127005338443943) (lf 127005338443943)) (lf 1581121) (lf 12913288357382577569822)) (node (node (lf 1812111379) (lf 3285391) (lf 1812111379) (lf 1812111379)) (lf 15906218149) (lf 15503843527) (lf 486445941139210276)) (node (node (lf 50031738740763) (lf 819207) (lf 50031738740763) (lf 50031738740763)) (lf 252230719546621972) (lf 14832738501) (lf 62129722712141)) (node (node (lf 53330676293663) (lf 126455112319016) (lf 53330676293663) (lf 53330676293663)) (lf 104466155389082) (lf 1777753) (lf 811091))) (node (node (node (lf 368657) (lf 3178801) (lf 368657) (lf 368657)) (node (lf 3837174995301750308872) (lf 16107143280) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115557105825) (lf 17114587295)) (node (node (lf 10182836931262867980292) (lf 425989) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12819243183) (lf 119311039013063) (lf 1908841)) (node (node (lf 981871590655615122) (lf 426001) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954168982) (lf 13893198023) (lf 132507057873069)) (node (node (lf 123708011454617) (lf 17046683700) (lf 123708011454617) (lf 123708011454617)) (lf 95507501207548606221221916) (lf 52233044189267) (lf 17181958334))) (node (node (node (lf 918828892453732484) (lf 3195205) (lf 918828892453732484) (lf 918828892453732484)) (lf 10994736881380318609451) (lf 5570617411) (lf 141302345490641)) (node (node (lf 100615985504407) (lf 15435874309) (lf 100615985504407) (lf 100615985504407)) (lf 91882494649641645356941328) (lf 58829979639883) (lf 7584161833)) (node (node (lf 14832345243) (lf 15435874321) (lf 14832345243) (lf 14832345243)) (lf 3825639465) (lf 114912858317001) (lf 61030076833839)) (node (node (lf 1351717) (lf 12483067962) (lf 1351717) (lf 1351717)) (lf 69823350956079) (lf 122060556427466) (lf 3219847))))) (node (node (node (node (node (lf 286727) (lf 3350935) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 139650460008506) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 53332555817037)) (node (node (lf 385031) (lf 3342663) (lf 385031) (lf 385031)) (lf 129205167038635) (lf 13624713411) (lf 123709622460577)) (node (node (lf 12282159251) (lf 16107217008) (lf 12282159251) (lf 12282159251)) (lf 132503030849705) (lf 129206509478091) (lf 128108608430249)) (node (node (lf 14832345237) (lf 16107315312) (lf 14832345237) (lf 14832345237)) (lf 3825541145) (lf 132505178579145) (lf 110620845065368920025317422))) (node (node (node (lf 73733) (lf 3178773) (lf 73733) (lf 73733)) (node (lf 56628003266595) (lf 13422788680) (lf 56628003266595) (lf 56628003266595)) (lf 105015911309487) (lf 15101304989)) (node (node (lf 1187857) (lf 3342685) (lf 1187857) (lf 1187857)) (lf 4094009381) (lf 56630151012419) (lf 7181459491)) (node (node (lf 119307817394327) (lf 12214919222) (lf 119307817394327) (lf 119307817394327)) (lf 3691405331) (lf 7315529805) (lf 486447590205374506)) (node (node (lf 14966595743) (lf 131951596797976) (lf 14966595743) (lf 14966595743)) (lf 279256166205571098) (lf 1613973) (lf 141303419347153))) (node (node (node (lf 1630343) (lf 3195173) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 15704342628) (lf 127005875364007) (lf 127005875364007)) (lf 292768064398032928) (lf 15101321423)) (node (node (lf 3422773267) (lf 3219847) (lf 3422773267) (lf 3422773267)) (lf 3288719399) (lf 44535120453641) (lf 495453140528414790)) (node (node (lf 87421711769747) (lf 15704580202) (lf 87421711769747) (lf 87421711769747)) (lf 34638307680295) (lf 5436465223) (lf 68726792478765)) (node (node (lf 87045020344130017658339344) (lf 12214255668) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 33539064504349) (lf 1843417) (lf 8389492828))) (node (node (node (lf 630829) (lf 3178813) (lf 630829) (lf 630829)) (lf 128105521160357) (lf 9445602264933595545776) (lf 53332690051105)) (node (node (lf 10537345173) (lf 12483338298) (lf 10537345173) (lf 10537345173)) (lf 1450033) (lf 128106595131529) (lf 62129454243913)) (node (node (lf 4093878299) (lf 12483436602) (lf 4093878299) (lf 4093878299)) (lf 35737953558581) (lf 53331750412365) (lf 62129856929895)) (node (node (lf 1335331) (lf 123157516910646) (lf 1335331) (lf 1335331)) (lf 105565801365660) (lf 52232909905995) (lf 141304358904033)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178765) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 12885721152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 96111964126363120197550110) (lf 68725718605853)) (node (node (lf 647215) (lf 3342667) (lf 647215) (lf 647215)) (lf 129205167022243) (lf 55530236715075) (lf 9445746397716005191840)) (node (node (lf 18143619768341) (lf 17046741118) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607917) (lf 129206509461699) (lf 128108541313192)) (node (node (lf 2214846487) (lf 17046839422) (lf 2214846487) (lf 2214846487)) (lf 106115288604825) (lf 8855378520966094717072) (lf 1974385))) (node (node (node (lf 1122437) (lf 3211543) (lf 1122437) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 126458467762266) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866527) (lf 69825498701915)) (node (node (lf 663569) (lf 3342687) (lf 663569) (lf 663569)) (lf 11611234469) (lf 127007083520195) (lf 55531981545509)) (node (node (lf 7969714099905612644488) (lf 12886007872) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661834789) (lf 14027432139) (lf 15839617194)) (node (node (lf 12819095703) (lf 100066832859176) (lf 12819095703) (lf 12819095703)) (lf 105016045559963) (lf 14564253847) (lf 141303419314353))) (node (node (node (lf 79791760533807327459983364) (lf 3211559) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 128658296356966) (lf 1384489) (lf 1384489)) (lf 106115691389089) (lf 140202833862815)) (node (node (lf 10403094675) (lf 1187845) (lf 10403094675) (lf 10403094675)) (lf 4228243499) (lf 3837283095438648967176) (lf 495452590436827174)) (node (node (lf 120407060603027) (lf 1106044) (lf 120407060603027) (lf 120407060603027)) (lf 252231819058266134) (lf 7449731147) (lf 68727060930637)) (node (node (lf 123705863954589) (lf 14630469684) (lf 123705863954589) (lf 123705863954589)) (lf 35738221977645) (lf 15101272217) (lf 2089087))) (node (node (node (lf 1679505) (lf 3162431) (lf 1679505) (lf 1679505)) (lf 8560081976655523119240) (lf 9445602263833815416992) (lf 436900847076180000)) (node (node (lf 30238650343447) (lf 13422862408) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605737) (lf 8560262138234951729288) (lf 57731273269289)) (node (node (lf 6241394717) (lf 13422960712) (lf 6241394717) (lf 6241394717)) (lf 4362543159) (lf 53331750395977) (lf 69826572574823)) (node (node (lf 2886000675) (lf 131953610063926) (lf 2886000675) (lf 2886000675)) (lf 35738356244535) (lf 423388948615217178) (lf 141304291786976)))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 12885917760) (lf 94569074278532) (lf 94569074278532)) (lf 106115691405487) (lf 12839492372788972978204)) (node (node (lf 1695889) (lf 3162451) (lf 1695889) (lf 1695889)) (lf 1417261) (lf 11953940561512599404548) (lf 6913040483)) (node (node (lf 18143619751945) (lf 1187975) (lf 18143619751945) (lf 18143619751945)) (lf 8855301943827497320592) (lf 1053955576194228418) (lf 61030211084331)) (node (node (lf 4228112411) (lf 102264782405656) (lf 4228112411) (lf 4228112411)) (lf 105565532782744) (lf 6107586579) (lf 62129856716849))) (node (node (node (lf 1105927) (lf 3195163) (lf 1105927) (lf 1105927)) (node (lf 100616656707747) (lf 139652607492186) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588751483038) (lf 69825364451407)) (node (node (lf 1712273) (lf 3162479) (lf 1712273) (lf 1712273)) (lf 12685025453) (lf 13893165251) (lf 486445941139456036)) (node (node (lf 7969822190145161560200) (lf 14630838362) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661720085) (lf 14027432133) (lf 1941613)) (node (node (lf 1318945) (lf 119858042454056) (lf 1318945) (lf 1318945)) (lf 104466222637210) (lf 14497136790) (lf 1153054011597390000))) (node (node (node (lf 7379382255801213173892) (lf 3195179) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3837174995301750325284) (lf 131957099724906) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 141300197744801) (lf 140202699612367)) (node (node (lf 29138736029715) (lf 10201636888) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 114912455614661) (lf 127558852591782)) (node (node (lf 120409073901723) (lf 10201735192) (lf 120409073901723) (lf 120409073901723)) (lf 101717107859607) (lf 14027448523) (lf 110016382146554406048989228)) (node (node (lf 106113677893785) (lf 15704342580) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 14564270233) (lf 8523595838))) (node (node (node (lf 1417373) (lf 3309887) (lf 1417373) (lf 1417373)) (lf 1400875) (lf 5570601027) (lf 141302345490653)) (node (node (lf 87421443301523) (lf 15033475168) (lf 87421443301523) (lf 87421443301523)) (lf 91880723694654925561987088) (lf 50032947060803) (lf 7047258185)) (node (node (lf 10805813403) (lf 15033573472) (lf 10805813403) (lf 10805813403)) (lf 35737953542169) (lf 101553310987325458780586000) (lf 69826572574767)) (node (node (lf 11476967587) (lf 109963645616186) (lf 11476967587) (lf 11476967587)) (lf 35738356211759) (lf 122610379350171) (lf 3162371)))) (node (node (node (node (lf 1597587) (lf 3244303) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 13422592072) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372703) (lf 123709890977949)) (node (node (lf 1433759) (lf 3178845) (lf 1433759) (lf 1433759)) (lf 7315234859) (lf 918844288368394372) (lf 7181492323)) (node (node (lf 3246879176145877778440) (lf 11275395112) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3557187619) (lf 6241755211) (lf 61030076801067)) (node (node (lf 6375858207) (lf 123155503644696) (lf 6375858207) (lf 6375858207)) (lf 34638576115755) (lf 14832836757) (lf 508967238012370992))) (node (node (node (lf 581639) (lf 3211553) (lf 581639) (lf 581639)) (node (lf 127005875314855) (lf 131956428636256) (lf 127005875314855) (lf 127005875314855)) (lf 35738356260913) (lf 15101321435)) (node (node (lf 3422724115) (lf 3309935) (lf 3422724115) (lf 3422724115)) (lf 15906349229) (lf 8486430125394151096454) (lf 1892455)) (node (node (lf 50031738707987) (lf 1106020) (lf 50031738707987) (lf 50031738707987)) (lf 270245118056103956) (lf 15906480325) (lf 68726792478821)) (node (node (lf 35736342732825) (lf 128654135607336) (lf 35736342732825) (lf 35736342732825)) (lf 1548349) (lf 6510288969) (lf 811059))) (node (node (node (lf 630801) (lf 3211569) (lf 630801) (lf 630801)) (node (lf 101716168335525) (lf 139654083887216) (lf 101716168335525) (lf 101716168335525)) (lf 141300197728433) (lf 9371954918371161129118)) (node (node (lf 10182836931263069331460) (lf 1089588) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 11745452199) (lf 128107132035271) (lf 62129454243941)) (node (node (lf 981886983952629915) (lf 1187892) (lf 981886983952629915) (lf 981886983952629915)) (lf 101167352037526) (lf 14966972619) (lf 131957302051020)) (node (node (lf 7084274890716363292816) (lf 102266795671606) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95509714830349899919622172) (lf 52233044189259) (lf 140754602934462))) (node (node (node (lf 253969) (lf 3227973) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 5570650179) (lf 123710025113761)) (node (node (lf 10671562903) (lf 15436128358) (lf 10671562903) (lf 10671562903)) (lf 97318524526761) (lf 58829979607107) (lf 62129453998121)) (node (node (lf 10805813397) (lf 15436226662) (lf 10805813397) (lf 10805813397)) (lf 3825639449) (lf 123709085573321) (lf 69826438324303)) (node (node (lf 29139809902627) (lf 126456320278586) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956063) (lf 122060556427418) (lf 3227907))))))
set_option maxRecDepth 524288 in
private def p2312359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc4c1872d0b3a17e44af83b70b6a0c6c1f68bec9713258c5ea898f13162f844c385f70c0a25fc5c483fb12d61fb44bb8c1d0f8e1f2c4bd82ab077e258c202896707f625ac205840d07da244c05388cf0d2e1d4c60a87830fa2024440e881b118e2314408889100d205b4338866f0b7e15e260ac0b5016611944b186c90d8e0894250895b0b760e3c60a4c298d3e1de45e24b89971203ac2fb8c278b3a16d25c4c9630cee2e241a64c2586360da41a64c2381d616ea610c61b17dd307e2ce85b29747007c0688ba297ab17dc5f08987131618143f287db07da1fa44b58af317aa259c215859d12c616d44af80eb16f93076370897a9837007c25d810b0b75306610d8b5a982f0fb43ea4c158126245c08580d1076d304e1f684469823082419e4c0f97da16d2606c0b7016a1cdc3da4bef8bee02dc2ce80b300d601bc3148693131625ec302895f17be261c3f68bee981708e436a4c09809609625ddc6771776258a603c4c904b9301631787d2980712842d94c0187ea1f525ffc31d06752ff634c86b6903f207c0484bfb8d4e1f0a5fcc7790fa52fde20287d697eb15d433a4bf3803e05645d14bf18c0a1f1a5f7cb6512d52fb6075834c97d71d2435a4be9877e2f9e30287ca97cb1c0c4bf869712f52f8e3e38bcf8e6e1eda5e5c3ed077e119233bc36912bd17de5f08987179e262c4c7862b0c0a02dc05a809701261f5c3e587c707da0efc39b87b70cee197c2fb895f07922f2a5f0c98b0c0a25ec5efc7490f8d2f7620a896697b71d9c34f86c697b315d42df866c97af0c6c19c4bd5816602c41b2836f070a258c4ab81010b9604d25e9c10116892ece2e18bb297a308245584bcf80de194c03586490c512f3610486b897970edc4b34bc98e6e1ad25e3c76f0fa52f1611286c89787082419c4bc182020e2c09a4bbb816602c41b2837f17752efe3b48bbd8e5a260a5ddc9571773040409a4bb787820e925dac31b0f852ece0e2866e976308241a04baf85ea1e6a5d6c7690fa52eae34c87390d6d2ea60dd8672974f091436d4ba5848a1b625d1c5170c052e863bc86c6973f0c8c1a64b9d8aea1e625cdc5750f412e6605a80b1047e09aa5cbc7790d912e561c4826a9727124c35a4b918e7e1f225c7c2250d952e361b28b8b869e2e2618d895e970f1a6439c86f10d692e160df80d902352e0e1f683628ff7231c3fd4b8183862a4e549809096ff0a9c150844896fb0c6c1a64b7b8e521c8c290850096f31cfc53f4b77837a0fe42234b67816a02cc1bc836916ce25aa5bac0d906752dce1bc8b71863a0f0419c4b6f8e0e1b4a407c80f00d12db61df87ca96d70f243e547f9883611aa3fbc7f90fed2da639f87c696cf258c210846c96cb0f4c3e54b638e761f1a5b0c7d50fae155431a888981221e1c41188ad117d0f9e462888887cb0f9c03b83e496bf0e2411f827296bb090c36a4b5b87120d6a5acc4bd0da52d5e25d86d296ab0dec5a9c04b024113762da84dd0b752d460d181af08d52d3e2c087b8969b10843ef4b4b871e077409a4b498bb21a4a5a3c4b30da52d162e585b69687086c12c4b41896a16da575c36915d52cfe18387b8967b12c42db4b3b846e0d7a59cc23f06bd2cde38287b4966b086c1a54b3392021cfc47c4b3184360d7a597c3fb0fad2cb617a825c904b209447e48758122103c41088bd10e921a6463886896570fd43eb4b0d8a922c32454c8c51151209656588f8900f0244403882496530f241d24b278aea19ca592c485097d2c8e3c187d296431dbc58fc6970d8d2c7634b86ca963710541ae4b19847e1b5258bc42b076d2c5632d87da96271e143ea4b1185c60292587c6330ce62c362a587d2961718fc2da46cf8ef21b3a584c32306952c1e42e8835918a20d2582c62b0fad2c0e014802702412c063eb85550fa92bfe32985fe906f231c41b4afd8fa60b5c2074afb87da1f5a57cc7750fa52bde188846c95eb1a7c3644af387861f2a578c6510a22180a577c62b0fa52bb632987e495d700ac0148ae986360cf2573c62f0fad2b963eb85c715c718ac2da4ae1896a1b4a56fc5c70c9216d256ecad311b92b6e32a85ba8fc710943f14ad98b8e16d256bc61b0bfd2b5618e8ad3805600a419e4ad1894216ea567c76f0fa92b2e34b8aca959b128436c4acb805a00ac35c4ac98ca616ea563c6090f952b1625286c690a3230c4284ac3896a2aea560c4b50db122164618884957f1a7c3e14abd8ef21f5255dc5c90b6d2ae625a86da956f1fac2e686490d252ad6016802709a2151c26a4ab3863a0f2419c4ab18d2e1ada162c2c504f12abe44488c510f52ab6147873495571a6439c872295531a6439f8720954f1a643944aa58ece28ea551c7390d692a86217865d0fc92a7e0ac85fe953b12842b14a9b844a0d2a54cc72f0e6a0afc29a807c952f0b8c0fd4a9583fa07ea549c81d152301a43fec7fd10212a3e3b386c88fef1fdc0074a8d801e01a43fb88c5101d2a2e37886b6951322244628890950f1444542c6570bf92a0e20287d495031d2453fc3d30f9129f625a85b294f708a41158a79801e02443fd88c7103929de40e809094eb121c3964a73871a04d2538c1010b6d29be11f86d894db275437289d894d70de44f04a6994ce27841bc89c694cf0da41b789ca94cb299452286e51491299637086f114a1298e0ad801100f9) (q (ReplayFast.packedGroup 6 0x11436d49438e5a24cc3b2493f83f20d6a49dc209156517d62fa8623126601f2495c92b0f8d24de18e8375178524ce39682b30e6924be0e28381089124ae4fd860913f1249e1038ab092470c6c66c491f8dbe2c82011c9070045246e4758922922f238c48f49159216246a479c8f7122d233648789149193240c46448c791de231a462c8df1189230e46b88c2917b23fc45e48b191f622c2456c8db1159228647388a0913b23cc44e40a591a6029244dc8d3113522664688898808300bc0204037919600da43cc02510f107de01981f680b300bc02c4055805e015202bc02f00ad013e054804e809b02a4026405181520142027c039009d013601c804c80a300e402840a5919a029200dc01b0149006600c80a4802f005c05240239296008a491c92f0045247e49380229237253c01149179276008a48ac953004523264a38022918f24cc01148c59246008a461c91b004522f64a18022916324fc01148ad923e008a450c92b0045227649b80229137245c0114899922a008a04dc09b0045026604c8022808f011c0114045808a008a020c041004500de01b802290f32324011409d813a008a021c043004501a643c8068801f21e40074091915a0242401c8ad10052236456888c902b22f440a4805917a2012400c8bd1001206646188188fff230c3ff484991862122418c8c3106120ae461882a901b230c4064897918e22c2445c8c7114121be463888a90af231c42b4847918e211a414c8c71051208e462882290cb23144374855918a2152426c8c51099166644d85989047225c2cc4821913a166240cc8990b310cae432832a8123208c048481590420242034c81900d1204e4098068900b2054034400f900a003a401c803001d2006400800e8fff1ffc0074a7b807a29ea60dc01b183530fe34b8c3e970b0ddc5c246cf8d3e1b3a626c6df189930f61c58c3c97a31b8c5e84b6786ca2d9a079c03b01e50bee05682fa85f302b417c42fd815a0bf20e3c0ab038d072e05581ca839302ac0e440db8052036a06ec02901b90bde05682f6842300ac108420d80560832107c02b041d03d601d80f4845f00f4117422d807a08b2118c03d046108ce01e8232895300fc25444ab807e12aa24ac02d092915de0578576809f009c027404d804e013206fc02901bd15ee057857a8af302bc2bc4051804e01420fbc2af03ed30e605b8c38964b011c59244bf808e12fa02cc04100b1164e05b85928b1b02dc2c64591816e16422c7c0b70b1d03a601880e8862b02d418a4313816a0c4a18cc0b50631077e05981de83cb02cc0f240558082015202bc04100ad0b1614c82c483c302cc0f0410b8086042a124c04504910c5e05a8316843300cc10c41e38166078a126c0450499092e022824a893f00d424f42178066085a10ac0330429318e0598c62983b14c460e4cd98f7e0c9410686b699af07141bb844499ab01ec1f54cd38ed21f52668c5110bf9333e1a58ccd8436332e25e86da999314443964c938a22324a663c5cd0b65331620587d4995f014c09b4acd84362b3240ec157076d2046659877f012220744638811195e1d1c3a28068998706b41db4cc18b121a4265fc0d7023532f63ad875d00f932ee0b987ca9037206c0484cb98a0e1cb265bc6490fbd32d61548338892f134c26a8473092d32ce3098cb187b61f2a657c7c90f8e0f6c1ec861100d132b616b82d5069532ae2068ca98c6a1f5a653c0d907b60cea652c31b06d2328e1ed87cb194305cc19d481780d222b440b4c9f8e761f2264ec7b30a761ee264dcc23069d326623e86c6992f076c2354c95894231a43e947fb8ff6003a649c6050bf9324606b80ca8ffb0bdc03487fd10bd323e34b86c70f8611f42544c8d8c2211dc645c069092a204c43fc8c310fd1b6611e86d899130b24163834a990f0a341da4c85877e0ed243ec8c710f907de0fb82169907152c3d04c8183f20ed263fc4a10da531f616f83bc98f712d45b74c798d02119263bcc5f08c931d611486a30d9131ce2c2868c98e318bc5fc4c6f89422bbc2dd4c6d851e0ed2635c5cd18d318ac2d94c67891a1ae2632c60917bd318e0d0817703c131860ea81570369317e1df87c898bb1d243e44c5b8c8e16ca62cc6090f8d315e287848a98ab196c3f24c538fda162c3dc4a99877a0ed40bd8a988ec31cdc397475f8ebe01ec3b04c5185ee024440d885c989f1adc35e869b0929313634b876f0d91312e11f835a98931bd45d74c47864610141d24c4587ea2782621c24506c5310630987cb02da19ba61fc6e10d9530f620f80fd06b930ee50083c3142530e629d858c986f0c8c1f7834a962301145884c35885a1f72619c31d0636277a618c433185f19743ef4c2d835e16ea615c6970d32293a40dc8c5103530762438516982b1f943ed841b0fe92fbe3818c0c916f231445b4bed863a0ce25f1c42b06c52f8617a87a097ab1b7c35a4bcf8d2e1b8c5e64b898b9229f233bc98b0c0a2f543e583bf0f8e1cdc5c4867717de30843f9895f16d6259c20a83b712f617e45dec73f17792e264c58be1130e02dc05a860517c519de4c58be1130e181433b80b7016a2f8a5b0c0b7016a2f3a33bc963131619dc5c48bd5131e2f845f7861b12ee18143e387cb077e2d845f6896696c31afc48980a7080a0c8c541834b05aa2d8439f897a97db1cdc5f785f712f6) (ReplayFast.packedGroup 6 0x10241f6831d079238342e18b6b19661f245f6833b0c220aa406b8cbf1522201440788170fa629dc41d8855116620443ba81430eae0ea4101827a9c1b26cc6b889909c072a447018a769c17242c1be8df09c13002406d4e07861e1eea702c5690ce5380e3198dcb161a184469c86729bc31c6c13d4cbf880e1014204831d0c66199c40a8a77160620ec4198a91053e0ea40a18de1197d380608081329bff2c343384df19be237f61e48db112f137c618e8ad31be22dac30883c90f9232cc20384090bb60c746fe803b000e00e42e18d6d1be6047c40b83a90cce216c3e9871704f537f62ed8dfb96d61844659840708120c741e48bed1ada37cc0ff8a91102e0ea453b885b0c6609ec40887d29be30f246f88db1134137e65f68d6d03fe2a326f8c3f5080a0fb46fc8df1125a35c44924df991d235c44704df196d618441e487c91966101c20485db063a37c433187d3102237e41d4829f1522205c53b88b30eea24ec3ab4df988120f246f9c31d1ada0cec40280bd1076050a6f8c409080e0fd46598b6b0c2237cc6f88df79ada2a426fac009001a16626f8c83f1be229da6f9c407081218cc53b8da7152137c658681c70ce51c7e38f827a9bdf09ec1d44dcb8c66372a485c90b13b537b634c89d69bd727643b789d49bd3275c3b489d89bcf21bc53b4de58d3a1a6c3fd490b921629026f1c21b02020d826f0c0c301e9377e33584d49bbb07e41484ae381d62b8a6edc3c119ad376650c83ef13e52d060808b409baf0fb46b74dd59ba609142dd86511b912d062e88b409ba7091425e8dc89ba302a4056825c9b9f0b2c16a82569b9b0b44549447988f21f0a69dc34d195a34ec0794dcb961a19b26e1ca490ed2291a6dec2850e5d354e1e081bd0889242e18e894d131224244e18a6106fa058c52582090df236c41e383c5121618ac31a86331b7a1f446cb8a531712289c67889a91b0e172c60789f099e31be468f804b0596096453b821b15221b6c249856f0942133a485c37d1496082437c8db1078a0f1c1df8a6102c6285c4c58909121626244a68d530fae1f4c5fb83ed0812101c4f88d9914a6370c2a28b0d0aa6372c5c48d87144e26a46758cf09b97371c10d8245048e095c1738dc9034e11aa6e4c01b002e01126e3c3631b8b16c436d4dc394ee024454888bf0f0e1d2c2b986bd0f4214a41738d759aea19c26e0c04b04b536fe39185210e5136f637c8909131225343ea8a83080e27c453b881b100e2a4442e88871b0e36d417d89a91a3e289c6478b8914a536ee10d82569b73012c26a4db789761b6a0b1c37d131225341fa87d50fae155431a81629b6b1d2c6d9c5730f31365e104869717a21e146cb4d558d321e046aa4163863a0fd41e081629b6308245f64daf84121af230bc909131219bc339852500d2229c30b416386760e942218cd7088a02f40b182e901b620ac40f4dad8abe30726d5c6a10d4629e26d4c4b51a21369e1be8d6d863a35b26d2c6071521368e3b78a829b4315d42e0866c9b3f04040984d9d9656272a6cdc5970ffd3666104869717a22c8c6cbc6b914ee14ac5484d958eb201a445a44ab88e612aa6a9c2090d320df435b8d5317d9364e2ba87690f3136464be89411525363e17d825c9b1b1c0450f4d8b809636260e2811e9b0f172c6c2c1010b69360e3528d818b2a1f0a6bfc1c70ce935f6111821f14f135ee2b287b69af3181c6bbc56f0cd935d60db846a9ae70bd42214d71871635be080835c9adb0f146b5c205067135a612e825b03d208ca6b3c2f5125d35962cb8595027a29e26b1c50307ce203a6b0c5650cd9357e2028a9a9abb0bd41ba84429ab710141a64d598ab216326abc2eb0f3d355635b8a770e822a426a9c7d70fa61dfc3a08743078e354620484071525353e34c87c29a9b036c400882c9a971cdc5e84d498dba1ada6a3c13f1519351641588129a8715d42694d41818617ca69fc0af015619ca4b9c9730036005c00c889c9a7b0c743e14d359a6a050269dc831103d34e60e38805108534de34b87c29a6b20dc53b4d339a660e0c1bc89ac9a6726cc1be89ca9a6334c41b8837d138d34c64d68369135d24de1e089369a5f196c32e801a9a5b156c2b084f09a570fbc1e184429a530a3c54c4d278ae615b45494d2591622e444644d2393da1cfc4f44d21937216fc4da4d1f870e012c12e4d1d9486182451b4d1b949a1be44e24d1984861b6a68bc28f197a1cba68accbd0e59344e051855f0e6a24cc1484d118e061b4a687c5610abe122a686c047008616da685c1c50ce12e5e34f8b9699f328f43048a30988b311467c4d0987ea10144f04c458fae2fdc6224cff99fe341e52d873f149934165fb89ef175a27b2681c7670e4134060d6815a99ff296c67a8a4c99fb30ac67dc73f0d6933e64fa8b2f13bd33de46488b119eb1a6435a4ce399c6295c39f8a4899e715d4678c04b09a533be52689c514aa27cc34b8b8e99db1e8c3964ceb99d616fc2e2899e99d728742e1899a99d312742764ce7893213b2552caa514793396058805899c71cec3a48a4699c328e42e189a099bb28e43048a2c925724ac66e87c68beb17dc31085f499bf041c1ae4cdd8f920f244e88609139d336e156872e99b3227430488f29787121c24d894296432dac3e389538e92274a4a7c6d50db61384388494b806200d42d44947808e))) (q (ReplayFast.packedGroup 6 0x38c46a84e6b9b522752734c4070812201c6a888c107961e1c733c7470f9139964d686ed13aa398e36e8ae09cc30e040e284469cbf382c4ed4e2f820238bc25e85ba9c5f0e2c6b7841f1c5d38ae2028e2a9cbb1a8c10f86c89cb7121c298849e9cb321f45488207189d382e0b189c51c1638661be8e189caf20344094e1f838a036a708c66d032619d2707c5730a561e62705c16314c137f665f8a769be71a5c52a4dd7902e216c1e4831d156637cc6eb4dfb85e21d443cd4df7805200ac19f4df184ee1ddc13d885b102e1cbc4c04d27815e349a6ebc3a903fe09ea6aec3c916d632cc3e486110eaa203a65fc37b16ea37da581c3c11ab924d62ac85909257395c2fe46639056036a0b1c1630cc626e41be892b06fa176c70546638cc60df46fe837f1a620d943eb83ed1c1d198e0b186631c3e247446c89590bb632fc3eb8b010c6a32cc581466382c6375c3178663126a3842331cdf10cc5375e3eb8df11bf5371e42a827a9b4b12845e94c0f8c16303a0b1c16314811cf62b8873d0f31366613b83a296ab012c5aa811f01ae03d2607c13b0bd9185e2f6851f0be5058e0b18bf7074e1fcc4f8861713520e2c4d48bf713e22d0e6eb87d68c2f270c1be8909131225340b187d7080e10246d38b751686185c51a8c0f144e2e245298a4b19e31bb46cc4c0f8b861f4c3eb8701009635e4607461793860df42e18b751b4e24244c4894d0fae101c20487d3063a176c30b8a4b04121be46cc833d14a6045c5c48cf1144d2d0e4e1837d0b862dd46d3816317ee27c44848989129a1f5c203840907da0c746e38a3516862c3c3378da51c7933c671c8cf09b8f270c1be85c316ea369c0b18bf713e21f5c203840907da0c742ed861716870df44848989129a292c10486f91b320cf452981171686371a724c77f1c91395e0d686009cab071c40a88429ca719cc292866e9ca31c040258e389c9f091c36d4c8f82f2033c0744c0f9c72354256ac5c90b69058e31986350c560e9c607837f15aa2dd44a6898913861fbc6d3878f02c61f546478a531712289c525820919e1323e4e18989129a18cc31a86ed1b2e292a0b1c9c31b4e058c4c4894d0c6618d4203809110c60bec64787011a3e39361048a4a991f262431a8633129a101c40f88850fa2270c315831d144e2e2452986ed191e292a255c04b09a612ac26a4d43807e00e46a189309c9708945844e47863a391a607c62b063a270c4d4837d1b0e172c60789f09c93082437c8d5491572054455863a9c8f0f1c6504e458a5a2a42721c27b07552dd618e83c716e92bae13b872e921702bc0558674874f242c57589dd074e27444e7862f0fae0fd41f68bf7138e18244ae892111ba1f2c1e68e430b8638d2721c9cb1c8335c44c94e3f87961f2414f83a29aaf1ddc6ab4e3d8812101c53b4e39961a154c2694e338eaa249a6adc3231ab538be20e8d7e874f2bac485839913ba257449088dd13a238bc2e183a717ee1f5c62089c70812101c1fa89cb1c6a18143088e3313ba1f4c3eb83ed13a215145878b230efe1dd40db89d513ae276471c83bf0f921cdc39782b107d205ec2ff86551afe38ee1238dc69c73237c23583091afe195408485fd0bfe310c2898155013138d63eb840708121f2c3e3866d1b960f2c713c52715250e9e4d685db12ba248446e862b0c6a18cc71386110c2638dc3ea8e3514ee20dc54883cb0f920a7c1d183a70652050a71ac3870f0a38d44ea87011712273271bc95d124223742038e3394ee2a44718c3cb0f921d544e94e278c6618d431589ad070e257449088dd0f961f1c1e583cd1c4e38cc3ea8e311c6b0b2c3c282d513aa096c5c4804b139938ce319863512ba248446e84071c6329dc548875313a538be4c98e2f17ee1f5c4e383ed07ea35c44e54e2f8c56172c6c389c71a620c8c607c405181d38b607585b49c57271c714c3ed1ae1389e37c89d29c4b14bc2c64e23878638860e284449aff257c00b801b0032231268ecdcb1036380c41e85271afd2bae4858aeb1c4234745b54e2195d6242c711837d15d6242c7108e239372387e70f89b69c432bac4858e21125724ac5158de187920c745b58af9874a17843eb492b87922fb40ff831d067635b46d88a2b080e10244ba88f512720e644958b6b0a5a183c548881714ee216c45986371bc237e46c18af90ead3886575890b1bf6387c708c8f112e238426fdce1f126b25c449a88f11bf52446281888f00d224440074e1f8c122daa575caeb138a0df470f4195832a030c0a14e1f95d6271470c890a9c3b066c0c8811e9c371a5c37186b89be7065c6f94e19879236c45264de1817a03041d487c3059e3782575c5db12162bac4dc837d1c15385e18e83c916d61f242968d6d194e385630a88051149382e1e4897511ea0c745b587c9194237362968615114e35b40344aeb9216382c5758dcd1bfa1f5a709c019115937f6698837f1c1a26426e6c7d70c6618d4659891d11b22564581c3c916d61f24308831d17da0e8c3ea82a91b992bae1be86638cc6176c6fe8e1111ab2bac47046638bb637f43eb8b6b0c56198c3338e111606361c46a4d459a8a036a708c31d07922dac65983a50fae184431a8df29c17242c7058e109aef18446bb4e118bb632fc1b2837f080a0fb44d78e0f9ade2642706c62b1b0d32fe20289af123a23644ac83f5080e) (q (ReplayFast.packedGroup 6 0x1be45fe405983ba0e2c23682b707d206240c28695026e162c02c4df18b121a526e8c1dd071604da678ca0f13d239dc4d04617819a03a21cec83304220e741be8e5f0c560df41fa840507da0c741df83c7078a253430b8a4b04121be419e8dd101aa285c67887ed01ae39346f886371c7a35446f286b70a561ae2726c68b0b5215942c5848d144e367e2e28db8873b26244198211073a0df472f4cf193e2285c4d487ed1ced319e18787b6873b0c744a6839d0c2f0df4569439d873a0df41fa8405063a292c104833d01aa27c450b8d9f13510e763e9839b073a0f141e3840708121e3c18e8c6719e238f46a888071182185c3de85970b2a1fec0ff81f31afa1e1c27c87270a5a17ba678c7d3073a153c2f985ef0f7a181472680d5066e3a3a633c3c5078e0df41fa8407080a102418e8e4d01aa035c19b8a4b19e21e3c6f88a4b0df2319c3e18de50d3a213c42f823305f6095a633c7bd18ce16a2726c37d063a393419e4e8f8b52123452586f90d7137c630d8a34906720cc4598df09d1b0e8c745c1eb053609ea742c6f1137507b60f6820e9be327041e487c90e9226ea6ebc7490f4122ce41982111d0a375c4594def8e921e626ebc3c9063a0df437e8b6b0f920e9c6fb83391cfa391c39b874f0e7607fc6eb83a31be21f526ebce47063a0f246fb87d11cfe203c6eb88550bc237ba459c3c9063a19844a48905130a0df46d88da716d61f24723852d102e22cc3ab8dcd1d130e8c38b87d49b9b2dac1e487c90a5a0df47238d510c6e3732742c8331d121f5c1be8e849b3f07746cf4e8592761f4c4bc8e849d130f241be8db114913a163ba876f1ada0c745698407080a0f2437e8b6b0f92391c3a78793102635444288e849d0f18343078d50827f04fc09d80da9d0b00e46b44d9f8716367a741c1dd0d1d390e26c8485093d37f61048baa9b331f4c5d6876f149d32fe6cc872e906720cc4e14b558c96191c6e448339c8632fc6728dfd063a084452e8a2710660df43158b55135207742e78e5d0d1e1a4c4f88539080a0d342c780eb0ab216e2740c039007a24f410482589cff02bc056879e9cfb101c73dc7770fa939e66e8820912f139de0ee838b08d117de73b80b3016e17dc34a4e4386fa29747218a1697431a7c5d04e77816602dc3494e7584ba39ce12c82c705f539c62bb8e6f80d222526fec211197e37f43f84e6b8b9e3612721c3f51cd537f6672831d129a262452e8a2706fa35b44198b55135207742e78bc113e210141a68b0915060874580819d05aa1da40488d3b10b6030c7214b5586fa35b437e89091312253402585c516ea39bc5aa87d50eee012c31585c70b6616d425080eb09a6047c2b881931bf939be586855109a52d563e88d510ae21e642958db89067289c52e8989129a10f467286610fae2fdc3e98409080e27c43ba88151066210c5aa8e6d935239760ee838b0b9e2ee25aac37d0b8a2dd40e58b54997f084472e8cbe9cd70f046b94e5d94ba39743ea876f14a639963158b889cbb18ac20289f11cba26a42ec8d849cbb369c37e837d121226244a6831d16ea39945298e6b1c7a39746a84e6b8aa2247c5254e658c5629f62e68a7c997f1f5c1fa8a170fa6101c202840907da13044a6898914ba27c41be86fd0ede1dd471e881f101a214465f89a9009e07741c58d6905ce11941df8e5f9b62292a65fc6fd06fa24244c4894d063a32fc72eca4b04121d2c19e86b701ae3792255c5c1095538de1d38e2f101e38c6308874f0f8d38be30983cd0f9538ae43f88129bc70bc43d04809988235dc40743a787960ca63a887c88423397c70589dd12ba248446e89d1135a0e9c3f987ef087a1e3c19488090c5618d43198de3139a16fc3ea8e2b138e34c4191834d161232b471f80eb043a29dc40d885d1cca16d42dd84a10422172c4c94211908e1c040258d1f01da1344108848f0ff538ae31986350c5610f44ae89211c561de43c28a771036225c42e8e651c5e361c4c94e2f8e0216fc1c3804b1a3e096c36284d109a6148c33287cb0f8e0f2c35987569c570d0c21e895d124227547158e2f132538ae3808387009638ac16582d504b538ae40d881f10ba21447328d689bc726b43ea8de3138e34c45848225171227526f1cde313aa1de44eb85c90b6616d425684b1020e04244628d7f04820c2420e828b05c920263eb83298f1e10f44ae892111ba27444d68409080a101c4e388090c5618cc3e88e3d1036207c423885d10a238c47158993070e170c71b89cd0096399468f8d6904b63974194869704220f2c734c2a90f910ca602586c70942128c2dd8d7d01d60ca408e80c10f85399617d82a51c830f2c3e44e379c62378c4ea85c90b661284363869713a5378e3818de29c6326b436e87010dda27344ea8de3896a2d5c5d285bb020e2312404c405138e0fb44e889ad101239042df8c411aee1f4c2048e511c6d20264d689cd1cca1f4c20289c707da20241b283871ade264a404c9cd080a271c203840907da1e3c21e895d124227447188993071639a43c1881b101221740278de304b6096415082fa9bc7264c6f189c69cd3264c4e68405138e101c204878f087a257449088dd13aa39ac40d881f10122174428804f1ad20bec03180671cd139ae381895f11be151436a8245048e30f46e44e3192ba248446e85c3188238d43088e6b0f06) (ReplayFast.packedGroup 6 0x2ecc3e686750a92389a088c11111bd3aee3b48aaa99ef092436d41458e7e33da088c8e31d76243c77c80150026004408888ad028a23ea78cc77f103505160a28efc9e2b157436d4c918fa6153c2f9414584121be41b4831b073210f446880251d4a0cf419c83db1db62a44407881310be20d443f8f09028a035c0a08c910f7a3b0435c874908ee125468f8c8905f53c26206834d033a1f5a76dc7531b5e120629487c6828b0da4104831b06720f6c19e8399106a05142408ed1817a0502240c3691d4a009418d833907b623443e38753102620ac00a801300221cfc4648737077e0cf421e88cb006a00c476888f701b6030405d8481069a373444e83ed1a3a1cb41db85bd0bf216a2768c8d711a200d401880150026009400880db0baa0304240889d0c3616a20a2c8d706d2082418d86f906720f6c1df833d1d4a10f446888cb006200bc00a8013004a004478487c51d8236bc34c869d0d3614a446487f7152202ec1a68dcd07da380c53b83b5076e23dc2a2828d03ba175405281a9025d044647183691df20e6475d890f11a200d40188025049e3bf476d86051e2a23bc78e88f70c22184c30485bf0b5223ec37b8ea51956203c41a81451da2234447b8613004a184447d8ea500d2204c4078a910c1223bc64881110012003441041118636234446580251e3e03043ff847708fa1334268856902223c6278fc7bd109e182418d88d111960cec3e286b5091e208c076834f1b9a046c53b822f0cce2c8a648c31b119600943e18e9f0d361fdc0768c909e3b3b6c783c5c71e0d3c6e2a28efe9e33373453b432987b20ca278bc40d01de0d3278ac605006a00c4789c5c90b513bde01a802f1dcf162c2e684f29db73bf477c83991d76243c47180150026004477b83111db623dc3f68ee7118e3c2e3848c529db73bdc00a801300223b6c2df85c3118e235c3848f0a9db70da418d88d1119600943e587c7196632ac6e583d911f61d4c76d4ef7802a004c0088ef700453b9e47d824f06d20c6c46880150026009400886f70f961f1c75283db0e6e1d4c39f880f10262a4440687b70f66159438288bd0d2e1f0c789833d04061acc77384cd099e17140264ee791a2232c01284a509461fdc062834d1b9a3b9a789c69710aa0c6c465802501820cdc35c848f0fee08a40f9834b059e09f2788c62f0fae17b41f68f0f82720eda786c3df100a21aa77ccef91df93c2e1c78ebe9dfb0054009801112293be64738ef911c63aec46f8661121e0da477e4f098b7a3c1e01a80311e0b18142d44efd8792101419188d1004a1f245b58e3f15f2391c2968e149df33aec48788e711c600540098011118a101447b83c90646234401288fb06d22e446ae885506720e8c3ea8cad1d153aee77e8ebb1df13c0e1e48b909df3004400980151dfa1f743f587e90046194c77c4f0188ea140277cc0110026005477c89149dff0a34052444f889e1a3a77ec01300220054469807300e201d43f287db083610943f587e914c6245401188fb17be18142ff8cd89df7201443583dc9df3336477bcbdf11f53bd60ab85fe9de71bd46fe4ef188361f7a777c0150026004430285fd19b13bb62e5810a9aa70fcc6a94ca9881232a2775c44702da110a774c7750c661f4a773c40d14ed3b9611e830505c93b8e1e487c89dc308ec20e83609dbf1cac1dc4edd84160f3c19c4edb95223b6653b8ed7881632b43ea4ec79b961f4c3eb88d1119600943e882d718823b1c3374ed58a220292769c28d0e5d3b462e588d69d9f0fec1a54ecd8cb60292765c5791d93070433a4ec783222a4a762c1dd08d93afe01780331d7d3b0e2c584f29d831be410486b69d7f0c4413a4ebd8d361a743fb431780e600bc019827104ea0b6c18b4ebb8cba196c21180a49c0300c40178e009d73008c74d88bc9d6f04dc09981a303c524d601a802f00ea13bc49a84f29d6b157c3004eb3834e078a5fec20b17f91bbe37786ca9d630fb41db4eaf82a21802158c3b705620ef2166c2cd03de09e272cc5771cb2224a738c7c90f8e0f5c1ea85251ce13ab635b8eab8f7e0ce2754c42b0769358e28e84948e3325dc00c801711e512063e185ed0be2120438c86370a42358a753c5ff0c060624299807c9d4b0f64751c7550f913a7e34e831f0f853a6e34b86df0ede3a6c3634e9d807e3a7a74dc76f0fa6154474e803f0faa3a6c0cf86df0d2e1d2473f8807110e1ad42a88ea188e612a274fca911d213a763b786df0d2e1d243cc84c30d693a6e1698c4c9d331f0c1a6834b0d4203b474bc0ef14f53a563f58cb69d2706a40854e918aa23a3e0cf8a769b9b0d34169834e9adb035c190833a99e3014c2774a8f8d3e2a3a02cc2110b8e01621cec0190036010a02cc39d0792385c419821107320e7467883e50fda17dc1e4840507da27a46b680591b9935b61cc839d19e20f944198d6d042137de31b8b2299e308442e38cf09b9b385c4d04cf1873a0f241fa8cf106fa36c45074cf1873a0f241fa840507da20cc10887ed19e235b63f685f707920c74330810d06f6015473b893b1bee35b449e89791b9a287a73bc10d0fda17dc1e4858b16d61f2430287370d161a544a581db03aa1edc184830f00fa127467485a90ac2005c0744cf199e2385e1be8db09b9b17146e687d316d6385c7288e86873b08442e3839c9cbf18dc3e94e4d8412)))) (q (q (ReplayFast.packedGroup 6 0x1afc1258ec702120d8a26ec111082a0e24146830905ca1ecc3db835709ba1c3a763c111002200540098033118a0e2445688fb0d2e3b0439f88c90e6e332405249358222004400a8013006623141c488ad11f63d2449d88a1082a1a5c760873f11923b344878e9b120e0e2c4618209087a3ae470d852b0fda116c47b83b5076e0a340ab80a50a8a194428889351dde18d47634ecd8222108447d80150026004448a8749120e3afe3f487dc926b23ec00a801300221a5c46288ad1d821b84088834311a2232c0938eb9126a1b243ea822310e924d63b789349d7323ec00a801300223a9448a493591a2232c3c28a77112e1de447d82091c3614ac0128d970eb2234e1ed80d90681049e3e780150026004447d86e1115a231446888cb004a01645ba8da71b2e1f52019cf690222049c019890f08420d7446987dd022210843f487eb126a16b43f248d39ed20444019890f0842234c1ae835b1d721fa438682471d993ae67b4811100663d2c48748d39ed20444019890f08420d6c1ae811104763b32019c8fb1dfa049c7b480150026004446980330e121c1c75c4e019d36008a469c0150026004445688fb11a6008c37a8efd0e92049c26088d1004a2f7c3e48175118a3a9476d8ec11b5e01a434d8a6391021252469c015002600444568efd024e3da421e8f4911f604443c788d30e0622f434b88c512763b044508737082a0d6c10d824b14c60b6c47b87ed0b161eda62acf290495234e3c78efd024e3da421e8f4902220054009801111a6228420a835b043623147b88a6391f61be4468802504123b6c7528cb304ae205c43182fb05960b243ea48d39dfa23ec7a4893b11bd00ce47d8111005e00540098011006609c475f823f0436008c62688bc862f056c2ff4127824e005400980111ed2044403888d30b8e23dc18b83ed082a107c210815b121e1f5c315862f113a23be2ce85fe862f234c2e380150022004c3b0811100e20d7408485ad03c21f9448a80150026004446d83bf0f96181466c83170bfd236e23484650f5e1fba469c0130022005446281111296181448a8b6b1142105458d81090022004c00a89151296181447d80710f961f1c1df87370e7e0edc464815d0bf21cb23b0ce0102210c5e469807100e601d453180110026005448a88fb077e0ec45c887c90ec22322093cf6911f60444017801500260044019812711b609c411d823f1d7e086c45e8023189a0c5c487835d02123154052412791be23bc0938f4911f61bdc7b482091f0a3e245588f8711fd3e2647d82090e6e004400a801311f623bc12786f702223e1c45e8f8906b6086c61f84c504b13e260888415083a107c21088e7014a08443f68f729f0f23bc08886d50436096402588d71c03172c7004f8591f608246d78e1b0e6e23fc36986d50942086c26682571f0715947c0c2e70f69049e47d80150026004401181271eff1d2448a4f7d891e1a6c35c4f7b919600941908f79863e1fda093c0150026004447d86f71e922314104824f1ed21af455886b7091e124c47f87bf0d3a0ce419e891502e20efc0098011002a231401188fb022223444658073004a0f247528bdf1142203c302841516361fdc4a5835b01ae091c46b8315024e11927bbc1110852109c0524b3181d62cc27bac63f0bf93dce2c187b09ee33bdc47b457b961a15ea766c7e503623b327b7c42b0fb93da60098011002a23144758f691e6a3c7a7b5c3ff15253da600a801100263da446188eb11ee3dac0098011002a23140888f6f06b93dae47b80150022004c7b488c3118a23ac7b58f6f87da24547b6c3d319ad3dae0888011002a004c7b481091186245457fc0130022005446288eb00e601c41f58aff19b22d9257fc3d311ee23ec00a801300222e4466b88c915fe22841da828d014a14443288eef16c92bfe038801107320fd4579815b121e181457f4f698026004400a88c511d6172c7b3cf3512953d2600a8013002223141bf88d70b96004400a801306ca23141bf88d71c02044218bc02f006609c410d88fb02220054009801100460c5c6268f489ecb06440c987d69ec70d642dd4f6187163d7e0808b1a9ebb04042e78b0a9eb710ac3f24f598e6e29fa7abc21b06c53d5612583629ea729fc48a4f5182220d6c1b18101072d3d3e3f48f4a9e9b07543464f4b88421f727a4c421121d3d161698f449e8f07c40f483389e8b0b1c2214f438a5a19b27a0c85110c13cfe2fd87308223044446f4b3587f60c6c1b38b349e7b15d43cf4d6b879e35aa79dc3cf06723ce6150844297eb018c1e8833b089205cc5fa82f89e6f0f440e184449d6718bc597403180e200c401785cb11c704bc75985b48223238c46b811111d600d40188015002600442e585a91e6b3be448a4f338e0a1b52798c28d07793cbe72b804c9e5b21241074f2b8aa21b1a794c2df0e5d3c9e428822e9e4b0a3439a4f23851a10b41de4f2187a6110a783c69b0ffd3b0e01a802f0e123b0a77cc60516c9238e47188f71e0e3be278fc03500623c6a78ec7d7160222aa78dc5c70b513be600a8013002204444758e2796ca2452471c0110026005448a801500260044471811111d60714330831b06ce2344465807300e200941e98ca707d60ce466b8b7f07da0fbc1fb83f911420ed41db8e270c223364548815714ee3c6c6924e27838a170c46888cb004a) (q (ReplayFast.packedGroup 6 0x22ba7d2c3c30f913e8e1ea84429f4315242aa87989f3f144c2fe4f9d80a204822fbc5c70bed3e6e05b80b30c7e1a327ccc0ef0376047a7cbc1bb0cdd3e5615284429f270d8c132835c9f23041c1b14f8f82b20eea7c6c7530f8d3e2e30687c69f13233c053881312263e2410f87fe99770f6c65d83409f13244c05388cf1026203c3ff8855063e09f40f94f878e7e1ada737ce6f0af13e160ac86008ff302d405987f89eff11b420d83e897bb0c6c18e8bdd12c53dee64082489eef0f4c19d4f71870e012c08e4c1186fa30427b4c6b90f7e0cf27b3c4890e593d5618887b29ea71ce43904f51851e1cca7a5c80711812a5e15e8a97120d3d2621687e49cf70b2473d4f3f8f8e1f2c3a783cd101d3cd632a81550bfd3ca630085fd019e16ac2d44f1f8a82062403e4d9b8b2a366a77fc6470ac534d62f985eb032e05a469a4efd9076050277bc58b0ba61a2a777c5c70b653b563828ecd847a1b525c9c75317253b1e1e483d9081e21944074ec39aee19b4337856902da2a4a75cc4230fb93ad64b18019002e006c48b4ea78f963a3e33384449cef1f545808f65059629da713c58b0fda1a52710c02d00561af26eac069116a1d5a6e9c6ad1d55372675a85fe9187255c00c801b002e230a694c31b06ce0d2a68bc76713ad34561798a92802300447534b5580222d521cec011073934360088dd2997b00446e44c8d802237525f1c0111a2d2bfe0088d288137004404d4a99802234522fac0110be90266008809880870044021409d80220272022c0110089252e0088d0c808f004402349478022251a483c0111531240e0088cbc80fb004403e48ff94fe25aa47dc7c30f8e32cc64648f78a7e127a475c62b17b1237e2eb812e91af0e14710476182f6056a093c749156101d6008807482230da45eb40a58a923a3a03ac76f128e22f2039c3ab00e307bc117403587a61f32019c2231b9e1b22018c389082a312a017c011008a010c18d831d122e2f8c450402584060c7c19e40158842004e1c483608023237c0088013002a009448a85bd129618143e38011002a004c01285bd129600cc464891511f61d2448387370062186c0888035005e01d4038891b1cba230c2e288c71dee3b0c2c5870309da39dc25888a11eee14547638eff0e6501c60088015002600942de8f668063044447b85c311ae1d84080838b006100ce47d801500260044039402591f6044400a8013002200cc01288d7071a2314456807112061a6476080738e7e2452038c011002a004c47d81110066009446b88c5071a22b4104838b11d62dcc450812711fe01c41a98f770db6157471340718022005400988fb022200cc01288d7118a0e344568209071623ac5b988a100e601c457f8eb90e6e332476980a502ae0fac1db4eb9802a004c0088f5295ff004400a801311f60444019802511ae23141c688ad04120e2c4758b73114201c403a8aff076e057405085151c4f1cb439b8f5295ff0444019802511ae0e2c039807107d5009601288de921f1d54468c3d50f91009675c8011002a004c0868025122a10f409388ff006629fc47d81110e92241c1cb88cb8e0a2c62012c011002a004c47d8111024e23fc0198f4911a2009448d8389115a1be410488cb06820ce406c87bf0d6e1ae4295880f1ef63df44638efd0e9236a448348cb9e92005400980110066044448d88fb071222b437c820911a20094487833d01b2035c46587bd0d6e1ae429584771522204c42f887f092a012c68f8259058e3dfc17d48cb802a004c008891b122a3d2400a8013002200cc08888fb071222b437c820911a2232c012893b1142105457f86b70d3a1a6c76d8a8c95ff004400a801311f624ec45083bf0e6e1f1439f88c9076e0ed409c828d0e5a13d42f8889d02ae3b52487c3bf002a004c00880330222246c47d8389115a1be4104812711fe234401287bf0f820c7435b86b9114214ac20a8efd0f8a1d2439f83db120e23241db83b5101e04e41468f7b1efa11d446385f11a22227425981570149092e1e7820b0681049e00880150026092c44e812711d6243c47b88c51c4e005400980110c122452125c90f002a004c00881110066092c1c688c3024e3b3447580130022005446288f7122a0f4c66b83ed02222bfc2e481090caa16d2766c12711d6004c0088015022200cc12588c5121e23dc1c688c3122a0f4c66b83ed0d7e2bfc05081090caa36c625f85ba921f00540098011118a049c4758f1f002a004c0088f3491cf0bbc10382568497049c01981110496239c47b8f5d072d239e3308127006604441cb81010061092e09388eb0496239c48783c111bd243e00a8013002222b412588e71e92237c6d888fa8497044412583ed0856243c088812700660e5c70687d698fb0f5c26ec60f0f95092e00880710d7e3b1c0ae81270d7e004c7a88c7d0495049e47d86970d7e00cc7a4811100e20054009801107160e2446288c3115a3b0476684dd113a049c45084151d8e05741db8915077e1f2c3028f1f19b13b1e0888013013e04247aa4127921e37dc00a8013002222b44628059024e24d631c87d689bb3bf4008801500263d240198111118a0e2445688fb0d2e3b04766890f0e6e1afc74d893b0e7e241c45088c9082a24d4763828d09ba3cfc1de4ec78222004400a8013006623141c488ad11f63d2449d88a1082a) (ReplayFast.packedGroup 6 0x2a425f7c6f70bee25dc05388cf0ce6394c264881304161ae25eec5f712ee071422283d313152f2e2fb897707da10ac6ed896697770d941c3838512b625ac2108c4a9757086c55c4b998de22eaa5c6c0eb158501ce0398b5f8dee25bc3708e6312fd01ce04b8095012635fc7e280a7119e2eec4ab837f00e6256c1048b5f0f7a1f0476086b906720cf4155852b08ee036403488171102218c4c584950e92012c7398d1e96bf2d7c4bf8097012a024c6bf807312b608242fb89771226029c467898b19663a9476d8e9f10262e343df83211d821ffc3a48f7d130e2fbc4b74b8d919e029c04b8095012635fc2fb89771776255c1bf898b1d4a32cc039895b1db6204c74f820912260cf43e180d71e0d2d7e4c58b5f012e02540498d7f00e6256c5e882091c3614ac34b8bbb12ae17dc4bb85c31226029c4678cb31d4a3a6c74f87c3101e01a419087f7112a11cc7be86c70f06365c2bc81bb0c6a19ca5afc097012a024c6bf807312b62f441048e1b0a562eec4ab837f0d2e00cc2fb87cf1c161f0423b8339067a0aac06c80d71f121cfc4c54073812e02540498d7f0bee25dc7e2896b1226029c4678b8d19522f2c039898b1aba3f4440d40739f8a25ac2fb8977171a2f2c5dd8957012e02540498d7f06fe2dd4654831d049e244c053897f16be258c2028bf715060d34584862f195a29dc40f883710a206540394b5f9f8a25ac2fb8977171a2f2c6548097012a024c6bf831d1776255c1bf8913016a02c4053806d119e0e245af8b990e0e1c140fe821712de261c19e8f7d03ce39f406b8a78979717dc4bb80b5016218cc5918bf70fa625fc4b1877516be1c144c34b8d812e02540498d7f1776255c2fb89770b863f144b580b50166029c4678967131632cc7528bcb011a023c3198b01161e372c59187d307da18444bf8775102e261c43b8705081e30343e483bf15c2119436a896f043638e40898b8c9797025c04a80931afe17dc4bb8bbb12ae170c1bf898b1d4a32cc1278fc512d6244c05388cf17ba3ee43a98069102e2a4444a88531db2258c1c484151796312c1df897f1ba63f4453b81bb0c6a19cc3eb85791fa7387426484c70d721b2c101822c9fa31e143ea82d31f693b661bf8913014e3b627dcc5f712ee32cc1bf8913014e233c3e487c7077e18445e58a9112c63b6618d8f171db12f7604b8095012635fc2fb897706fe262c7528cb31f8a25ac3e78913016a02cc05388cf0f1e1d245ef87ef0f9218441df8a91179611ac4b18bdd1e2e331453b4d1d84160a8c19c4bcb816a02cc1c4841508c92eee2e58fb9021a025c04a80931afe17dc4bb8fc512d6244c05980b1014e233c33b8bc11776258c18d8bcb071e256c1048111067a03540b885a9025e1234075898b0d7a37341a68ea50f8a103468e4fb9812e02540498d7f1f8a25ac2fb8977016602c42de85bf0cee25bc5e08bbb12c60c6c5e5838f12b6082419e80d50b5212344c586bd1c361d244bf8da9130d2f2e05a80b3016204d409b80eb1f722f2c1a64ea387963a8a7e7c01f01d13f260808fc89f9b0a9415584489f9714b429386749f931a5c05980b1014e025404988cf012e04bc09a80d5071a35fc125895b04123b0470d83410a560f441e98d949f8f0a8c17c4fc58bee10f43e780950126025c4c587f31afe29fc5408fc396c2261a702c6331c093f0631a8fbf87fe1f5a7dec17515213ed634b86c89f6718245b44faf8e9a203a7d4c7f30f6d3e6e13a827303ea085a44dc09300d6226c00e828f02b5226e04a806d113605641484c21891212fa5f2c1e90d6d2efe2e585b4977b1ddc3cf45f79f5e25bc2e98c21016602dc3468fa9131e25ec31585f7177e261c3f6896b177a12842d884b512fe30fc10d8b2f0fae2e0c4b14bbd8bee2efc4c38faf12de174c61080b7012e3e6c4bd898b016201bc2768ce709e2123428a86dd17ca1e8c5de86b4977f3ebc4b785d3184202cc05b868d1f52025c4c78f9b12f6262c31580b100da01bc3c78e9b0eca25fc25a8ce70fa614545df4faf9f5e3ecc4c74faf9f6a259c7d78c21016e02cc2e3868d0c562caa7ddc16f08893ece2fb87e71f653ee606a833b12bd3ede2ef87209f6b3ed44c18faf1316025404980971afe2de44bd4fb593163ebc7da873714fe257a7dac5f71f661f9c4c78faf087a1cb42e38c21016e02cc049806d00d6025c037868d1f3618ac28a87d7003e0fac1f6815d076d3ece7d989869f53171c7d44fb393163ebc04a8093012e35fc540897a9f5f17dc610898b122602dc05980b1014e025404988cf012e25ac3f587ed131e261c7d785bd0b8a1a347cd89570c5625cc72e89630fa61f5c66287751f653ebe4c585f712d61fac4c787ed130e308448980b70166029c04a8093119e025c2e3868d1f3618ac4b987d30fae1dd43bb8faf1f67103453b8d7f12f60ca45ef8fb18c1e18345484faf8bee25ac3f5898f0fda261c0598c21016e171c346862b0fa61dbc4bf87d707da1ddc3ba8093012a025c7cd89730162258c72e89571f5e3e9c4ad8387009638727d7c98b0bee25ac3f5898f0fda261c48980a7119e206c7d78913014e21d27d7c3a71d0e3cfa7d6ccc506522a4a68ac36f06a10bb61768d149f571d44179879a9f5302dc05986770c921a32662c77719893e9e1c48c4a965b0ff4589438180960e0459648af80d2))) (q (ReplayFast.packedGroup 6 0x260e3a98755002a029c4678cbb06720d044028321105a036a4afc073131e01ac4c387e912d60de400a89570bee25dc2de85bf12de1c246d4895b12fe08240888fc912c523fe147872e8b833034037c7c900e6263c03587e912d60f4c4af406d98be11ba035c98b00de025404980971afe23fc039898f012e02540498d7f16ce262c00a895700d60e3c2e0895a80d702d4059806d00d63dfc23745c180de01cc4c7893b0b821f2214cc23706b502de1f78b9e80df1d247e14015802a25fc34b8073131e01bc4c3898b053202dc3f486e10d6e1cdc39f89830e5a257c4b583850bee25dc4c58095012601b4035809707d60f4c088896316ca2acc5e5860912ce1f944b989138bf60eda05bcb611a9202da468c60917650a664c5806f130e01cc4c785f712ee029c04a8093119e025c6bf837f0412082c65982990ea62d8454887e910be25ac0e283d31137111422482c905f10a6614c89868ff31fa420d87dc85333b8c3e48967077e0f4c4b587e90ff108c63708ab0816f02dc05a87b880df00544bf869713161d2436f86b5024e17dc4bb878f1226029c04a8093012e35fc2e1806f17a2082c3fa843d196608c414c8e0f0ae614a43b987710cea1e840dd8c5080df00544bf85f712ee262c36f86970e921ad409380950126025c6bf8ea50406226c01a86110532123c037489b8bee25dc04b8095012635fc4c5801512fe1b7c659874917a23a9434b86b500e6263c4b58231053214a459087cd0b83259c1df87f8853317dc4bb898b002a25fc36f8cb31d4a1a5c3a486b5014e233c034888105321b1c23984948533262c3a4801512fe2f442fb89770b861b7c1bf8cb3119e029c7528a91101601440348881101e213409382030d2e1ad448987730ee2206c0dd8495023e11cc077822d0d9508c63a485f712ee1b7c34b80a7119e2e4c2ba8b9b15221e6442f877305ed01be2fb89771226029c467837707a635b46598a8c802b00544b780950126025c037898304622ae411f895b0df235fc1048699016e02d46fe86b7130e1cdc38187b4846300544b7823112c60dcc14c895e80df00544b784b500dd0a665c680b186360d3a037c0b1131601cc4c7809500da025c03786d31a221b6c383898712861d943a485150e5e226c6ee81f904921f241df8b16816302dc05884af0b92339a00ac5f712ee0a644c385750b8201cc4c788d1002a260c21e84c105322eac388824f130e262c3a485f712ee15d437b8b870f32124c3b68bf50f410056260829917561c444c3898b0e9217dc4bb85750dee01cc4c7801512c61e643d082cb1715005611f8421002a1b6c2d887e497171c4c14c89870e9217dc4bb85750dee08c435f807306e62e2c2fb89770b82134c2a98f9917b92e2e1b987130bee25dc2ba85c10d7e2fbc5c54bab8532261c4c5874900da01bc3b285f712ee15d437b85c10cee01cc4c780970f321e8416586d30942134c266804b09262eac21e8bf51aba260a5fac5f712ee029c4678b9916d20a8430987fc975717dc4bb85c10532261c2ba8073131e23464b587f5038a19cc31587da85331bdc1188073131e043405a80b117561fa44b5898b070a0a644ad8705163230344b188d117ea07f41c9827497eb244c05388cf0d7a1adc7be87c909261efc34e83d7069e203c07687f685331bdc5d58073131e1fa44b5838504620a625ddc82d01b92eae37b8231016e02d43dc870512b60e1c14cc04b04b208244af4231843608c436e86d4846308c44b183730bee25dc5d5896f0b82086c36d86d509422eec382895b043a088402584d309a215a42b7848f17ea0a6408f4bf59226029c46780ef01da29e214cc5f712ee170402580731226029c46781c50376070453b809115221fec43b820701da0c9c68f811d069a0a8c14c80bd075210425ddc21b0db6128436a823112c60dcc2fb8977175625bc2e086bf014e233c4c385750e22093c26684931776260c39c8b990f321e845f282a105aa08bc427884d108e2a4442e8923041a07045fa82f69777086c039898f0db619dc04b806f17761cdc6aec72d0e5e122428a8653113617fa5ddcbab12de17dc4bb85c1130e15d410d86db094208c44b18373099a124c24786d50e22093c35f8913014e233c3cc87a105aa2eec0e08be5045e213c54887fb054635b44af4be58d3a2f925eec913014e2f725ddc0730d7e17dc4bb8bab12de17041188963130e15d410d898f0db612841b984d30e261e6416a8bef099a124c5dd896b014e233c3398675023618ac7d081730fca1e3420d88b91316259c7208a9097df17dc4bb8913014e03bc08986731f422f767a5878c97771e844c787130d7e17dc4bb80a7119e071417986730cea18ac7d087e50f1a0fb445c8fbd088921ce39c8798846308c404b8095012621cc4b5821b00e6263c210835b1afe093c5dd8bab17ba259c5f7845b0fb92fbe039898f0ff21fa438886d497bb24ec4c54873975625bc118804b049e01cc4c78bbb0bee25dc2e0821b021a10f40e2811f01d60e5c1af423192b6086c039898f046225ac209c42116b508c604b8095012635fc039898f17762eac4b786f7068617dc4bb85c104361afc48980a7119e07145e5836301d6046c08f8b8501ae2f741698231109e214c42688511bca21744398bef033e104c04883c116e615542a8854908922dfc26682f91c1e) (q (ReplayFast.packedGroup 6 0x184431a8a929c670b8417989dd07da2af44eb872f13a61b8400a873705e627741f68abd13ae274c4ed86970d6a3a6c3e3848d0fae276430285a90c56162c481817f0d1933360d785b4967b040459e4c218ef2275a590c70918412a3607180fb026129b61b989c692a706ac2ff49238fda3d52179c2f30cb60bcc0d98fc91afe272c170842d1392248c4eb872f0e6e3e944ed492393b60bcc0d98d7f085a27247e489cb07862e444e942f393b6248c4ec82f3085610844e489cb12a63e92179c92313b2276c1f6895d11ba24844e38ccd13aa29b45908a8d1392106c4e582f313a61a5c3a481270d6a3f6c71985291026212477e834b0d960c9419384730ffd3bf6112822904192a365908ccd138e1f6c49189d913b60fb44ae88dd1b8e272c3f58425084627445468d7e964333344e387db1246276c53387eb084a106c21189d11afe2724546c8dd12ba276471b83e70a8a29b44ea89d316421a5c3a486110c122a3435a8f0113ae345c5c64ccd938e1f6c49189d913b60fb47eb87eb084a106c21189d11afe27247de8e2f1dfa0e9c666837106e6264c7978fdd8b9616ca797c4a1096627342ba895d11ba3f7479784d2999b33345844fd7938e248c4ec89db07da257446e89cb14ce371c4e4842f085a35fc25e8fd69fbb3f644e942f387aa0bcc2214fdb87ae3eec3e64fd98ae2124c2664fd78db6086c61183509dfb1b7437d86d309662732768c1dd0d25371e1e1832315e63e941d38b09074a0e8c29681690e76203c7a281ef1b8d248e4ed83ed0fb61f9c3f489d11396248c21784331da1248e4ed87db0fce1fa477e89231afd3ef64e885bd0b8616fc2da89930b66273407f84b11afd3bf64e589d107da10c42168ed1938e272419183c315e60e94302860902723ef2491c9230dba3b4425889cd0dd62d644ea4ed18dba1b4c649c9d50dc2274a491c92313a52e3e2f885eb03323b42491c7db0fd2272c3f389d113b6248c4e3842b13920f0c5798b9113ae2a363028609150e273a491c54501461f6c3f489cb0fce27443c787cf07da0d0c533843512461afc54689d7171e0d2c10d86db0daa15746764b8f8f822e3a546c95d11ba1a6439f8b691722316430286110c260f544e785fd152213d445c8aa90e4e0b443c549238fb61fa453389cb0fce27441f6895d11ba24844ea89230f820d2c1a6822901d6031464989d717fa2da45c8852908ee184c1ea8a8c9927005455f87370e5e1cb41d98287051e141c287807d118a0394069492393aa1a5c3ed87e913961f9c4e8895d11ba248449189d70f862e3e00a839912ba23741938abf0e6e1d4c3aa872f0e5a0a1c27a85110a0e01f44e781610c1217c440285eb03323bf255fcc590f8e324c4e749238d2e1cfc5fe8abf16d22e442948325064e184c1ea8817101e212c3fb892308e62e3a7eac4a10db51eee38487ba9f9310942118d7e9f8b33d44eb4fc3820a02627dec5ff139d3ee62ab8e2481ef03dc04c4f9983aa1a3a7c4ce9b13b13dfe15683129ef7005433f81db12061eda7a9c23b16b5031e06381409e9715844b74f07901e215413c4ee1802a144c285815102b201f454b809a9db31f5c3e985eb05ae153c4444ec7848607ea67dc69919f53a4e4e48323138d3a4629985169ce727f410489b09cb306bc21a4e558c0617f40be815a9c83280c3a489fc9c4703440ad436d86da0fbc7114e338f8e377c705c7491bfb274c5b28a0e9bbf27645b28a14873b005400b839c9bbb1a5c6ee4bd58d2e2f5268bc9d91a2e27526eec6c70dc61b7c4e04d938aae14bc2c84d9181fe16d26bec23b06b535ae0f181e502fe014c0994d63802a0a344834d5d850e35260c283ea9a3f10c43ee4cfd8cb632f625885b29977005400c801b002e245263bc7370e5a338a628c05304e930860298272982f04242da496b802a25aa606c0150cba34bc00c80171d6a0114021836297af0f4c5eb48b3849e22ca419c7cf10652ff63898cfc824f1b7c0934bf58e862ff25f7c01502f201f25eec0af1cb12f5e1ed8ec680b3093c02c48b38f9e22ca5e5c6ed1789058e3e78162977b00f46be4bab815639525cfc8fd1b212e3634c8f5297170dd46b549278dc6249a5c0c7011a3d2d9e3718e32814b02bc0524b61807e3a425afc3891dc12d1e23a8d6296230b7c6ee498f8aba30824c5c0d11d25261e277855909e5260e00a8019002e006c45e497f802a006400b801b123525ee5a38977802a005c00d8019128d25be00a8b1092d7006465e4015802a25ea4b3cc1706b5258e2028b0892bf0f4c4adc36717ad255e1128d28929f06f45c048cf8ca617f233bcf651d8517de31785c18c1219b205ac32101b502ce06b833c814f39ec5de40978f8a0cea04acc1d0bf9024e37f8d9280e72a44052406f8c662c8a035c2a70546095a00acb5f00d600544ab85f7012a024c04b898b00de1e3c3a487f51afe01cc1b28451071e0e2c22d895b12c6082449d831b12ce2f447bd897f0cee36bc19e894f091a03542d4407380d617dc037878f0fea262c3a48073131e02d405980a7083631da053c097012a024c6bf806f13161d24771896680df262c04a8093012e35fc4c385c100de01cc4c7806b0fd225ac1bc83d30e7e257c4c1820912b61c244b786b316be1d4c3aa80150bee25dc05388cf0f9632cc40b8a9110c6202c44d804d1bbd) (ReplayFast.packedGroup 6 0x421635c8bfd13ae08244df507fa0fe157c7a886dd091a4214797908aa0ff008483f85fca11b1cfc76050899a66422452c8abd14a542263ea9089210e00ac5fe8981128a284c72289d6a11733fc530508998561f5435c9087948e1de452250858042195c542907f8a0a157483f5083a1062772840d08114c12f364de8bcd1489420e4e28bcd14993ea61898fa8a10327145268d071d822772615cc2b148e1a7c522507f893e13942d9507d94ae27045248e4d13b141ee34c86b8a0f30c6c54d507794ba29645c38a4aa0eb0d941b4835f1d693a662928e149b573a643e1840b1b55380670088b0a0e701e403d83e888071b847da44018802100c53b5071837619bc0ce811ea0df088c836c77d0d9140de00c90369be31fb46f8506b8e921ada834c30520cf1074236506586221c1413941e188ce11ac1c581e0a0c7372460e86009693162c5a450618b6616d425e80ff0739417e3a48fa49a8f04ec6a34d73870635ca82dc65d20b541765c48ac30cba196c1ce505b8cb625aa82cc60916c9415e07c839699e726a452e8cf3148141560258494848b091432d90550fb238ec6064f91802e091c7c85055848a196c32e87dd086225da122c245003a40d43f28431086640a2122c7e5086210cc122902912ee0274697905386b21b6a1b0c10107160d82828c5c91979413e431889aa09b07141e98a811135412e11d83629a5f006c25b8d2ea0931cec53f5047847e2b02822c4bb008d410e1b18f911b6e010a820c3d3088940fe25e8427085225da81ec109083e0d8a819c4bd083e1074819503b87122ce281cc415076d339e5c485c90ab6339a81bc0170036233279ccf3905de097281ac1070b7540ce00c9028a0631ee43d882b9062540be4248812a05b1fa43f0502b8a261cb2814c4bb097a005c0234245848a332c00c50278302077a812c73b0f35408e03c817f0b1e1a32604c387181140863fa87daa03f339409a4d2f9a5e16ea344c133025a05dc0f186890fb53b1e3228ec6a03b0b6c18a4f198f023c6280dc38b1635406621287dc9e431ebc3d182c09cef17fc2fe81510a1601f2722c3d31e42111453f8b65054a39dc0b78e44a02f24cc58850158dfa1e62809c6271205404617a8e609f630f0c1fa8af31f4a1114221860d0c1e3e545488e769d0f39f47d88e871e7f1dd472f4e8788120e9c743881b1e7d3ec673e83a70fae2c0431c881b14ee3ec479f500f8c1e2a4a6e3c3ef1b8d0a2e1458018a01b1eb4347500b87c60f8403e5009882a0d6a803c7d5160222227cac2ab1f293ce61538f38a00b0dac192821d1d9d400e80189bb0dda2912801c6e10df226f254bca4b0df2270a00ac015152d3c7e00a8f1e802300540084b55802a2d52686c0151a19323600a8c8c97c700545f14aff802a2bfa54cc0151531006600a8018802f005400b401b802a006a697c0151a5d241e00a8906920700544814055802a015202bc01500ad01f600a807ca0030aac77d4fff802a0ed41db828702a201f27fec339067a1ae40b8852b10253fee370820b15620aac19c4ff98d2e1b8435a4bb9871a2ee27fbc0150c46188403e4f878d323e1a7fac2bb042d3fce32487e49fe30e346b74fef86ee35b265bc7e7196d3fb63fd8a91063e2e2a7f5ca5f07f628527f4c6ef0f7e0d3a6e3c36f1b8d3f9e34786930a72163a7f2c829107d384e00a801b1c253f8e3018ac90bfa3f860be8e22998706cc6614fdf894a15a42694fdb802a1894313807c9faf18843004fc9802a006400b801b11411bbe11286ee9f7b157424485149dff008428782929d8f0054285807d0c3e052c2ff4ac18e0e2b02711c1a91c451e9e34787a70d19344625e85831dfd2afe57282f313ba0fb455f89d7157a275425e82f313ba0fb44ed87d5157e275c3b489d9157a27543eb8ae50a8a257446e89211a221b4c4e686dd114a274a55fc9db05e62774763873707da1f5c3158ae5157e27444ed82f313ba3b1c39b87c70c0a0fb43eb862b15ca02842e385b50b6632f425b855911ee1a2c34685a908ae048c0bf81de9d8f0bcc4ee83ed0fae18ac5728ec713ae1cb4288855d139e18bc77789d09d8f0bcc4ee83ed0fae18ac5728abd13aa3b1c4e7862f13a23b8625e8eee9d8f0bcc4ee83ed13b61f543b489d9157a27543eb862b15ca15144ae88dd1242274c5b486050bfa157468886d3139a1b744524ccd8e76275a4a9c1b312a52b9666689cd05e627741f6895d11ba24844e989db0dee1f5458087d70c5622944eb8ae51afe0b8439787350e6e14d43e487c71f7a274476385db0a2a12247774ec785e627741f68b010fae248446e895d0dee1f5445289d705c21cbc39a87370f921f1c7de860502ea0b0c31589cf0bfe144c770813913920f2c70a8b9309261efc34d86970d3a1af41d589d503fa09ec763885b118a02e44014fbd8c0a05d4161862b12ba2374490862f0c6a18444e78a770bfe3b8454883cb13912b9617989dd07da1f5c31581af03562b944e8862f139e23bc2da4ae5835e0bcc4ee83ed15c9229634c8b910e7e2da43c086b7172605d415388051522229453b86350c721852797c3ed16093bf60a883ba9c670a1c3974ccd8b9238cc6bf81b3199938ce17989dd07da257446e892105860b8c1708ab913aa2af471989d713a21cbc39b89d30dc22ac44ed87c90f8e2c043eb8175054e))))) (q (q (q (ReplayFast.packedGroup 6 0x233a67dc1d51c4d233e88b88cf19f61234396850b1cb643ac2d084e30e0644648598210a24b0f241d450b38fda389c63390b2a2470a2c39751178b46445a88dc2850e65445e67d911721d614c43965117919e33ec04a90d909c61c0c88d85a71f5324ac285809f224217fc0d8864501a6445c7d451218296055488b807ca2371cb439785110a160a2c2d38c5507ca415c725911b01360b6414087b700fa1fcc0a785ff0d02062a82bc36306b6415c021511f8422446288ed11b1975440e2fe91030c01446e00b8e131f9235fc45890df1c2d44664fe89b121a6386c4ff51179b7a0262749c3ef13e130ce6198e92a20706b484d50fda1fa423a344c6890fa533ee881863f19f5442e18490a0a203091c1b14cfba206233c04a86dd19f61c0c384862b220230ac84e8c210fa54406246908a99f718ac24686dd1cb6127c84580791fae388c0d691010e0a194487b904b19f543f63e990fd220a1de45fe8a5299f7442c67d87d6a22b27dc2df89faa227422c888d08f19f6443e502840513e133ee884840519f5443627284e30d15442e5028a5314b227c43bc8a8299f733ec4fe5109a21227a267dccfb140144264f68d2319e9441e2e38b0aa20b27f41fa8a0ea207424429e51018dba431a29ece5b093e14f42fe50ff940a0fd450b50fd94020fd450950fb8412276a87cc3090f6d43de00b815a9c9728144e189f1142e0dc41f78e4a919f233c87ac4e509b243a2467ce5b093e14f446750f3841241ea86ed0dd0f962da461d50f1a1e21dbc3b48a4ea1e329443bc8a568ac719042b150ef93d20da44e950ed850e1cca04ac5a301292fae5268a5f17d62982875c709093d2ca60d98b28a1ab006486a50e98ca616ca873c767175d43961b88a9a960b007c2898b04a1c3187c03e50a9a1c242a43e350e38ca20062870cb6b13b22d8c4eb4ed18fd63b427b6ce410f8d235e46b8ddb940a290450b89db1bb626a246bc8d713f627d44cb8f6d1391235e46b90df87920f0c4e54e4b940a27c45298e4b138543764fe8af3141d432685587c720ed431e1088a0113fa28148698f8691af1f2c5208a1711ae26a2594c0a1035630743014b058c0610de0be81ab02b5025686e8953086e431c86490b5012a2ca41f690d909322c1286ec653218f025421b8d139c6639da668c047159132fe02185b8889f334400b4437a1922ca404a8953197e168455f8437218e344c00b4437887610dc2fe851112de3f241ce903706be0e242278162a18f18ac5948095197e0fb486c8499218d436672d872c997f4324594809512a60fb45438fc90036005c65d8abf005e0f2465f50c9a1460252582cb051199431e3eb88cc86a72a7c1a985fca16b005c2af8f849bd342d450244519bd22772227c451089d42d64e188b313b542a6500873b14052ede18e8bb686ab04bc1aa8136a1330844503509594262af45084145814610d204ac0951652418c0ac83530bfa254c1f6848d21321b742168a85003605121a9cc1d090e027204ac95316520fb41a990c9218e425421d8095091a42a284ad0b52129434e73989c8a12b436486985fd183a155c84a50db8b8e432a86cc41d12a6436486584e50e15436624684e70bfa396c3838210a19b08442734c2198422752863c95306a64334863843aa1af0da419d50cf93e60da44ee50cda19e43241a9895307da1074866862b0c821f5c81b50cda192433c3f68ef72199433e1a983ed091a426486750d58ca2434600d80171295433e24686dd2116433c61590d0a1a7139486650d1957e17f484e87091cb5433e38190cd9cb617f2865c5b50b660e7408384b7008d43264a98353086e431e04a90b58c5642d233dc6790cf61eda04ac0a3012943161df90bca1631cfc7264aa394b21a263bc8a5286a7194c1a944e7940227f45c38a02889b138c29b858c86a7418c0d58b29091a1b742fe8c1d0a62121c2ab80a30aba127c04e829509ca139c068814f00fa1f6c8628353086a115422682c103fa08543838c2b21622a8a1a9c1ab21361084849868d03be1a241a9838d0db61c32862c7af0e121fa410a83e50581430e328801aa18308541605083949a296c34c9082a17f005c0114a6b919222c45c38022828b32ec46481451161299e5338a6aa15318ac85450998c56426284dc0cf21352a8e5258a591546297285ecce30f9142ee50289db142e42e649b89c29b9314dc3db4b299b92254c00c90a3165142de50783d313a52ca65948dc9183a17f43158953003210b485ac3ed091a4262594cdc912a600648518b28a14b0bd45074b29813e0b8c17081fb03fa00746e48c1d1caa2ca41f6848d0dba18ac85250b383b601f2855cce32156292a858cce30d7a427e3e489fd0792274a594d0a31b92427c16e82e105c6027c010801d07da123436e8c1d20c617f409c815b0fb201e424f84d909c634643db8ae5185607ec61981fd0d722ca452550af851207ea856c42d085e0062855ca590e722972854c7d7214f293452d8b8714bd42963eb8a4d20f6296a851c2e10e5d42863f687b6a13f10cc21880189b93372427284d90ca216ca84ec163140a26c44fe908d1401426e0bc815aa0ff08445024dc9814241fc010801d093e01e40ad8dc8a1331b748474b2999c62ca435a89fca12f0c7459450958d16115c346509388424082848c4e509b216ca847c7d72115) (q (ReplayFast.packedGroup 6 0x6c1898912860722b43828283090e18044958151012a0c0c328801b08c601ec29b90f907d5118e4568283090e24ac36e860102a21cb438280950606194400d83b1077e18ac246807d20160adc1728247211e422c8cc907b21f6292a181c021042a0c0c24d807c86072a14181846305812a1600d8913055a0ed2456c283090e1cb424686dd115a1c24841862b211122b64568283090e24ac38786510036113418387b69227156c3db48ad8506121c495872d0c56123436e8641003622b43849089210522b614184870e5a18040a88095091a1b74387830708c60ed42fd8531214214dc80545fb860e169e11d82e48a632f3484787d3233a1de4271ca13165e27b2231c27f1b9201f2141c2830b4e118c04a8a8509c6244c2468f850a6217ec6d68bcf2299138e23182831226138c87585311f09138e489809508c60a0c54285fb0b4e1c3c27188ac8bf73d442fd919a915b12347c2853120c63e142fd83bd050e0a3403e83e3030a22b47d490b492272a141418463012a244a831cbcf115936b67c285fb233618ac1de8287051a01f40c290631b5a42d2831c8bd00462f1c466491392261cb27c2c6010e670ec43994dad8362034a5e7c65902b23c8c85a4a858506344c23148ad918a22c445e8bcf11590d4e02380430b750a0e23182831b5a24ac1a98095150a0ed414490e2950b418c54290eb00f6118c1418dad0c0205444958353012a0ec41f583110ca2006411a82e4979b293452d8bfd14c12a1654282830b4e1b7461590810c5612348444283a0c6169c542846306a630ac04a848d0dba14f47c2870905060ed415d83e1210242245e6821b234542266159195210a43ec35c4bcd9856420484487d10d922f344ea50638b4e2a142318353012a123488b9062950b0d4c231809522c6055c87990f50e12396c5428019051208d418382e4a1eb169c87a870ea26b1fa487c50f38b4e4502831c48d226a3e162fe85ff0a62054403e4a6b93da0fec50943538b4e118c1a9862b1b5a3e1445e88c90ca62fe446645a788c602545358cc91da6418c2d3828f0032055c1de50638e0643622d3ca6b226e29ac83184631da6123436e91a10c5643cc0ac90b50362169c06951a1953e4682879c023119a01d43e95063812a2bb2535c46314d61c0c29e8e5b12561b743828f8520c6127c03d8219234d431652389d7137e27b41048110a0c712348794a6b88c60254246906302ae056453591a90e0e14f411c90772356006414490c5076946ae2b086daa353418c0a8848d0e22127403e913585060ed41df913494d7123453551a78ca2469685782430031468e14181faa1e7231445888ad21e6232287dd0fb1385468646288b1122a008c45687491b5d393652589c313b6393452c519f94ba1da45304feb9fd627ba8ceca1107f627aa8cdc28f077941ee8479199149641ec52c5199a2121f241fd9197941e1cfc5095195a10e1f4a8a6c09b013a02648a651939fa22a4a857d0af0031024e0498a46a323026c04e80991c01463e74d89fca31b091c1ad518b935a2f144e35103a206418c60e80a12135462652289bd142224dc4ea518796ca27d28c2c7cb228f437c8a389c8a30730044e5518185a615440cf88aa824b0d6c0928362a2ff05bc224517d93fe3b8c4ea517b93ea29fc4e45179940620cc4ec5177940220cc4eb517581a2010a666cccd13b137666ec8a06a2e727fc1fa8a1091b70fec4fa426991b609a4235430186020b026afc32306e2357a8b8c28b03f545be0218045002545b64ee8379143145ae1bc8e44a2d3191489085fea2cf144432085fca2cb19147a651638bfe180432b8c1ca2c30e8c8afc1970285457602b839304d5456e3cf82a50f3145661d483a5059e09ea8abc14b00f9454e00b814f09b1451e1e989f484c7098c23244e58e5e139403b814f01360a428a1cd3f12e94296233846b071e318a7c8d02f0419346685289ba928f25dc68c8946819b03340214df386d20dfc4ca48cf93fa2a0c4f444e5a1ee136689d807c88c7451c32a88cf08c63e4489b870b09b213948a391430b6e18ac24686dd22a6041c6f98beb22aa1dbc4f78bf7140545564ff8bf713d5454e46784631f2244dc8a391430ca2452c700c0171c0137ce3e98beb949a37cc5f54e019976260c00c8e01206d4546140809b046a07ea8a7c9ef21ae27628a6c0172291452e891809aa29332ec4c180191162008c3a48ff8a28f233c2318f91226e4244385514591be04cc1c781e2a287233c2318f91226e450687a870aa27f0a140fd513d94062dac4ec513b85021cba89cc155013144de38390d89f23118c46787110e1a139426c8cc90b662b0c32a839d0e5e1b6c1408b1088c7233c04a85a308c6123457691390b461b748319137035a123436e849f0e16422c03c8d010c561b743288f91222144e624686dd0a7a44de3838c2b21d342ac83b86b5213d433611e86da88c7233c38884d909ca1c3404a848d0dba43a483184630c5606b4866864109ce4436727897688c71c4427184d909ca1c3424685fd219a3074886868d0142028c36d87f103b6118c711815b06ba00741245135a1561f2483b51339a0a422a898c63f0b6544be4f48e9b13dd44b674d8a14a257437c3e45129860a119a893cee313a1445e31590a71a0b43c43e944e7a116341427350b393ea0fec4ef48cf8b46) (ReplayFast.packedGroup 6 0x2b2c3878dad226f1a2431591371f3e2a7c73b8dbd118a391448a51379c663fda876d0ed1fed06862e9861b15ae3bdc18091671f3e1e8c3f681770342025489b81df224616a407180469c27005c70951cd8d2e3b041c183391716386c1e8852b1b29151e2a386c6a1db0a1c87685f90775472e3db872f05b20adc18951c989022d9c7178b231aa21f5a8e3ce2f1aa147164488578a387402c6434e9392063a4a8e0c309082e3dec23551bf838a170c7e586750a463fe26e7cdcf0faa0b24169825697d32fa434851b38eb602548d94ecb91223b2a8dec5790ce946ee319863514ee2a448dcc61307ae1f2a8dbc2230f0a3ed28dac52d0d6946ce3ad850b0c3a150a7ddc3d71f761f2a240c75309023fe28d8c03f007a1b2a8d7c95d06fa39e28d6c50b0a853e8e1778fa2a3531f441fe819f0d8e15444554f8d8c223e328d3c0691522225453b857923473d943394bc98dba12345e48094a3432a442bc8613038619c26d6c7d11b594676402886b101e1f4c3eb877f1e3235441ff83dca33315347804dbf9f0e2ff45b48b9117423f4455e82a70a5205d474e447b9b7e11ec254850110de220a8c1c55108fa12a2899c7ed169307745a45085834205dc0ef4aa7859a1ca2344c6dd0d1210f4553894d1312294c5258a5913862a8c4ed87d30806088c112913317412a9e344843d18561c3c36e8aa7148e293c4eb9085137d458e30d8ef6a11b21f424a508584120df40198ec10ea61d5439b8901128a260421e84c10f1e36b43c1908d147a32cc6cb881700d2204c7b2863510c6225440682fb0af2097433985c3009d36b63e991630d8d2a9e6158dad154e0d0c61584c10bb61de48c190851f0e2b2c5b48b91155214a41538175168e21ec44083e700d2020c78051838ef225e449e89bb13a61f4c5d0906f22672af42a8819f00b221d2846c7ed0b16173431f8c6720c61a2a6cbc7831b2d36b64de89d5211a2912553caa7137a27545228c3b84123e1a553cc2b0ef21f4c315908913762f144f4468998561b742ed8dad187626245298a4b14b243fc50b89c30d122a8c4ed8b97174243ec1cc83fd17ea3b042a88b610d721d0442b886f08e60b342808aa698771b746998c2b0e1e44cc5238a1313ae26fc61d908507a60824302848d0682035478951338dba1c3c8998779174245de3e99163894218ac8a0c5c90b6542265b49089155144de56b858b0ba6186c77b83010f4606840bb809503be13b409485a8a26727545088b791489447e4ff87791401445e8c189c881f303e402144e18b7613842da51139992448a888c17d0c0543f617b879ea1f327341b489e2a1eb012c4d550e3833a438a879c3c9063a0e8a875c37d070e264a871c193023d43868059038a18f402c300872b07750ace1f082b30769430e7fb85fe9a1310bc215842d002e3422668c39d19a134261f6842d085e3ad44c18e131a1235fa85ac6570fb542563f387daa11f29645ed8a5ca113181427a85fca107056454f82b11fed41ee0ab8011856200441db5079895a122a831c61d21c140364c785ba9b63006c1ce8db08a6318147fb87cb0cde0a5c298444d882e1132733c3d91ccd3f161ec87ca8cef1f5c3e982d70c0a3fdc3e5866f052e19da7d4c81b10ba0bea0ffc1ff063e087c0f9450d8a1a006a6d6cd331b593a4e633807c9b933e543e44dada12a1f546108dad157a25f44a088fd1c8a294a6d6c981128a24047228a5892af294c4e18a1713e2255c4ed4d0986e241e2680c01b02ae180a60dc5b30b9e306a65fcd091bb131e60b8880e9877275c5b28a12979b3a4c5024a85944616fc51e44e38e7e283a17fc2ff09c522b60238cbe8ec30c3c80582c0812726ec50f8093147114de80583b88a63064476144e793d632ac5cf40958b46025224dc6510caa006a243c6410c8a006a242cfc519ea36bc4df4463876a0b64233444d861211aa141c9811c2902561418487012a17f2181c31107121192180d00d0d1909fe29687c8812b194c14184870c0209fc396892b0c56025424686dd06060c0483b90ab21161f243eb8c3b19ea4412180c01f1a0205dc3b0862b091a113418090a6889b1b7422687ef04d11136315864100360c14232838909cd0c0e2468095050609fc243892b0e5a180400f87611a0205dc1818077090a1b7424d8705211614c43f984630146113445645318c56190400d8e4f2221126e315848d0dba43f45e643038c56126c18187030e12447a181c6dd06061c14863449b8fda1904235830900350c0e36e870f062211941c49112860345e45d6917685ff1f4c3eb8779233909fe3298283090e1cb4300892b060614c424690772156317c0a8849b00fa1264388848d012a0c048538537003608f413f82ff05c914de3158537047e46aa180c30b150a190400d830104ce31e42334a858fde42922d3c3e1060114de3eb84e3175a3faa180c27f060114c61818283090e1cb4315848d0dba44ca181c283090e1cb44958601012a0c0c29885a70f5e126c243860107620efc495862b091a1b7480587f30c82006c17282470a6d169e2988151090a008404a83b5150a01ec14982df0db514c60a88dad07621b7424687af012a14c424d900a8a632f3431587f3211214c432085a7003536b604a83b509362a1603e827f218522b63db82db0db514de845908f2332285c59789f088c7))) (q (ReplayFast.packedGroup 6 0x198454a8efd1c2a1eb45098e4702d20d941bf83a5134a0fb476240e98c56176c3d28981128a240452784811fa203a47fb90c30bfa054403e852f13ae3a943b08a95920225144c0862b0cc23bf450987ed114b171c34540e981d21e96315873f211238843bc877f12fa25044528a2081d30a5c4c089451202293c4eb84811fa203a43b0c7610c6618d48e640e993ae24044a28981061a01dc14b862b0bb6198430d8efd153e284c1f087ed1a2603a478d4761947628f447a89751b7d167e04e851684d31d842cf873704d2427c52542698b3e240c3ae87a50f461cdc3b0862b016a1b747fb90c30bfa3e7c0bd814b029e05dc288872b0d2209a4529891519762ac411a8a9484d31b743e487c721da3b8c86f8ae504d143b64fd89c90c6618d43088ea522313ca62e783008b3f167c31580b50e121b168158ff7218617f4285851100fa052c0a79113013636c22cfc7610e2618ac3c782970b3e23e44bc8a4b13fa431c51c8e2f13a62dac77186111ba9167e03b8297012a1d8431580b50e121b7486390ed14a6289c52086330c6a44dc4ed8dbd122a02e436281070b6a16ec4c78f290b3e45a406946c5940a0c742df8989129a24244f8910f15060da41a58d3b0f0a2dd43628a7b14ee123c548856f099945a62fc8a98a26f144c54c50ed8c561d8489b85ff21da0c5a89bc62b0ec2431c14b86dd0c0a1f2c3e38753226e18cc31a911916d60f344ea895d11ba24848c9511991ca446289bc9fb16d6274288cc9c91252259483c89fea18f01dc03d861b15ae3e7c8b490c702b543b60aa90c7a276113a18bcf9f00ee36f404c83169a270e3c0ee846e9753144c49947618c561d843ae8e768ec318ac05a8d8f1a26292c73b89d30ec2181454f85ff0bfa2ea44584f518a163d423b0c07b050e2d943e58a0f077e1d847c782131161344e3158d8f016a1c2436e8d131cee0a1c8638a5313aa43b43028a9f0bfe17f445e8ba982ae14445d450ed80f62d943e58a11077e1d847c782131179431e3158e771b7a18ac73b830d050e01ec14b8d8f218e05647c7860307c214443f9858d0f6d431e47988c5006e21e444c89150c6618d424090799966464a689c62b0c36344a77ec69714fe0de45b287531c2a46a47dd4d9787da0ef26c7c51319923b4c6804bef82a2180a5d4ced3003124be0ac908315e20ef432a828d002d1a267b2867082ff01a4548889514ee15e45d440b58e1e1a248e7817f016a1cdc3ae890314963fdc4e98a7f1dc6283c6c789fc816b05fc4dd8a45127a25e434487130e1e1e3c5258d971472274c108837d13fa32cc5f787d323922c8c3eb8785141e0ffc53b8a7f07a62d9441488970c221d5c10282ef17160d0449780b497df05fc3448d97042227f438791cf21da2fba73bcff71ced2fbe0bf89bb13a60df43448d97042227f451c8a4b127a25e447c8a0f226e29fc5b283fd0cce18447e691ba89d3144c83c417f8e1e1a248e7878f17de13a439b875d0f461e944818ff702fe084477e8a5313aa27fc53f8d8f14213bf638782111fee1cdc36e86971dfa363c8d04efd93923b044d84d8f82a2431a0bfc7370ba61a540ed817702fe060430085a90e56123477e91191ff24622274cbef0e1e1a248e780951b2e363c4de8a53042227544ff820906fa1f5c8e483ed14221fcc75383d306823ffc06a85a909d2472a6c7c6dd0f1e1c3c34491cf17de365c8d08d8f042247244d851dd882a3ffa8e4c7d707da477a6c7c6dd0e1e1a245f78d971b1d46be7b089c89b1f08443c791cf234210f426091af0fae0fb48ee91df21a6272483f837d236e1a5c8d88acb09022d9c8e48cb3021a205c6c78812a3bf473c8ed51dd93f6476e8058ffea3b3170c4aa51c996ce120459191c9132e170c62091a6a343468446c891d12b2270c4dc89b31a661f4c4d687830f0a391424083ff121e47366598a92a3431a5c26082111a661f4c3c18785159646bc8d891a1141a272c50b820919663b6c75291a7102e204c2e18d8f90c620340278d8ea3431f5c1f686970e260ffc53b881b1052225c44891a1148228144ed90fb1d82386c8e6852b06423ffc3ac83bf00c60bbc125892f01b546862408b67152246841eb89d10f96475e10491d382e60d02753c6051fee1f2c1438c849b2f1c3c31f81a097df1c3c34491cf0c5617246cb875d1fee430c5f790910b51365e3878689239e365c31581a11d4e474c8eac21113fd474e8e790ec9d4f1c3c34491cf1b2e294c31581a1147626f4508838323a627fc8b983c31d4d474e3878689239e365c52986dd137a284448783830c56068451d88fd128225f489b83fd23763b6c4ea51cf8eb6142c2c3849d0c42150a6cbc70f0d1218ac0d08d970e6e1d747fb8e770dba2ac410890d29b2f1c3c344862b03421b746cb89c31372473c876821113610d1e8c183470f85473e4ac891d11b226cc6d6c481121e3f448dd4d978d2e1c3c344862b03421b748e790ed1b5a1a5c8d88acb0faa084483f91af139227ec5b38cb30c6a365a876d00b0c5643b473b830f050e36f486050eda01643b28e7c6dd236e1a5c8d88acb0e1e1a2431581a1239e285c506896916ce1204319863514ee2a4465989caa39f1a5c38786890c56068436e91cf1b5a0e0c34b91b115964744108907f1c8a27228e8c0ab015a111a8e7c6dd235e0e0c36e86972362) (q (ReplayFast.packedGroup 6 0x1e3c36e8a1907062f245b3863f148617e44d585d713ba0f4c104834101aa1b167828b648bf3170c5d981c50c22184c3398a91112615e418bc54b0a8d068605a8a610bf2281c0d0870913ba3b8c5b587371a0e181436283170bfa17fc2888155227640da0d0c0b5034217e484c41a183421fb48b1909e8bf302d453081a1149a295434b86dd13ba17e44cd8d0714b6420438485fd09ea2a745148a4d14c2296c5fa8d0707321a5c486898d1486422c24986b70406422465987270efa3c1a54eca29149a2fd452a8697121a26342ed86610f920f6c5c98e1516d1266e54f8acb1f3e402c466875b1ea117e605a8a61034218147fb899b07c21d741438d8f0bf20eea0d0c0b5149a06841f28a61077e2e4452d8e770eba363c54e8be714c117e62fc81592236233254eca9f119a3bd488941a1816a298450c8a4d121a263454e8d9d140e0f0c7d28b910e6e341c3a987550bfe04e40d08a431c5e203c4098a9110aa20ac42f89dd22da385c18e833b209a38248ac41a18342431c3624d9d816a2a7456580b514c2341c675ca19198329fc4ee4bff84f21c8c393877b0a012b2e54f8f9f119a0a3c63683bb035605444819112953b28643028a6116ca2772542d113206e23341468f8e9337341c3e348f385b21eda462c2e1076d22f61f0900b20c6330238cc3091ef51a1e00d87188937402c20b846a859b215c43782cd16f509a61c4829919be45ba08cc3c106f2110a074c6b90a561d6205ac11901d24654074811904d21b7405a870901d2046424d8c2b0d0e25f44a088fd1442293c4ff873f172614c45c88ee3079a4672343c6dd01d2046424d8c2b16462b2c8d887d30ef2447c4c08e3d13ad19de0b7889a8937046407480b50e12465436e909f04d20e6461585db093625f44a088fd1442293c51d873f0b7e1adc6208b9317fa14c45c887d3233a123c40487810efe080c42a83e704f21404393449b8dba427c1348c2b0fa61f5c59187790f0a0fb44c089451202288c51e8a850a62202440d818d081a3d941ff89ed0ce6284c1c48cdf0aca2d6c14c821b0476011458e896b0a1a126c54e45318eaa1adc15387c884d32a8c3e9411981d202d4384811911f225e449e8a45143e292c84f8a390b7e31043eb8b231aee0fb413489fd220a2fdc6a889e907961f24154838913fa35bc4d089d306fe2aca134c119149603a405a8709143e427c51c85bf0fae0fb449e897911f219dc57f892f0a6222c208cc8c504d203a43e987d705ae0fb434380b50e121e3c36e88f3228622f421e83111336250447e8a5313fe455451d8ca91c5e3a8c1c48d77173e380c5878e39036e046408b8465077e2ffc4ea499b8f1e22f48a187d707da1c4c36e8697159646c4591899b13b62814520910f063a0e246b789a906fe2dd47fd8d51092615bc7a186b493372c8c34b91b11596450c3e987d705ae0fb4127848113361e944e48ea510124464426840d1eca277c33983891ade265c1bf8fd2933727ec71e89d0917b450c3eb8713049e1b742ed917321fe1a5c56591b11646120445e85431c7a3a944fa83ff223123ce2df911519d62cac5fb8a0d13ce0e3c4cd48c5816a1c2484f48bd89022c8c3e987d705ae150c71e8ea51e3627d22a1cd9d139109a6074826907621f5c1f68aff125e24521d8c513226e0544311860084d309a434380e9016a1c243eb83ed11e63a9c74987d707da3a9c57f892f076222f4298c5131f3e3c9424d43b18fae0fb449787d31d4e450c57f82d70f1e1b7434b8acb23622c8c24085311d4a3abc462831123b61d6c2858fd70a861cc41d887ad21493abe4978aff1aba01e489b894a918b0fb412785db0b962314404881b081a0ffc4f0891b1f2616b47cf48c5933e28341bf8efc8a6346c48a189d1118a14c42898eaf226d23ce57f85bf125e23cc289873512660a3424d8e7684d303a413480b4a13f186c31f904f8b8e3dd44c785b284d31c2430d8e9304d21f5c1f685c71ab93a4e04a8e5b1d5e240a343c0e9016a1c245138687139a27dc510896d126223b43898b231c791a1e05a8709144e2884074878f139a1a1c50e84811d4a32cc476896d101e28744988b230fa61f5c3c283ed103610341ff89e314120e248d3899b9ade33aa343c709139a289c510869704d212045e48ea50c3619844e68a2712da24c4476824f0f1e176c59187d30fae1e141f68d5d0baa266c1bf8efd14120c443f6900b08d61a1c0ed8e929dfb0f4c77e4d5d8b523ffc483900b1ab938f618e83c909022dac75187d71c7a354442b817302d20cfc10191589e370f4c1bc8efd96ca0ffc70a8a95812205bc82747a59d46471a134c589236503a605a8709049e1b742ed8269185603a44bc893d148a421c50f8a4714962e5c5d08abd05a615445b084a3033e207c42b886f10a22dec0f7822d080a0b343a3829d0f9103a61348c2b016a1c2412786dd0bb603a44a6898914a629645138aa3172e2e8455e82d30aa22d84251819f103e215c437885116f607bc1168405059a1d0c14d86b681d309a405a8c2b01d11d864eb83c9140103a65e487090dba176c07487610e7e45f439f8e2117221de46df8abd0e460e6c4b247618dba26044a28901149e28044eb8ea30ec20c445098dad1df91d8636e8981128a24045278a0113ae12047e8876116d6181418e83c9090224044a289810dba) (ReplayFast.packedGroup 6 0xfb42198443088a0e844f88c890386050c58382f897d72ffc302918496e333242fac0170036246a140cff70c0a2ffc00983e5050207f43f2843114d2461450b8a0516e2276a0f2c01317fe0f943f380950e122fac32b8659222608542fa902b223a473c04d828100fa053c07285a90316175c0f2428185023c825f5d1cf17fe004c5f58f9f150e17fc272d121222613925f5c0130fca3fdc0098bff07ca1c246de82151e420a043028b051236332400b843317d52ffe00986531c6639da5f5d1851c952f261a689de95e71fa4565491b92362452578c7a31597194c3ed491b91422bcc48d499b81f6010a497c7731f6a0b1c3cd48fb8ee61e447088a76910711cc254908d110523364e885c313251c2e4e4837f132d164616f81f90499139e508837913a902d62c884ec80e713a44668159125e2bc420c8417206d004e00986dd016a293452f8a6114aa1a5c0398a430e1627743a4890d131a13045f5812704160ec21e1c9331ced07ee14781fb043608dc4f990cf06960fb448343b18f920cbc47d40738026293452a8a61016a297c09386dd17d619843a4890d131a176c4ee820b00e50d261f68c8480e71f243e383db0a523852009c073002628e41d880b50e161c344e98a4b149229143b7893d12f223e421e824f0dba0ca465987d31dd21f54315863507da0f0c6628e7b13d240941c48349148e424427443c38122349c43190fc802702d403987ef07621c2c3868acb0025068652085c31351004e36e899b00262a1474d8749147627543e98ee903421f1c6598ea50eee0e2430884e6802713041e186970ede3a6c52089a913b618cc31a837f0b86100c48f8989129a093c3ea82d30026207c406888500a212a48c1811d08e61f0c19886b8959702d4386870b076201cc3f7899b15962a141c78e9b0e9227540d0c1a10ca219543e487d713060efc1f6912895971744260862b1b0a2b2c4a6898914a629044ed89f10d2e1dbc31986350636100c115881f110a247c8c187c295973a6c51d89d513d618cc31a8bdf0c22184c7528cc5173d266e51f89d914a2297436e8acb14a21a5c52e8949120a26142408bc91d4a32cc68287d71646354427483ed1336280a565c949120a2614319863509023a9483c4a85978e294a1e1ca5314761d24319863517be199430886130f421e643e482cb05462e7a0bcce9b147d01ce03980b50e1a1c2c1d88a4514921dbc3e985cd0c7e2914524876f127a25e433086dd0bb605e43ea83ed033e0f0c4f48cc511563e8439b861b15ae0254243cc8f0b510f0e2d984ad07120d2666f8299232105e64e985cd127a25e433085db071e07740298f5d026e04d44f490ef01aa03fc18d833b077e1f546628f0907da22ac2328545060a0e72039c3b1016a05e45288a530e9201cc31f89d50343294c52887c71dc636643eb860513fe3e7c1f6899a80e7294c528874911fa25044be86610dba176c3e387c91f4218141df807321e21ddc3e888ab13aa3dd40ce8ee3184a142c4ff91dd13d501ce0ba879b0f321f541518e7b0a4a01ca0bcc0b502f206841e1401387da086c0758349002627c20d0c0b502f22974385891f094231aa0bcc3b1016a1c2c38681790ba6186c74d8949120a261434b8bc917f234143eb8b2322ce0fb44ec8e3d140635746b18585034245942438e008343174c30d849d0b0a16a43468ad703ba323a0bcc62b0ba6186c74d8905130a1a5c36e8dbf14ae2f248b38f9f0b522b5c2fe8179019e323c2859191071e0774029807d026a084c0d481a093372bfc497919089bf0a3c0fd43b1816a1c2c36e83b109be29245228a0f0ede1f4c3b78a39149624f44bc88f91f561f541fe8e312375137e36e84df14a2294c5088a3b13361d2448787c70fa63ba43eb86110c261ddc1ff8b9e933728ec52988fd128225f43a4890f0f8e199430887990eee46ea26fc4df14ba1dbc8bb891e89bf1b7474d8985120a252450a8a3f13b20de46d684811c8a2c8c4878cb31fa23daa1e1cbc714b90ec631f80b5076229445228a5313aa2a0450843b1816a1fc438583b11496283c4e983c316c90ec636e80b50e16137c3f883b089bf181426f45f986f2264a26fc6970cc2176c8d884df14ba26243b7891f189a1f548c087d289bf3a6c6ef43c38c0a0ec62e6868b09be331a0d0cf9f22a2380205ac1a10c5602d45268a550d2e24344c686dd14c217e43848a291336290c2df83c30762281c62089dd07920c747528b910f86202441a885513ba176c3288655206e0b0c5428365219e0dfc20e8d6f13552a1618e83c915660cec1018e8b018245648af90f2876329544ee8399145229345308697148616fc5c9862b121a26342ed86510caa40dc16184170762341c52d908b1d4a1adc2478809040621541f38bfe87630ec44978aff11990f0e05a85f90e1228a452686dd14c2295434b899b148616fc5c9824f034218ac486898d14322a145038c4107863e943aa8813152220ac42f89dd22da0c7482687c306762a7606080da950b02d452681a10bf21c244cd8a6114321fcc4ee83d31722296c3288655206e0c1c1468f590f6e3894398499b8c7e06822fcc0b5034217e4503863f042117e638780b5138a06845268a550d2e17e44ee90811d82473c39b900b0762194432a8a848bf31c3c26080b5138a29840d0862b149a295434b890d131a)))) (q (q (ReplayFast.packedGroup 6 0x1bec50f50c1814243021f2c5fd22220f928b9ca5d0de2292a12fc30b08ca097c16043e58bfe06ac88e4295803a0f9414a4cf7814206ac2198e910c0600842448cf6a2d32e445004f158bfe17f43f281ab086a08fc78a8976a2cb1f948aac7db08461fd285dd0dd2176292a893d12713f5454e8a28a7f1dc627d28a2ca05176e285a4dac6f70df226d2692ccbb1afe0f4c6924dfd9bfa145c74880791c4543063f281ab1d2245143014295852a43028a8ce550a1a2fcc2cf46578cae0f0a8a2c4890da5450e04f8f22a26f2d7400c5131942e0fec4f8512f8ac21b4a791cf23077944b616d86d4a2530b7c36a5125841226d288fc2870eba1cba6e1cdc314992de60ac8b79153d335603c8cd497e715745d344b98972122a5bccb7917e544764b786d4a2371da45c65119803600641a9511393a60c6c4f451118aba1b4a882c5590d25440e2ff86030b4643f62ae84eaa1e3437c4d450498d3e1c8a535c01b0032005c4bf802320922322271cd2314d60fec27150ed857a085a873c9fd13fe281c5018e9b1409437e4d189a71d362682826d04d142143567b28444a18f27cc83489ea8dd342ac3748a489f1327544ee89db1f12274a85fc07900ee1d92852c901128a2604549509391f224f44bc8a92a123105c6b1508d860e08ec139508b94262da450748c5918a0eea844c73f13ad420e084839ca0f316cc2da90790962420a46dc34d1ab6236a841c98b1d23180c74885fe9afb194432a90d486d7109c6be436786ce0dac4d64efd9dfa2762840c36716f941e62d985b50912262c30150758b66263c2fe4b3b82022cea374ca45141e26ec52386e921cd3cf619387fe8cb3139400c90ad0cb11b9e3738f3c9e470ac41494db38e9e36ca680c1c10cdd2fae217865889cb13940ac8f228cb3055c8cd809f0cb22fac2898d0089cb0a3427285130e6941be2168d62a0d71f5c1f68afe97df0fec1b38e448f5f14445f787aea0d344bc4f8504da25a283a820ceb91f91408e3dc8c3998721eca463c01700360064463500d86ce256c19d82031a993fa62aa85490f393f8e3a6820b15610ec601583b090231e044084fd980a63f627ebc1551fad3f4e1ce8fd29c7710c471d4f718b8a3dc2604c70118113f86330816285c32b2c3ee8b150fb619744bb82e10e6a428c29a896f1f7a1b6a71acd3f1c6905fe69f817e9d8734fc7614d558efe35521bbc37720992f767108bdc9ce302bc7384e518b8a39427ecc5d72289313e7108c4e816b010405a4fd79992454a7e9c96b20e901663e78058925f1b7c49748bd8fda22f27d4c0ad1f51306e25d8c1a88c7105c2314187830e408a606c65b18193ed61128fe8802b0a3c00a47198dc23f42113c6a3044d1a06340871895e7195c57946e38dc646da7d5c5a52205339e2588ce69f271a7c8374f8f8de241aa379c6f31fb13dee3298fe29eeb10ac7f94c8d848e32323f1c64f0fc52f3e5e78a9e83ff1a8c0ff4f6b863a44927acc5c722612c165828f9e9ea30e248344b3d8ba22cf2546c5cb151934361238d0c997f0e6465f4bff8fd22ffa7a1c51d23313bfe0518efe9e0314747804f1f857e3c7a628c38f18a13c9605580ad0891089e3b982270d913c863b88a769e371df41158af49e0f02f48ac4f05828a1f920bcca41147228ec0bc8a429dfb274c39c89d69893274c4d68c4913953bd610889c89ddb217c17b4eafa2f2297a753c2e304993a4e52e876f14c1392e524876f149938f62a08764816b011c04e80b4919f233c5264e39803242fa719ce25140d0bce00b82f29c4b463c5014e118b6a16cc4c78dfc9c1330844ee4e01a10e293269bc3231a6d37f62fe8fe10c05051605081449bbf10c43f24dbf8a5246d26d6c9d30d2e27526cec7eb16991f8e3f587e2974703445d186030a6617fa6ccd12322a6026a681c69f1a0524ce28889329b1f424c3f24d5d91f225e452489fd141e371c4f44d2f834a06bc09a4d0983561f92663c423084a32ea642c30b08c931ae84d85a897ff108c3f04beb885e420c04c4b798a66180a5b8cd7f07923f225b5cb6b230d2bce28887af22222a1a1e1c51107851ebe4818cc883cb004c579801303ca2b2a179c019003622c20f2c0130ca60792109c743124d07960f2870900260bcc57690511a11079600982f303ca2a7c2ff85fd02ae263c5b885b31eb63bb20f2c7af00261f9c17981e51fee18140098aa115da3d6c1f6842d1b62151414b870f0dba29a45bc821316d237f2109c013142e27c44ed831b069a34a4075821b16e216d42dd8d2f0c06172c0ac915d0426011a5bccc2b148e293c52c89d7130225144808a13147a288c4f69041172634a4115894e85e7004c56580130ca60bca583d0e300960be2179c0130f461ebc0f28b070bfe04e41798a17140a276c5788bb685e717fc09c87e507da0bcc84b89fd14022de44fa4b7189c24032583c3e50c0a437450b8a0513b60f045b9831d03fa3fdc160827707462bc61f687e49237076c34847ad871e11b2272c42d15fe026a0f2c1e515e2004a1d0d12b22f507960098af303c90a061e48e1683cb004c56580130ca62ffc3d68095002607947cf8a870bfe46b427241e597fe079400987e70e1e093c1f2878f0bb618143118ff7052e36f41408b7117d6285c50289db14820f041bc831d16e644dc0fe891b1e4202e413b87e5031a) (q (ReplayFast.packedGroup 6 0x423205acfd9072204c204ac95d1cf22562017c095016a190c30d85fd0a16064c56b8a870ba600bc0a78bcf019e05542d490f7091a1ba43f28737084610c42ce89571ff2220a017c095016a190c56b861b150e3e7c160802f091a0f0c4b58019008e1b6c8a6402f812a02d43218ad70326186c5438f9f0582174c2d480d5191e00bc1e1c1a915bd00be6bf839d12d632ec00c8fd3005e010402386db09de3ddc3868b4b12fd0b0604f82c10785220e6ae8a4a816b194c05a819320a217242da810522ca005a374cfd72276430a2d1c6f9138116764b7911d1c861b6a21bc74913b102d60c980b50932123404a86530b3a10dc2d185a122ca17fc8a481a90b69195e5258e1b138510de32b84368cb3455c861459d8326127424c809522fa1f945438953223a390c4a345498e6e3fe2274ca4b163e294a05ac6531c223fdc8b280b5012a40843f28933084a005a05ac0950ca638442ce91650c42064c05a843709d222b45df8018886f02842888e54816b02540c986570cb22fac05a4393872609b21e1c09f09ca056a1d9cc8f1e250ebe71185b486331a5c752812707623fe2160c07900ee250c3b2851322950a56218904a825337cc5368992812b064c1e1861b0c86174c56b85fd0ebe04a424e8c1d012a0284051857f0aba1a2c34684f10fd605dc0ef807d00a60c6488887e505820a540ad42c1985642ac83e875f07660ebc16086e903fa2a2a094c3c30c86186c0c98ad70ba616a40948d09213504a60c983c30c36190c2e985fd0b522b5c647812902ae15247a48a6a825315fc2ae868d025213b21e1c437091a307c8c08437091a0f0c32985fd086e30742ae875f012a1b4a2cfc55d09123a4221bd181086e29947088605032613048548882886f384431086050ca6064c21b86031b2616742cf801f1829167e708859d0ca610dc3018d9303261884302859f0042305628b8c152205167e708859d0ca610dc3018d9303261884302859f095e305427544378326194c70891650c0a10dc0aa897b182b1c1c60a44379c22460432984370fc930568558c149c23064c32985ff230234246ccd09b1e2502d600d80b4910742ac52c8a5d1482292c52987670f322e1c2b685731106423a6a9d051183929ae65d8a6b1afd2abe5a38aaf1e01307e30290c8982b1f1c72645238a52148c3364b0594b21a645254acb895e122a477c9d90de2274a1e1cc2b14ca43a20c9c1930786427a0c9cacb182a0f0c0f281930ca62bb45828c1f097e23bc0d78ac8983f2a1c28886231fee3dec4818559115d23be0c9865315da2c141e18e110b9612fc6d88ac9086223ba0a5cf9f0bfa17fc285814b1206448260ac1930ca62f6e88f8e76977f2bb43ed84250fe92b2e1e191810ca638445658bbf03262bb42128db10b3a2a1a5dfc65322aa2bb2579c81b1c6d2a3e8af83a892af28445298fa513fd22be39882ad0f69064e32983c30326186c827463d8baa3a0a2a4c7eb1de1064e5798ff7052e181432983c30a9218f470885bd0b96064c8548bff0fd21f7c85a84251b61064e5298909131225345208a2714b2276c50289a906fe2dd40c98a5d0fd21f7c85a8cc683271bac2ba876717b21cf43738bdb151e19d454882c7094a064c53b463d8a92106c576454995e63fdc14b86050ca60f0c3e785db12ae38442de85cb230a24244c48a41144e285c4ed8a0513520f0418e8379038a2ecc19d80d90cea354c2a4856f115e18f24abcaf30c0a307c3298af31fee30547ad8a591496285c4ed8379144e0f0c52986eb0d3e262448482970bb627c418d895703fa0cf47be86b71ffa1f0c060881892af27c41e189db142e2bb41f689571a523094186821b01d62efc8ae4d8f8aca1ed2692c41b2059307e84587cb0f8e2d9484490b695e7194c1e185fd0bfe263c5798c1f03ca41d42dd85cb03520e744c585050aae3d3c5768f5b1c4601dc1f685ff02722afc3b187b505ce451486e90970e16454c84b87c5088627d267bc6e10dd6287a635c0191a4a25fa60fc3c30ca617f44c785ff20ea16ec2e58d8f13152bce1e186530bfa263c2ff90750b76172c576843113152b2e3299020951b1cfc1d0453d861a09d41f2c2bd0f690f0e56582e10a7a1fa457987e70ca61f941e18b0507da0f9430286231fee1884481858d0e5e36f485182ad06a625dc3da8433034a1c141c88a8d11ad0f9657987e5160a17f42ff83e50a1606ac3d18d9912ed14f656586530fca0f0c582853d22f6186c8838ad70b8e06bc63543c38ca63d241e18aa112ed2b2e3298c1f15da2b2c04f90c10e0a33da565d189183e3c543108acb0fd242b432980a3097a3c1481a9150a15b2bb44b78653215a1b6a78acc1f23122b2c3f48aed07da3c5432985fd0bfe396c09c81ab21360f942d48705157e172c85d9153228a1f1484b89fb13ea335c4cb51898ca63d247ad8aa112ee12f42dd85b30b9623be4c588eea10342044f851879496276c76089c2a15b12ec6fe8c26983f3c5460f8b590ca6430488e8aec9e2b194c8838ad71eb2034425e84bb008e37f48568aec983f3c54329916515da2b2c3fa842512ee12f460f4f158e22194c2fe8e5b2302459432985ff15da3c540d58421213625dc2d484bd0b96262c2dd51818ca630528bdd17b22fb1f6c3f28ff7126645943fa842512ed45ee3f28a870bfe45940d58976a2ef) (ReplayFast.packedGroup 6 0xce43e48cb30e6e0aa440780410b3e20443ea87d3081618cc40d40419fee142c7c240139afe33c4009802315de40da009c023206e006400d8017008e25ac009859f0ef21da44c18cd10c85004e6358687004640dc6978eb5063632b400d80170032348c6a488a1113a3c5c0238899008221e401b896b18720fb403a8643062233444c1801319761e0c1378cb3103607f419c83d9101e357628d8ffe80eb008c81b80190036005c03a4d538c5613926a4c31b1e2e006c00c8017113200dc5418d5b080a2dd45848cad160229dc4bb883710ae260c0ca8abd04520eac623829d04f534be01190370036006400b916f07da30e2678ccf11185348e6358687004640dc639843d0036006400b80370bb618bc573865f0fa60fb416b916f1d6a0c6c7848d23122a18bc3048cb31a4b372c5d5866e9a470c6c6398f0915ce18bc3e982d70032006c00b8047113221e401b839d126616e44bb85c91306231c6fb8d791036203c65d8d098c123f12678c0190036005c023839d1689008e01188c70032006c00b8047073a2aea011c0190036005c023839d00462d144614023805e31ac343801b0032005c272862b19e2008c6d08d0799b22452678cc6b09ca18ac1888cf09a0306ec7614cf18fd200bc4b9868718e632ec3048c590cda1cdc6bd4c6b8b8e31aa577caef09c933b62c5870909e1336e1888f0a99a31c1436b4cbf81ce076409744ed8b1613b2639c5bd18d700648684c398036006400b87d70c560d4a60fcd77188220247018e51103530762e684b50b7130563128c729747408c5d1903081f703fc07d9137008529ae535912d18712fae2d886d283bf1f041bf833a83071a2c349818303bd2f6e27e877b0e412f3e18d87c3184a0d2c2cb85951d2d2f2637c8f86977f00bc4f28a0b1e9e28ca5d4c971005e26325d1c58d00f60c4a5bccac9005e2a1a5b5c6d31f7a1cb25a5cdd9197e42ca594c9fd22d22812576cd2313e12b266838a60950f28b451a873f146129e62c487b094db27941fd8a0a94d744b43dc4957856235241db49538e963eba4a3c4a3094a29e2499c60b1a012326558879b17ca0a841288f90857736141af835d0c96191c4b742af96221cd210bc27304e20c2c10b425f80a60e3c464831120ca31444b581d112660af415782bb04be1744697493380a60c441c7906518a208e410b48b1922a22c40118cd917bd10d61c78053086a09ca46fc1d7195d235e0178012919308f4182827281670dfc19080b2915f3e1c1018bf50d322da45c88dbf065e0f6c3e188131b363852456c5b501fe1392441c1e9058e0a841178f4105ed1eb621e8b6a8ec727e477189ce8db3277c77189c6831f06440c7834c875f3c041d746538eba336c3d94643803638e22fac14322b116963a287471025168e21587de8b3f006c00b8019119116767388be08b3707443d644ef82ae3a42272c017223113662888735126633b458886d489af050c0f583a8889f07e4124443598a207d412643b393de0da44ec43af84f21c9a1aac2bf0b46292215fc6fd1d09078e0c98a490dee28920c9c6f122ed0606423820c829f119c236900b057e06041f4414599ee2884098c6f71489034638386d8816b28f451c89d11de626e2017c193005e02d432187e722c502d601780b5032607940a286231fee240c06887e9035503460a28ff7005e02d431189031b7a2ea430280d10ca6064c0a781e301321f941f681a50866396446b85d701c604c20f1c0b5032600bc0f2865301a205140a78ff70c46240c0f18dbd0c0a17d20f1c5810a2222ba0a7cbdb005d051605a8653005e052c0688a87089e00647cf8cd081a3064c01780b5239e0344311814e81a302d4272809f0ca617fc7cf802f1bbe064c0f282c117fe028c61981e3091a29a42e485b315da16d426b83ed05c60b7455f80eb01a21ed404d873722e2255c0fe81451dc62f220a2ca4b0d2e0512160c09f014644743f241e3816a139404f86530bfe426c789819283570c3c3d9414f920613620a2c6e10d71042e08f8954816b194c0c9802f03ca042c24e80b517fe1fa40a2814f0bfa180c3118ff7061e2d3c87b8b290fbd053e3f48c1d0b022d3c3d8830f0ec50516692802e816b0ebc32981ab0c0a02d40a787e4816b042c0d5859b0c4618141d78fab0326126432987e51652078c05a82c106a902d60a28dfd01690ebe0c9810b0ca63d6c0d586230b4a22b4441819315da10b4828839c8357194c0c9810b1aa617f2085c653021600bc0adc7e90fb5042e32987e502b60ebc302814f0ca6361c0c983af0c0a056c0858653005e07941d990bb0dd22bb40d5859f0c050ece21a87e4875f056c32981930bfe0ecc2eb85a901ce0eba0adc653005e349432984ef1eb6056a277c653032600bc0f285d709de22b42ce44ef96f2056427786028b3b194c0c9810b0b3922b621787e48b3b414400d8c6a89df160487e410b805e194c0c980a3013e2ffc27786230b3a377c085801f17463a4484d8883816a056e0c985c920f102d60f185d70169042e0c9802f03ca13bc04f86530b3a3954311815b0b3e377c3028bff21761ba40858ac88dd3175c678459d8ca63d22277c653013e064c2ff87e5085a36621e1c23d0723014c13741e58e060792160c05321750556218824106c504c609888df00a60e420a7d0dd07da376a067c38d00a6))) (q (ReplayFast.packedGroup 6 0x39f45794cdf99be0a6404c4d2f877e0eda695cafb0779348e1b4831b196b0f6465a87c88577040415d4c0f81d602c25e1ce5b178623dc3964881811602343c342c590f6220442a881b0fee01a416286310b2e303a683c1c30ce516ae2fe85ab0dad33c64e583fb13b933b68268a1699d743c44d54cd984722b02668ca0b07ea27e2069c0d301312d366f689d2922710942354103940e0c744ee40438206010a16dc2db0f6522364b28929012119362a6827910b6223404886391e8511be0ee87ed08dd150668f864c825b04b44d6837f132234cc698854113620844349c4211ae115064d6837f132234cc69883651ebd117e3da845f0f610ade4df873f137505f62a08f1f02f904b64d6837f132234cc6988365025a1fb43498d6e825b26440ee89ad025a1a4c2368469056e40741ad8693884210544e28833136104b64c881dd0fc604b42ea8fdb061e11bc2368f1f083e004c2c189130d2504b60ee87e3169a004c20f80fd08d211b415b8cd10bb23394096818520360fa2668c1dd1c4e407a5a6c1dd0b06173c34a47e38612419a326cb4d0fc61932660c13b07491936326801298632c5468f8c31002532ee18987b48c9f19343278012997315840d8801298d7217444d40dd823e048405d80dc834706940d183628a8f1b7c3b885470f3130e634b869d045d12463fd8491152130b61c48b1a977b109c79846f585ea1bd412b48c98dbe3f8c3a688c8885f10bc216801297071974009417d876e0acc0be807c96e3402c1db4af38c6a2bca5b5cf9f153f2a7c04c4af789021f243e587190eaa403a1ddc28f0775246e3f6891a95df3ef43984a798d423602179c42508460bca275c4af093213aa172c01304860a2c172497f8c963d32458c4bb0f5f16dc5f585b28f57004c12491aa820b041451646858a6a3ef4369467d9c4223e226cc7c914690a4620c8012820b1bc4519409d836630b204dc705062209b204cc099013a026c009403589b21cdc5308035140e3b8c4ee403589b2041401a867d0e0a0c443dc8a6112061cdc5218c59146e05441488a6118b228dc34286050c011a163e38a608cfb1364530873719d5136638281050f6200d421cc72d052336a47dc410594c200d43f981050e6e1c1452188cb1daa1b54369823918b228dc14888b10f5e1362148ca4318b228dc009904517e23cd2082c7050622011401a87b50da615646d4858c808b1d6c3da852f0e5900d63828035008a04143ad85890f69041601a87ed14321c140228ed505221cdc08242918f6a1a1433e85830026052c5b5410599822982022c7a9008903965ac8012808b0c1c18680e500fa011465c8012808b1c1436a830d01ca01f418382390e5a14240228b55020a2b62072c30d0e0a01e407282910e5903961838013199201e43828b6a806b232c4f9870501ca0b9c188830d060e28641b781cf00fa00d400984390b061ec439b8a611a56281c3d5897f225e1a424bfc1d9204e42141db47ab97e2298201ac705006a1b520e7c75b14f100d60728311060e0c343828239143229844bf873712061eac0e789dd006a18145aa869092ff1cb43d8852f0521039638287b3193a1ee42c18ed5002603943ae8735052325fc36940e58e0a1ee42c187b30e6e240c76a80130eba0a4436a81cf14c208e4588804502923f6c0728c5f03150a4638287b30e56240c3dc85830e6e162c5268a611daa004c0e78a290dee1d7464e88cb13e600845778291143205241b78f3304362bdc35a848d0976122a57bc7bf0f920d2c1df8eb095df027c1488983a0161064235497f9d8e3ef24bbc4b5219a41724a5c9c7135a089461f49178fd21f6c3fc855f2356405c39a49158df229dc4038a9111821d4c24087870f8e231e2928be09187427484c48b1814646ac89788a18e0a09221c9c7eb1d710e461c88392862b0ab418a489d95c6356a44cc5d900a633b243cc3ed184916e60758ade89cb080c0048025067205c46a241a780a636140808bb9034e35aa023c03b007a02c449240378fa60b5c3eb4023871e2bda00dc0130c9a1f6a00cc7450f8d005e19e833902e20aac78640138046006c00c8017073a25ac009891717062272009c0131c260bcc4bf83830dda139481b80190036005c023889910f200dc1ce822507f640141a88ecf0f7e0c9c59786870faa1b2c315819d0f0a29dc2dc87fb0946172446342f3802e006c00c82f3122922762728c39206d1a1e59187830aa21b32321c7bf063e0c843ff8bbd103e1e14364459f882a0d8a1a9c7c10f7a1bb45e287d121c90bce272903718e6004c709843d0032006c00b8047113221e401b839d12962aec5a283530b8e231c461862b0d0e012c1c387d30fae1e1470e8c1f16ce0bca272c39d0036006400b802f15be167c65d88b10ff213922cfc39d005e006c00c801715be1a1c0238abb0d7e36c43158b45118625fc6838bb289cb0e7456f802f12e61a1c5b88ac687c3080c6cd87c2802732ec0209037005e004c4bf80190036005c023839d15be2d143438cd909ca230c3158bb280eb18342f885210f8d01060098d5312fe006c00c8017073a25ac59787d71706245a011c9771305004e00d8019002e35fc00983691a5e245a009cd7f18d61a1c01190370036006400b889910f200dc691889d1a5e3ad418d8cf11e2e3524450801307c2402c1df8cbb0a36) (q (ReplayFast.packedGroup 6 0x1bdc4e488e512ca24a45018e41048226c421f832915021f241018333065e0cdc409880f13ea366c3e18ebd0726281c27689df20763e9c07583ed0fae178406544ed939227f45028a810652006c4fb86f711ca25944948f09198a22342b58fac887f28144e489fd003627dc37b8a031c8209044d888e512ca24a47be86bd0d6e0ca4540848d0f7e1a7440989f50ffe02cc4cb838f0baa16a406a833d06d23842120c8e512ca24a41be82091d821efc34e869b1b5e0ca419e848d102603543ff85a9016617544cb401b8982090400d89ff0e0e1c0c7158a048037272400d89b1153609043848e251409006e12086bf11ae27e41be843f06860794330870d0036281c6fb84ed0dc6234e31c8fbe89db27d450282410dba0df438689fd0d2e093c86986b9091a2f4439b86bf11ae27e421f834303ca006c5038df70b1623944b2892916ce174c65e899700aa234c2768bf3096206348858fc88e1b090412786bf0e1910fe120824f0d7e10fc3864a9b985e281a21fc37d0dba277c6198a9b044a02c40cd824f12521e3c4fe90d30d2e3fec2018c3f067200cc12b8553087e3ea246dc6970f86049c19787c880371f9c00d424195c227fc6178a07048227f44fd81e511ca25944948a0509021c64655806f14ee236c5488cb31391236e5028ea51391090657089ff185e281c2e68241068638e467e8c450c5616d40758c3311b5352e0ee87ed004533f65028ae113fe30bc4e489fd19fa38ca120ca0515c227fc4ef89fd048230bc71989c919fb162c3f68cdb0f62352c4d84cbd87160aea120cae113fe30bc50389f511ca259449482410c5618fc59187d713f20ffc4fe8a05228e2bda120c5cd15c227fc6178a07197a16cc2da84a1095a04240838fc9048233f437089fc99fb2e84500917103fa448c39b8ab113f930be61787ad8c921f6c3f38a03140a1fac3d689f4985f172467e802f13f227ec502860913fa2f7c3e58a03228e1fa41798c2f208138e61b489c8911b1e643d0877505ee22344314e2b93fa27247528a030de226c48698edb1c550e4e3f583930a1938ae4fe88e512ca39047b687c9189e05d47154e3787f206e42234e138dfe2f82708c9df05760792361c7bf0d860d3a6f6c1dd071611b26dec5551b7937662ba8b9d0f423e846dec2cb103536c6210838908cd35f62e3868e98d71bdc67a489f8d322a2a3cec79b0f3a1bec2bb46e38dda093c4e48965125227f486986970dc62f4435c881b0a56227c4728965125228141e98b6515ee0d040b98614952b2a545f94c5582de31aa5f9c4810e322a4a5dfc74d079e082c7558a8a96871ddc461c3fd0fa91eb64e48a8113f9006e0f2801b13bd143632787da83cb28144fd89df1392079430286090c22184c4fc87ad06fe230c2864b3d838a2c3a461c02f140e23944b2892907da39143ea87d713ea18ac31a841d083e17f44088fc90a222802286c10d1186143488082471b8a2e242fe85ff1cb6323c2d485af0db5143628686510caa3f22286c5fd0bfe2cf42868fc9097a2fcc08385ba967b04242dd8c43097644e2461c96511ca27f44e4802f13f6170c7528a9110be0dfc503892913fe3a6c38c8b3d0bfa230c5a18fc9031a01bc53b4b43805e281c4b289290a8a144453b8a010c6a2fe2461c9fd13fe1a5c4e4802f13f63a94051809f16860d6c1b188c3049e0e241bb89f4918717fc7118077005e230c10c8f9f22e2041a5a1c9fd13fe1a5c4e48241047626c44618ec10e6e315259ec96511ca2a440178a07125218ac32886550fae2c8c0bf801314ee0ffc70e89f500963d4c4d847ad93be27ec50281e50c1227e40178a07132e3834309861113fa2724472896512521eb41e987c90eaa45ac548803707da0ffc53b8b2313fe04046c385cb220235f23d6c9df13f628140f2860913f200bc50389971c1a27d41c58b4283cb27f44e48a0513f6277c472896512521eb44cb8bbf140e07945b28bdf14062cf44ff88cb13621be43e583d907b63b6c548883f184e38343374c279eca071a59ecb65090232cc75287191c060d8631a8f650cdd07965df8d8717a612840f28c3d2309079688a8b4113fe38cc4fe8697167a272432f8c7303ca033c4d888c31d8230fc3e587370436451c8518360977f27f44e48b6517be27d47a78a028f5b27f44e48a0513f6277c47289650f8e1eb4720875313ea1f2c5df8c271e9e281a613c5c315ce18bc6d0803717ad2efe50289fb1392170c3e389fd16d21d243d689651d4a1d4c4728cb31522390439b8a0113be24a44fc8bbf1992281c6e58da114ee0b0c01b8fc90c56052c0848c269b4318d47cb4d1f871a17440d3401b8036347c6ccc64f0fbd364e429822e9b03379435b86b5040612420a3c043028e034a62dc58f0ab2316a630ca410aea29725e7c369179d232603388c880e700bc03945478d2e151a439c6f110e509161a1824497b71a7c5ed4b278b7e2c9a36fc153228505763228c60829b1b7c7f14099829a02620a3c1470131054e0a98098820f041c04c40e181c20262071c0e3013105660ac8098817302e404c401f803e057200ec01d02b935fe4e18c09144d0e0652e89c3142e0e045134d7b9d261f943ee86490fe929ce0298a729ad744c45304d5399e2271a6a4ca41142e07144d4401b9a3e10cc00d4d4594c23a4c3ea497b9d9a25ea5e3cbc70c66) (ReplayFast.packedGroup 6 0x465c15b89170cce16ec727862b1c66310401b8d770fae2a1c1ff86091b96246a333c0eb0202362c4464359974e2e94671867901d604240808107111a2d5c46586db1c9e1b7415b891704360d5c1ac8013009615142e2825b023a047c17381b702d611b423287ed0fd20efc5918ac90f9606ec29686671c8700dc48d467999c61cdc2dd85b70cf22c8c72183ed122610843288e4d95922b9c5434e438e6e338c2dd85b70cf22c8c2de862b1c9e38cc5438e4d00261974564818d11ca2e9481d8c3d207a0adc446821b18121f4c1048c411ca2291c01b8e429c9b1cdc67185bb0b6e19e45918e4f1c662a1c30488e50b7a18ac5d285450cb62b2481d835d06c60adc48b838b043622340258c0904123104523803720e2390e6bc85628cf3192c32386792216004a5d2cba5129d33f622182e912352e966718703096a2e9467e8ac29c831cfc3a98945130224043d28a00826333dc0984e398fd21eda719c6550ca2004a715ca450e7e293a2a0c54115d938463f68f73194132f667187370fda384425e8ca103aa32f456c85af0d1e06ac7ed4e25884a40b2708c73719c632f47774cfd96ae041a65ec7ed0c8e192c650c01306121eca622c4bb097a042489b810697f70c945fd4c2f871a2e5207dc4bb097a03ea5cac10116712c8e5918a389237158c52387552149158e3a3873f212514163f685830ac61904633850500fa418c48d4b238e7e28f254dc5d91c4d2a5639f875513022fcc5274917922e0adc1be88e4929f288c39f8a1e922f270c1be89da9227107420f801291cb42244e9488d934a1cfc4d047ad8cb640b2386c7e90f62156c0ad401d8e1a06a400e470da2ea06a400f46e383aa244a2b5c30d0f75157e336866f0a4e253a276c0c11c3d0aee59187831e55090638c8a9483cb37dc57b41cb9eca072a0a5c9c913be30cc86b401b803627dc4728965125228144e489fd0dee052c4ff81e50cc2090471988af14020aec0b083db12061f2c30789f92056332425f8f588577006c4fb89fd0dee052c4ff86970482281c502828b13923a9424081e511ca2594494881317e63d9424489df0576128425185c717a616dc4cb870b01d6171408d811f01ae13143ff82030d710aee4e48241140e2814494896511ca052c4ff89fd1d4a006c4fb86f70d2e0a2c5f984890902204c4288719163a0aec276831f064208b43ff8209091e386a15dc9c90482281c502892912ca23940a589ff13fa3a9400d89f70dee1a5c1458bf30912277c0f283650e16175415d44ed93fa052c4ff8697140a090450387c3003627dc37b8b1d04362724494896511ca3a941458bf30912277c71981e50cc222bc50084811d3601a444a857b102e218c409885110561c642af80c101b6171426684d3091e012c3ff82f91e8e2f948a3873709da07dc397455f867a0094104822c89db27dc19b80c101b604345c0805713620c445ca448986d20c6c784428b8f062b12120c7ad03cb27f40a589ff0d2e006c4fb86f7139228144728965125227ec0f2836906362e4c7fd8cb3101e0a2c503802f13f218247d98c6518b246145008a030e6e0902145c7191e1201bc40d42418fd21f743ed872d0abe0bca0a5c9fd140a052c1208a07230a2f7c50187e916d240645008917208109060a589fd140a006c4fb87c70f962da47b691850e6e0efc500872f0e5a0a144d890d30482277c0f284ed0db6157424486e306c640f4145810689db086c5888c09061e265c1c5846e850b1c141888f550f6a1fb47dc4241940a272418d83691e1225944fe8ea511ca052c3e387530f960f6c40789291dae206c5868545102e218c5b2874905f620d4409882b16d2280439b872d09ea1cbc00d89f70dee26c48698b81067a095c06d821b01821b6c3e18b8f0942122435589f901721334285828b050a445432286588297006c4fb89fd1392281447289651252181412089f9005e281c75284ed0cc216fc659861103ca203c1b4831b1e122fbc76b881b029618cc4d88c1f0fa5052e494896511ca28144e4802f140e19840f2831b06d23c244fe8ea51966203c40d85450c663ba43e98a030efe3b545008fc90caa052a276ca05048227e40178a0713fa27244728965125227ec2b5843d06f22a048b584ed1406232c5a5456b8c0a09044fc89fb140a27f44e4801b13ee1bdc4b288e5125222bc50091671d4a27d42b584ed0e1a277c6198a9b03fa223470a83db19412236502802f140e18148b389f50ad613b43868c3313be3c244fe89c91d4a006c4fb86f70a3614b4292888d1f9224ac32286590a2617fc89c8239227d223612782c31daa22345014a9b822205d43e28e150a521af2386c6e31f4d13b650289fd13923a9400d89f70dee23944b289b121a613b476d880f07b6474a371c41d083e3f222b5c9c906ca0df438583691362277c6258c3d083a3f22120c241139215ac1be83691362232c4ef456b84822594502860f11ca18344fe89c91d4a203c409860913f6006c4fb86f7125213b438288cb0daa277c619821b04720d3c2b582031b361f0c75e85e196ae02e22b5c111067a1f1405d8ebd0d6d13b6302801b13ee27f437b89c9140a239449489b121a63df427687c506820ce405f8f7889db23944948ec11b5e1efc75e848d067a02cc06a8997087f17542d44241940a18244fd860f0c1a181400d89f713fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc243da85650bed145e67185bf0a0b36a44a7443b8fd21c3465044338e6e338c0ae8e11005e2b24219843b09360c4414287b5005e2b2424d809d15da1b4420287d70c56118c1b9888d0da612f407d80130b1a16d411e85390b55118e04e8aed0da20c8c2028b230d7e118a24dc09d15da1b44191840516461afc48b84639dae118a21dc09d0e6e338c0ae802f08661b445768ac9080a12d436b821b0876245c584443b862203443da8581002510ce0ae8433082e0392219c73719c605747088433076e402c22f85871f7214e4300443396ae05645ac913682bb0274576843119c61c1448b84330a3200bc564849b0b8214140ae89810b8218ac04e8aed19c61c1448b8519005e2b2424d843b0d7e1e3c0c68679080a41ec368415d8b8218ac04e8aed19c61c1448b8519005e2b2424d843b08621cfc33d818d0a2e246c319877f1646233c3f681d502ba22f423480ff072919ee2e0809d15da338c3828917086614640178ac9093610c4282c0130a8a141434145c1813a2bb46718705122e14640178ac9093610c43e987d7081a17043a3873f0efe145c84945c1813a2bb428c802f1592338c382891708661f5c20687d309361afc3c789451302170400985451111170628c802f159202745768ce30e0a2fdc368843b02ae34bc86245198876338c219851900261704564865d205917062e084330a32004c0c68a8719c61c1415b89170e06253c04e8aed0d7e10c43c780370fa619ec48d8083011239443bf8901148e1d5440988e5218a0c6c27287c51b363b6233dc05b0c1e1f2c0b385ef0bda11fc2a787150a0625146f345c188661464009818d150e10ec6718705122e027457684310c5640b4564863709361a0a28cca870876338c28c8b230b8218ac317902d1591170628c8b2319c61c0c4a785bf0a8a10ec04e8aed188214cc3d68ac88a6710c46558e428a33338c2a28a87087610cc04e8aed08621fb46cc8ac90a3200dc3eb840d1236183c3e581670bde13d4688451999c6160c050809d0c56306c68885190a66229221dcce3086610ec3fc809d15da2b2420c80130a8a17041f687d70a0a10c43ea87810a2e158a2e0cce30e0a245c219843b0ff22b2420c801307da1f5c282809d15da1afc3c78981093619e2282c09d15da338c39b863919562a1c59184bd0a09126e76b831b11c910ee1f68ce30e0a0adc48b8433013a2bb435f878f0da20c8c24d8945130210ec58482210b82401c56445c1948e1d541f68431005e109454380130a8a42941e68cc08877291c3aa89010da20fb45768431031a10ec0178a87027a023419183a507562c241a687c5079a07bc078819d0bde17b423f891089372bb4368832307da10c424d8ac9005e109454380130a8a170409e834d074a0eac0ce87c50e3a17ba2e0c73f12f223e449e87470646360c5848221043a158c6a383cd0749126e19183ed0f9e10ec0c68e8916023b5c1e685628867338c3828917013a2bb435f84310f1e0b0c21983ed082e108c5648b010da20c8c784891b00b60f34744867888c72c043eb843119c61e3c31a891b00b638bc33d867888670b0c6718703129e1c1415b86dd087a027457684310e6e1704564849b0c562ad45438463164618d421986839236145e65288e488c7027c051910b0b12118c60d8dfd0a2e16d434185fc956b126c2e08ac90586338c382809d08621cdc31b862f0c72246c591860f08c61f2c1e6801a8937338c38286dd0b822b241618703129e0adc21e809d15da10c439b87d717ee103400d8463164616fc62084331235118e18487ed2216162424d900b03ba0e5423145c199c61c0c4a78737005e40b489a8a870c56159465b8b230b7e1702368ca010cf71cfc4fe4679928a401a219c5bf010602243198ab50fa6307c3bf8755148d10c63a98745148d0d662b0855d0bf902766718359013a2b240178cb7150e2c8c3048431205a3d6c86e4431868638ec606409d813a12ec1ac843302120d8c11f82b70da2310c21884a1174a04241b1821b06ba0d9467187370cf2223461e88e5232e0f4c02c86df165119e638085c50096096c7c184d2886710c41ac809d097a12845d28ce31a1a004c1b1835b058603ac622810106ca1b74382888d056e17140258f7109a6047c70e8527161a10ca218c359013a12f42508ba519c610c4686801306c60d6c16180eb188a04041b286dd0e0a223415b85c500963dc42698b010fae047c29390e3086705ac48d4431813a12ec25e87d70c5610c42778a870c5e19e4591443186b204241b1823f056e2e941ae83650fae18ac580821b031a1f3c2188c3d111a23946048e7315b20842218d19721ba3eec3e2852d19f90d6604e84bd19c60fb481991970862004c2198429159219ec38282b7122e0d6417490dd0f8a110a33dc09d206612f42188013086606cc5d284c119c61b5411f86790fe62e8a33cc10915b110c604e903307da0b0c1238431084e2b2436a835999c61c1448b91971f76437458087c50a5a435448d409d8e6e338c1ac90530cf22c8c2dd809d07da1b6c7278c8d20b6393233cc09d0b7616dc323867b05ba004a1acc359164619e42dd8e4f16ab191c32580128cf30d645918ba702121b6c727866796aa436a1acc359232e338c5378917056e2e941a185bf0cf22b2433385bb1c9e3032537c70514dd19e65d285bf06b2) (q (ReplayFast.packedGroup 6 0x421c5cb8ba117f22af460282d309463a745b08e2f059907960118b230866021c61584c103ca2b2412986e1148e24f44bc8e0100de2fe455e862f0c6a14344468ce10a2e0b4c16786cf08f61ca228bc43119c61e3c48d881b0c263b2a286c02316460794564843304a61b845238bf90c6a01bc04390030dba10c467180cf11ca43bc8898aed19663b5c2b1436d81c604ca1a3c4ad09321ba2067c5d100a6033c5e081d11b0a34b4009425383ca2b242608023164610f4219808718562ccc21891b100de094c52389790e8e2fe45cb8abd174218d41698e9d100e38bc443834710e9094e0118b2303ca2b24219806f09822ccc2188ce30f1e1cfc3aa898106da094c7b28bf30c2605b43e5436d80462c8c0f28ac9086601bc0438b330b8622344728cb3152a32a465586d11ec22bb2129c71900de094c31a8bf31036184c44891bc84a73104737867283cb338c3f481e5162a338c3f4843305e61f7a0f2c023164600bc543860919c61fa4219862b02ba15942ad82f3013a0c243e583bf1ae905766718737226a027632d8b8280471cdc67187ed02ba162c16d802300aa02748508c6706123f6c2e9869519f6076c009807d0ac233a20aec09d19c6253c32481e506220274315894f0c922b243eb83ed03ca338c3f68737214219fc235846d11ca0d941c4825315d9027667187ed0e6e05745ff836d013a004c0ea86e3077e1f2c3028d7c86db10cc2868cf7004622344a78ce302ba1fb41738311056e245c025836d04b514360ae8ce30fda1cdc2c5850d061e0a0a286cbff0fda027400981d517d21b8a16dc7ed06220b6a0aecce30fda1cdc0ae81e5129e162c6338ce302ba07944a787ed0505138e0438c2b086646c4599843112362a547c98a4685073f6c77b41e5810e400c48b8c2b159210cc15d82b70046223467187ed08621cdc26085c500961c3c0f282e7061e0c245c0825b04461ec415485650b12160c6dc807d00261acc0b0818d2125079667187ed0e6e1eca0aecce30fda10cc39b831102ba075414182db19ee079216dc58b0f7507961f68ce306222b243f68433010e30ac599873723621f543eb8abd210e26047aa90a111ae160c54380130c72105c3b081e4850705740ed81d519c60c4456480230fda1984219808718562ccc21882830b12162c2c1807d129e015c009829711ca04c416191b10576138c4c08a4705b60efc1ed8467152a0e242448aec85b7021c6158ac908660aec8d88b3319c60b6c46b8a8715ee143449a42db86221cdc16d826f04e607f41c4811115d91436564843316662bdc206840915da1b44282c38906d5138e39f8bf9157a2e844bc819f1d3a22ac21dc60f196110ce0438e2a8507338c18887372141057667183110fda0574235846d077e0d941c488e515da094c5f3869084a70efc18d8ac90cc22ccc2188ce30b12402c36884051bc21f2c088833b1d120aa40b9828282bb0fb467183111592008c44687ed010e30ac59987370faa2c048438f5521421cfc46b85831302293c543891315da2f3c472402399c61fb40118b49086618f4187860502ba2db4689415d810e338c39b815c8047077467187ed010e1cdc21d864f0612108c011825288771cdc67180870fda07742ea843b09c61a54277cc671fb5138e2ea87ed0b12162c2c1870f19ca1ecc187830900fa004c0d88cbe88772b2467187ed03ba18ac57d802288673f6c31e436d844a1502129d1350b16057638787b2813b160c71c408782ba0db40438ac9013a2bb4671919716460674368836f0b7202da0cec7e7186a1432043c15d232e0274576836f09c63eec0ae809d09c610c4580808700fe020448d408782ba0274271919715da0dbc0ce8f95010d06760ae809d09c6465c5768b2f16020dbc2188253123606745be88e484a7057404e919715da2cbc3158ce3058614141b68b2308663b8463940878862338c3c7815d232e0db45998a91112615ec41f880f115220d404e8aed165e18ac2718b010faa2c8c1b782530116021c76b878105aa0b2c3e08323064e0c945238d150886111c3fb814101d61f140e481130c7630742f8894f08ea1bdc26a4253813a2bb40ae9197165e18ac2718b0106da2c8c1b786bf166610c4671878f12363d940ce8f09088e3454193832504a629f44a74253807a203c548884d0fee224c117857b0e02094c269847309a90db60ae9197013a2bb41b7843108760db42778ac909c632ac5978fbb0faa2c04315891b05860b540098d15097a308a277c02f150e057424dd19708c718245b288e488770274576815d232e19841b790dd08c618245bc436d813a2bb40ae851706da223407f80a1232e2a84564843b165e2a1c3158adb097613ba1b6c09d15da057428b818d232e0dbc218836d038a1b445508ac909c62c3c7dd84470faa0b2c48d44338b7a1714446864b1b2105760ae8433197a2c8a219c43302ba338c39b851709362b2401787e91c4a2a1c3d8862b0c12358224dc6610866338c39b8519150e14e430285870caa2e2424d82851255161e04f81571c6617fa29cc519150e198421985390f96118c1df8419103914e621980a102ba02745768ce30e6e245c1b98311111a1ed412f8fb90b1a14e449545198a2e0274576843b8c5e18246208dcb0a6510ce219801302ba2d62219cce30e6e05747088b230a2e10ec5648433150e) (ReplayFast.packedGroup 6 0x24544e942219396088431582cd165e2772110c22101d61bb411282e906961efc56886ca85d30fb43f28cf08443272c112835107da33c416687e48023271c4e58367135a257446e89210022276c17489dd1aa640147d88b2f1d66234c5808fbb1f4618ac4e88ad901d60d341a887c1064e088440a8a7710762a443fd81410c1a13dc2f842e99396264c00889db059a2afc3f242cd8c56192446889d0802326b44e389cb06ce273c01789dd1aa6264c4ae8921157e0b3400889d1119a40444ec8da905d22732008c63f161603ac4c5834d002230ca174c04b038a398408f8121088a381417480ed01de05c440a8bba859b26b44e589cf005e277455f89c706ce0adc6a986bf1326257449085bd059a1c4c21889cd00961c0479c843308be0714730811f1c0a0ba4077888888bf171c4e844339396273c01789dd12ba237449082f520221dd43bb8d731dd638dc455881b077e203c6ae8542886336a42e689d920222742166c5bd139e00bc4ee86bf138e0d9c4d6895d11ba24844eb84510f021dfc6d489cd00961c043eb8f3921c63c6440388ab110e07142558121088a15bc63c42b78f9e354c3ea428394ba3aec52c42538c1e204a0e0c6490b6644147f341b98ee63c820aeccab1021008e01180871592338c0ae85c30381057601181b91646021c1668ac8804705744a7888d0bae008c8cb8253122e021c564815d129e338c39b82831646162c3f388e507a62d943028695036e112417387b68507008c8cb8087159200bc2318a8684a7008c8cb8087159200bc543825308c62c8a0dcc087159200bc54386090046465c5d98631010e2b240178a870c1206e4011919702ba2ccc2188ce30f1e0e140e28bb30c5a246c04086751f9a39ba129c0871592338c0ae894f0e121f9c2c58b3f0c9e1cdc2b582828373021c564802f150e008c63e9196810f008c8cb815d129e10cc0438c2b19c606e436e88d70e120aec54382b711a631f427141b982ba253c671845f1646162c01191970866021c615873703720adc48b900304a60aec27183ff1eca3e0422342538372245c0ae894f19c6117c591858b0046465c39b83d70f9605bc7c08448837306e4129445f8866008c8cb8b2d086201bc7e091b91235094e2198023232e2cb40438c2b166610c422f86e1148e25e48438747157a2fe460083ff04a6203c48d8e9d10aa153455386ce84a705744a78ce30046465c2188b330866117c3708a470e8e24f44bc8b2d17f246ec591858b0c560f5c3e586050c1e174c3468a8715ae094c842445f849e23940119197010e30ac21982bb23622cb4599843119c61e3c1e98b651e4a45ac1ff891b1036018c62a43738c8e414217fc64b182d094e0ae894f19c6162c02984f30932127417f838d04a6039c071807d046e0c3459042ff804623944bc893d232e2ccc5f78aec84a7338c0ae894f00a6162c65781d90a7a01f20aec2531592130404381310046465c2198c2b166646c40ae807f07fe45ac472415d8866008c8cb825315922cb42608087026230ac14591b10862246c02d83d70f96183c3098a87164622ac31f85c705fe36140dc815d1119094e1298b23059b192484a8ce284a700bc54380230935090636582d50d8d07961ff90d483832c8c0dfc649212905762e28023232e1f14260808702623c94615843323622ccc671878f05161f4c3bc90870fae1d541ff815d048206fc0b98b528373008c8cb837911c9057621984c1010e04c46158023232e0e1414591b10b8a2ccc2188ce30f1e26045238a9117e61c6442f83ff03721f5c5838446804710cc67181c10c56008c3f487e1162a0bca011c1c102ba155421980231646021c2188ac9059a38020aec1c10c5605740438c2b0866079467b86c70942094a166c7190c6a246c65988e484a73f7444641c1859a10cc0f28cf7129e021c6158ac9051610cc0f28cf700462c8c4a785bf18822b241298087185646c459981c115290b360f280231646253c2df808719c61cdc01787e9150e182433685650f621edc188870e83830574446802316461f5c65583ed1ae22bb20aec087185610cc0f28cf700462c8c4a785bf23622ccc6718737059a1cfc23d815d1592070462087d7152a14cc1f68e411eca3684576867319f2159446b845f0f621ed41da830f0612118449f8292838310cc0f28cf700462c8c4a785bf059a0574564873f08f6021c61591b11666338c39b862f0c6a2a1c54a88d70c2607043e5867502e215943da8311056e245c5a9415d804607944a7843319ee2c8c2df82cd0e7e11ec3aa843119c600bc3f48a8702ba18ac3188ef10da238bc85287e107da1084576837304562c220aec023164600bc0f2894f0b7e33e43e58ce30fd219b42b2815d1de21d8223dcb230866021c615828b094a15a456486c7005e155467c866c859b021c615843303ca33dc0118b23129e16fc8d88b33148e1d1c1298ac9005e2a1c30487cb08f60b34046862d1d8511ee523843303ca33dc0118b23129e094c564802f150e18243e583bf19c61fa47c98f1b056e2bb41888db0859b291c21981e519ee008c591894f0b7e094c564802f150e18243e58747010e30ac8d88b33059a340433742cd80462c8c0f2894f086633dc1298ac9086200bc5438ce30fd218ac3188ef1123638bc3684253948e1d1c4bc8433010e30ac59984310516))) (q (ReplayFast.packedGroup 6 0xdfc6538e1515f2102402c8d51080e04e48d8891d0e0a2e7a31dc7371992008a2e8c5830fda3b8c39b87b08b83179470a457b8622244c236857b03aa0b6c0098057211916e62c187b88b573b8c18e87c300b21c6c879458786fa04b41b489e713c2352c6f9456786221fb46f6433f820e034a14fc31d07920cfc3e5817300522fb42b380c1053e0dfc06d429f87921f2c771852d06f6010418e8827105a20d44028ea5053e38fc52683a9081217940a1456787922fb41bf831d0f863b8c011871307920cfc3e581730a5a159c0148bed07e201042c3893d1baa0df4877829f025a232c1d48a45017a1a8c3508d4c8b0f0f243e581731dc614b40148041063a3a942d54567863a0f2419f802917da010477187cb06fe14b40b980230ace1c4c2d543f180820f2418e8ee30f96327c194852d0b72183c1f88bed067e00a44028817105a216c2c343f18b720f241bd878f193e0ca43e58ee30a5a0104307802b102e216c1f885e510961d2418e87c303da22cc52645b987920dec3e58ee30a5a0ca402085b900561704127837d0422391c3308e148b8316e4771874907921f2c1948c9f0b8205a47b583f103d63cb442c45c180563b8c3a483c90f9614b41948c9f00820c744028817027220ec425885b0f86083c1f880c903d645822dcc3c90f963b8c2968329193e010418e8bed067e0dfc01481730b57201440b882d10b60d422c3c37f06a115ae1e487cb0c1e3b8c2968041063a15ac2dc43e19d1643ca1bdc31d06ee161c2d585c115a60f243e58e4700823b8c2968ab3055201a445a88130cc238541bd8949142a15b41f0875686f70f242c385ab0f9617047238041063a2b4c771852d15660aa440b885b193e0dec1f8c3c9063a0e947b582cf1d150dee2c385ab1dc60ddc2e08ab305520f243e58e47063a2b4c2968041100a20b440b885b0676327c1a886611c2a212c2f287c303da0dec1e485870b5617047718ab305521f2c723831d15a614b40208805105a205c42d833b193e0d4442581ed0dfa1d24548884f0d42283c6e382f5160611241f881171ad117067718379142a1d2450745b982721f0a2d5c39306ed16967a88d988adb01041e48ee30f96183c2b685a48b1b3b8c38980228adb14b402083c9063a15b42b587c28adb1a9c3a3856c8b0f06fc1bb457b88ce41cc0a7456f8baa26821bbc377005e0f2466e87ca8adb360c38d856e8ad717946cd81eb1ed50dde017804107920c742b5856d11e228ac1408cb31dc61f2c7528b910a5a2a4440b881310be216c415857b0fd212941bc833b06ee0d422bdcee300461cdc3ee83ed15d643ca2b7cd47075115b6017856b00820f2418e8ee30f963a94563852d0c1e24e447a881307c215b450643e187920c741bc83e116e515b647a89391e9e279c1b4811107c3374c1f0456b87923b8c3a48a3f158e28ca2b3cea50ea2292209cc2a9205e07b2020c0ad01560f24020896906f21122020c05f00b60204041805d00fe424c18e8ee30e9226141e487cb0c0a008c39b828112b2159c4ba860912e22ea466481390082428c397827705be0e8c5ad840512c104e61e4892b0a16027c1cc8e330cb217fc03b81391c46311c1ac89608acf1fb4041808100fe017c02d805d1eaa1cbc150870504ee25c45cf83a90d2e17943e145638e0a3d522a1c98d0a731dbc3cf450d86fa0da41bf895912c2255418884211bd907b635681ec86f70dec1e48d6d12762dd449e8df888f311dc23c43199da6004a150c70511ad07ee1e3915880e7297c29c8a4d14c21d24378843d14862634486895100e628a42ba850d13ba085c0fd8f8f1d822e4c15041fb8de21d245cd82cb0d2e1a645ef83290c22203c40287fd116e3af442182090f1a02cc0468fa1038e2c9a039c539149a290c5308a5f0e92277426086f1131a24340fd820900e6271210bc3db0c261f320fdc6b70d7a1f1c3e4869b0c2618441ec8c8a80e7298452f874913ba3b8c50384c118b228dc378821703f626ac6598ea50632150c35e8ab1091a295466c80728a87093c53089dd098210f44c6890d06fe3a943a486f117be1f24308833710260a84406866b1f390c665308a5f0e921bc44c6854283f7298452f874913ba3b8c50384c118b228dc378898d00a60e3c7af89f3219e0c6c752831901d602c410d81fb0a87296c8538f870d320ec210bc24f14c21d244ee8ee3140e316451b86f1087a263448685c31356014c1c78f5f13e6433c18d831901d602c410d81fb14b61f1c6598f870c2219a415041fb83f629545c4870717d507ee35f812711ae07f40fd821686331d244ee84c1131a2b0c18c8a548a83330c0da4539949a297c5308a1915022772299c56d0ed621ca1acc38916be0d74719891306b216ea28cc1d51305145e1da8429084e004a286ca5f173a290a27bc6ff05e21d445cd44e394661da451844a59416182450b449b94a629743b38a5888f73a4c5294463814608d4857446187b239a4755445f8baa10ce08082ff1b0e2d7c32380128863234c40d8f191cbd0d9e647895685431e643d082a105961ff21a8c0db00123c1a174d1291efe1ed2166cf7116623022110c62d0c0e159c33640118022276a077c7db0fba10b404e4011935a00444ea86ed138e08944c989cb06ce257446e89210442273c01789dd1aa60adc6148687165a3eec7d1835101de) (q (ReplayFast.packedGroup 6 0x174041805b00be2e7c26b8985008225b437580af0152033c26984a1080e25d40028961012a25640559093021618ac32485c7131a16dc0758b2f0fae047c4b483ed1a96255226bc04112da033c2038975015a02ac26b898d0c920e4c3f28c1312d1101e020896d0b7e34fc3158979021701044b680cf015202ac05786f709a612842d985cb021616ea020c04112fa025456089588083101c0204539800a258406783fb23a1101e05680ab015e101c4b28539130a1b943cf876f131a2ea420d87dd0fca1fac315898912ea18243384539812a25642868955019e02a4055856b01d6047c29c8cdb12e915ae05580af0ad625d429c86730c562b522b5c09519b62562286c3110a19101e20389888acf0f844b44539812a256418885bf0b8625b44aa850d871e2c821d2c0ad015e0e9226bc0ad015e1bac29c43e1819e47421d2c76f0dca1e7a1adc09900f90016002804192d2257406783e1131100160028975074a02544ac838912ba033c05480ab131201044b28b1b1ebe042e075810a800b02544ac838913120d6c4ae841508422594002898c86b702544ac835d06b60a64084823b0ccd0e9604a89590b7e25b48ec82a182023fc455d8d87034f158448940cf812a25641b282a112ea033c4b4838506de25544b083a50b7a16fc0d3896c874b033c4b4836f12c20e144aa82a112ea02ac0578e0d0ce5033e4c480cf130a0a844ba8365012a25644ae837f06d225544b083a509ae16f42df896d02022cec5388053095a0db226bc4d71752143473f40cf92ba0da44b0837f12aa3834150897512ba0dfc4aa836912c234fc04a89590b7e033c384896c819f02544ac85bf019e25b226bc60912150a862b582a109ae2552150c567012a25644ae837912d207741508985074a39fc286898d0fd610842d2450d812a256405480af0ede25f411f86db1632128438384d312d90e96378897885430d944ae837912d202544ac8083010201fc02f805b00ba0c443f68d4b08de14341f6841512260efc4c689650b720c7438282a121262e7c4b886971a7a0e942f487d68acf159c4b4837912b9159e2de809512b2159c4b685c512aa10cc2b545678ace15ae4b0836912b9159e04a895909ae25540298e5c89af0dfc4ae4407800e25721d4c3a912b90f861e98f24875301044b2435980461f1a04ac97912ba093c37c837d01290d466eb8988853f39ec17b416394c22a8c27440898112183c306881681131f2c3e383d70ea6205a003c37b0286001c70c89c4800f093c0b1856b02c6093c1bd8143053e00ac02083c9063a290c5638ee30f960aa42968805027220ec3e18089000e00240f58a8e84a712342d441698ba6389a0b1c37b07e2050c52f83c9063a1f2c71781691c8e290c1d2837f22da433c1f685671355050e0a183c9000a1f2c7f08d3302c6101c2c64143879200143e5831d049e050c0b48e47074a0d941bf8a6706f20fb46b789988287001477183c90f9614b414f82a90056010418e8805027220ec3e1808908120fd44968253000e002426b408987921f2c14f90f3212e07ac2f28006810b343436a4005811210f41e4831d0f960d44002861302d2391c1d2836507da35bc2c340059dc60f243e5852d053e0aa40158041063a201440988171076212442d835902c6093c09c87c3000a094c003800903d60e8c1d484090285001e14f8ee305520f243e5852d008200ac40b885b10262124402883b063a083c5c891590192050c045819707c100160028085000e24e41078ac7172217d21acc661080e15aa1a8c08907e22524459825306a20fc451f839906f63abc77183c90f9614b414f82a90056010418e8e1502e6117c8a7435187e222cc4a4825314660e641bd8eaf1dc60f243e5852d0c0a0a7c1548089021a00ac020831d196620144098817027220b442d87c30ada2e441a8914f02020d622b6c8490552083c004800d1031022614f802b07e201041e4831d011225244d388b31dc61f2c129837f194e35b4154852d100a204c2b68e1481130f240448163049e15ec2d58ac71272094a2d5c3c90f96058c1278ee30a5a0a7c154802b00820c744ce8a2b06fe329c6b68805102615b62b6883b10922e441078ca909ad15ee0448ee300461c4c2ed8163049e0f243e5852d053e0aa40158041063a15ec6f9833b1c8e201440b8139105a216c3e18351018215b22bdc0891dc61cdc1e487cb0c0a008c815816305420c4414f81fd071209b411b810706b115b677183c90f9614b414f82a900560fc4020831d06fe329c40288171c2a375441d885b040645646548142811302242b6866107920e643e584070af61636723856a8af71fb41b28df30af604b22b5c31d00820a7c01583c90f963b8c29681390f860aa440b885b0cc2385412985e5000e16348ac4407853e3b8c15483c90f9614b401583f100820a0402c837d212e391c6ea85c10b550226330829f00560fc402083c9063a3b8c3e5852d05520224140805906fa391c7448dd48113022448c899104a60a844ce4253853e3b8c15483c90f9614b401580410ad6094a044c29f1dc60aa41e487cb0a5a00ac020831d06fe329c2038e15102602242b5456d8cc217442a2829f00560fc402083c91dc61f2c29682a90c76101c48c899d0ada183c6ea8813041215aa203c29f1dc60aa41e487cb0a5a1b740158041063a) (ReplayFast.packedGroup 6 0x7023fdc3e106a102261d2818281030d240c1403980720202002c005011104e600281388fef00146ea47f1800a34e23f0c0051d311f7e01c80051e39157e01c80050abd10c601c8005086106e601c80050371057601c800502b90b1601c800505891f3601c80051bb11eee01c8005178d1eb600280391b011e9600280391b791de601c800510e91d5e002803917e5193601c80050c991d4600288c88e5300144a94491800a00e424844e5800a139238fc039000a2bca38ec039000a251a38dc039000a2452321c0050072190a386c005007245aa37fc005007222ba00bc005002d1ba60028f908dc700e480646d1800a1ff2367c0051b291b2e002803917dd0bb601c800505d91ace00280390f491a9e01c800511f51a1e0028efa876300141d8468380723ea20bfc03902fd19fe0028039115519ee0028039237519e60028039200d10060028039080119ae01c80051a8d19a600280391c89199e01c8ebc8cb300e40028f188c7700e40028daa8c4b001401c8e868beb001480045d18072001476c45c1800a00e47f645bd8072001469a45af8072366a2d5c00517ad029601c80a48b4b00144044591800a00e46aa458d807237922bdc005007235422b6c0051c2915ae01c80051c05159e01c8baa8aab00e46934541807238d229cc039000a34ea26bc00500723922268c0391005003e01c800e886700e4400440780721fea1f7c039000a35921f0c0390ffd0e9601c87f6870700e40028a7686a300e4002881e8693001401c881a862b00e4002880684b300e40028814812300e40028090849b001440241cd800a205a034c00500d107060028812832b00145484183800a203a0a4c00500722042090c00514f504764da8d8d1375033e383897a8153001401c832315062fdc2028d5b1dae3c242aa8d3b01220314061885b0f86311c1d5829d0e3d025616c8314808f00e401b8c411a4900fe1d183ab02ce065201dc1dd153500e601d8039012a2504490837d06d224748238924807700ec01f891c807702a449040399242253401d892d012a2504067891d008e00e44a480cf123a02544a0836911962492067c37d12621c047404039807224c2054c94d007624b404a8047128100e6490893d129a02a449c803b125a02544a08039123a033c023c007125200c402340cf8b8e00ec496836906fe249421989188073082401c40ad8c8e3b82041c02318b100e61be8038807b1bec5ce403b9242020c01d8951007a24e40678919070a02b2067c0951282172c6c38e3b00a100f601d8951012a25043248adf1dc204246ef8012807700ec48e8383007d00e601e80390e02096201fc93d0df23a04490403b807e2f4c48c803b124100fe49e809512820484490803b12320e3459c403b927a033c49886f706f200e401d803f015a171449c84d1023a123406a85c70b523be44a64121819e24c437b87cf012a250421e8039007e040448c8385015a171449c84d30aca12f408485b10b5e060c0098ed50fe1042e34681230b51033e04a9047128102a637d80a8815f1f743ed90a3013902b601c803b0b863622054c4c10b7e350a04cc56509a5025604a86e11279025601f803d163a24f2041c379008d02061928f3c80ff1c0c3dc82dd0fb9017e147828702a60524284807c80bb382c3e3405b8e9228b2028c09d20c1009e00280271cae0142020c005004e00e4549400580ba017c03f80810106016c84980050dee25b43708e6312f90016020821b019e00144b081cd1312010410d805d00be01fc040808300b6424c04c90a502162e5c4be853912d202b44c280af1f0e017402f807f0102020c02d909316d2181404a89590e0a010411c823d015225c45ab8e33153d02ae3f6846b0f7207541d440a980ba017c03f80810106016c8498b91012a25640028961019e02a40558fb312ea336c1f7896d12aa25742e283370241042e0568985013202bc4c681c112d20f841f6810b0082033c79283bf000a16441da41c18ff22632057c05d00be01fc040808300b6424c8528041043600144b080cf12ca0c8c4b1834f131a2ea40758adf12ea3ecc4c44099815a26140678041043600144b081c112d202bc0678041043600144b0809907da07361a5831b12b902660208099000a2bfc6b1824c8383033c020821b013200142c88961186e3c941f0834912c902660568985013225a429c810b13190266020821b000a25840678099015f25944b18b09131a0fb475f4099812a25643828311008a1b4c0208239047a447c805807d16ae40a404c8419039a3f0c2a040ad80ba017c03f80810106016c84980ad015e0d42085c041012a256411e821b000a258406780ad0156042c1f68447161225a420d89648217010482d87e4808302544ac80ad0106020403f805f00b602bc02e804102161b74382898506a2424a085c6d50083135c2b3804112da042c2e289550b7a01fc040805d0106016c02f8b9f080e25d40ee83a50c922b7c0e08ed117fe03fc1d4c58300250e9604a8959071e07744c683a5130a0c44237854320160ea44c445438c4a37c226bc04112da042c2e289550b7a01fc040805d0106016c02f8b9f0dd6101c4ba800512c202b405783ef130a135c4b481dd0a8607063f581c089af00144b083ed07f63fcc4c643ef87da02544ac8d4b12d20fec1f7898d033a2592085c07f0102)))) (q (q (ReplayFast.packedGroup 6 0x336c4db445d946a029451989cf08ba1624805897a88bb0efc22e873709b111761df80a5146628d43f687b708ba0c243e5860516aa1a42052ca35139e0e4c51b84e306520292271c3db07e3016c3e440a589c60b7447883f113f22bfc05287370e5a1cbc3b187cb077e0d6e1db805f851a0a1c02f80130a0e3bfc1ad476391e21d3c330856c8d4b0a34143818d0912004c4f285071dfe0d6c87040a58f1e273c21e86610f921f1c052876f0eea1ddc51786a50a4a1e744f284890122218c3b182f7020a1e823cec031136e1d8e37e8edb14591a9633088f11001029647887d30faa1a940ca80a51126023c73d879c8d4b1e3c29281050f31138e4e78a3113160ca464f83db09c502960cf8183032a0d2442f80a51fd2405414f451f8e461c94352851f0a9a205428044e394621e3c33088f109c62d8c3f088731459152e716811a88ab321c00942dd85ba074451a42dd939e28d416e84551466160c148897a88ab0e4c22a8a3685bb0e4c51b82dd1466115651a83ed139e198447883f113f21f5420a877713ca0c6c78487de85bb0e4c51b8a3505ba0fb44e7866121421cdc3b187d5082a279418d8f09195a1f7a148c41705210b7622a856505ba273c2a58583002610644bd8a348a9728b41738a33020a1e843a48a3488ab0b9c4e788f108aa28cc5168105146a1d243b1879b0f42105420d854b13ca28dc5ef832909120c6c6528ed70a4a020222ac45505ba193c4c6cf2f146d1156187845308aa3f6c348498b872628da401c699145a2e4c4788a3106b22e444018f8693130a9c1518b80930f076c4814985854e36fc2b6498198c60c0a138c69705761d5a0e8c981139d03e62eb817701f2074413849838d6e0ccc3e4498186fe26741b489e506f2282c1b28f5f12f525f65aa8e6a92f7001c4fc43f987f20e0a4bcc64f0fe925d63a4897194fe273a4b6cf2706a125a65f2832506951db63a48b631f0e33d434c876d0a52060c42a83e71e021c9c0f5827892cb2f94117495d92ba25861e989ce92bb273c34b86e50d6e1a5c51583d907b61b94478892f12ba2e6c1d8495d9d821b445c983b092b31e6c70786d092ab166c1da4953800e28d24a8c6ed145d253e75288f11d560d0419c87cb0f923e3c06a831b063e18142968a3313ca060c1d2894f0df21b844db88cb145d253e35c8f7d091a3c4c50d494d9ec226724a4c02f0787001c4e740f780a609bc1e182390026038c07b494786c2372c3bc404786c2011a057c5c7015e279c4f8802f010627924a2d15b032902be2e589950b8e02bc4f448e58c122f62057c9e7005e2794057862b11ca25144f748e593ce00bc4f287db13e21fa430488e4815f00bc4f2894713de27c43048c5917661cdc4f087e9015d251e01789e5128b31944f849418d2e2c74120881c927f123c35a41259a062f6c27f81248a83310433687c70f96150429385f4927b08ac1fb834a83731e4c0dc844388860644224493b87ae45fa463c74f118d198e1c38dc087e30fc431289ce81770dbc18d833b1e76309466b81c10176198a49cc36f07f63a3c59749319476170c2df89a31a3e2882496c24f200624b45228a530a5a0dd4104860511fa0f4c3aa83391d560d0418f83210d7203540b9848d038216a41f0848f0b922882496ca45125a08241ba8eab1d8124b61e98a52914f01a445386188897112c78f8e3892570c6c6e6492980ce08846da874b0ae6181c3d0866d0cea0b2c31881c505ee2496048886292430c44689491d92c6087405447a988ca1ea4234491b937a2fe44df40198c22006248cc8d31bee0d2248bc0bb0699074e1468d96826b1cbc7bf87b681fb074c07e8134922b20bc3168631070603cc6e649119c76027221bcc590f962d9421b90b6921718bc3eb803700de17b40cb8778920302f40b2814091f722f433848e5938e2d944f048df82a60eda46bc8d3119f00dc1c14237846e137a421c8430391232632c8182917b2c341a491c49087096442148af892a1ae244ac57700d22252455cfdb0b51113e16f844e8b3705ec00e44d189a2364a212c4250b3522a67b28566914b12dc62b413381c6266c099417781ce05da448c7bf063e0c8435c800f14c5223668780128ecf008c53f4177871e237a097c12f02ee034a362c74911b515f6003801a89e31a5c5da436d839a218a162c4b30b0213c215ac1c10b5e1f0a139c3d306823aac06a86b9091a1b12092c7671a0641246da879b058a2d1a07cc053071a03e4009823b04e60c1416e81251d6d09c607e8a7281f3014c1c6857d00fa261c24c8271046e03e41b6427184e20ad4139457d893a15f427948898c5e18ac4ce8d8713c901fe381807f206121d60bd8bbc8a3342842c185890a32004a425c613010121263ba8382903f3224368481d86a2214411640f783a603dc097481b895622141a84381870226a240bc1b31e9520561f381828cb7196c8284813814632ea408c86f0705061e2da81870c2d0d5e1ab80d2901f20ac0e0480981ce062a2efc1bd05d90a762e38a4080071b94001876f1f421f4a001cbad0dca2024567819f062a223c1c1876f1a0641243e487c702ea0a7428f85df032a000c28048098ede1e6c1638b96900f273477189f6900b14a44004803854e20060ba856c8fff275c1b489ec8e8f29342018a548e8b1d1c3a281828ffb17cc2f785af0c16) (q (ReplayFast.packedGroup 6 0x3e345164217946a002c5158e3100b628bc0058217145628dc31a8a35139e0ca47748cb3000e27e44788195070633144f280311ec226dc4ce80b71459085e51a89cf0016074402d8a2f01420a2c1948a2b196628dc00389f911e21f4c01b821719563d944f28e530ce62c9c01881c10f2a1e5c4db880d10a235a451680b7009d085e0058a3500b628bc050828b146e00dc4e78329145632cc47882170aaa0654308866c84cb106c3f24217801628ac51b8ee9119d04160a487d2814309fc0d9818d014218ac0058a3503a2016c51789cf087a28ac4788a2d020a001c4fc837b187608245188217146e3e343eb8dcf1d4a32cc3e98265039a1dd4431887705f6103c12b811104360efc6db86a686f709fc4db837b0cba28da1bdc9cf146a002c082800713f228b413f81b3031a0284315805b145e28ac4788f8d1d4a32cc3e9826503061dd41bd8a3306221c140228b5720161a9a082ca2d00b628bc08286f71b52286a13fc62b001628d40e8805b145e273c10b8a370cbe151425e8a2d04ca138c08286f709b2086c50d89e5181e2aea132c05b145e002c51a89cf145623c43eb87d305ae001c7528f8d196627e40e68195117e0e0c65589e500623d844db899d187602dc3c34217946a273c0038a2d013a108c161800b146a273c21e8a2b11e227e43fc8a33020a1d2410b8d63146209fc8588bf512b21dac3b6426389761b6c5ab826504c51bbe0b5833a8daf15543f8867280e301c401f46cd847e332c4898fa68d4f31b41db83b502a60a344b9464787da333c14845a38d921b3435084a880b7016c51a451fa2b60bda02dc9cf12f6002c0e889cf145623c402d851f146e32cc0378a2d1f1a3a943ab81950c6a32ac7b288930fae27941f6819b0b4619cc2bc8f61133a047c263804b187e30644db463b85a61de22d1c00b1456170c4a6451f80b6168a1f8c7710d4d016e1f8805b145a002c28f45b781da18ea2d8c40b1625168e0ad8a328a3f25745ea415b8fd2056c75c809c885b12f436b43c39d523d6c146809c86e30894377837109460e9419380f1069d0dee51886590fa5050e51a8143078627e41bd89ce8787050c1e1828f0836282c397873712e1050e0058a2b146e0f0c1f68a350faa1f5c580863503a20fb40058a2b11e2273c51681431d4a1c346598f8d13f2282c0ca84150706279418d8cac878728d41e18aff13f10a2e0058a2b0b7e2e2450d427f945a28c40118cf4816f3a9410481830166199c7c740a580463e92005c51f014a282c33088f1016e002c51b89cf146a0f4c4a989f904fe28cc3f385a313ca044418d8b650f9216c419d427f814a282c51a8975145902de0528a0b06f2273a043c5c516a5002e516827f13ca0294505866111e228d40e8890f0016273c54083d316ca29fc519852d119615b48eb89b6801728d40528a0b03a2002c50d86f7121e19844788a2f0d2e120414587191d36021c1df87cb016e15b41ff817307060d24445885d0b6e2ec44e74087946a28bc74d8a3303a2002c50d86f70e321a5c1458481014a282c48782c913f2021c33088f112c21f2c3e480b70ada1cdc1f683ff02c224ec1da838306920b9c143888b10ba01f42db8589049e1c3c3da439d85ea36bc1048c071c250b264a989ce84ff28d40528a0b07f623c41ce40b79b923eec13f856c8017029450588f10c8e28bc00580b7146628d41648a3714da0e7638689ce8593147c51a87e71dee18140528a0b12c21f2a05bc0a513ca0b2451b80a514160dbc28f8adf06e61f9407581af016e0e7421689f88657300c36642c994da2b3a005c647001628b45178a330a3e28d474d8a3712923d6c4fc400b945a147c51a81d1014a1e3c1a18647145e174c2608a0b0cc223c437086970f6e1f243e587550ea618142b68ef71f7605bc49d87e7059228dc15d83ff07ea0d44048887f10c6226c0058209139d002e13986b9092a002c006832b08f11ede0528a3512c2282a043ca2d014a282c330890f145a23c4518808706b22e444028cf480ff162c3f3807e8c8f147c5c445b78f961204487861505f224ea2d8c1730a5a0aa42b6451f8a3e18ac0528a0b16aa192451b85b114662cac5d689f91ac628c22d8c649146e0294505862b0b622cbc4f245b18b6e2d5428f85b120960d8c4db824712a116c62db85b109b228b22dbca350c9228dc0528a0b0c8e2d5428f862b0fae29b466889cf14fe16dc3ce828d00451e7628b859b8b360ef22dbc649146e28d40528a0b139e29fc39b851f16aa18ac3eb8a6d19a2191c825836306ba0e5c10d824705be173c51785170b6e2e5c66a8aef1461147e324898c89c71be437086f7136e28bc5608a1a89b31be437089b714de28ba22ec31b1dad0b763ea82cf0a3d029651a8661145a13642718a1b014a200c51840a5939e28d416e8a2d000e27e422e80a506b70ed4636835b0e5902964e782dd014a28cc51a84d908ba3a943f6866111e21cdc48187c90f8e076c2358311136e1d8e76d880089c7136422e80a5146628d40e887ed05ba273c33088f10b16336c4db8209000e30ec4fc8a311db63a94271876308d60b9c12b879d0e6e3ab440087c68f3b31b43d883b50e0628bc11289e520721dbe02f872c8ec70294519858b0fda076c0ea89030026319c03e85071531138e3f68309089a261c85044d9814a28cc37b86f91436) (ReplayFast.packedGroup 6 0x281452589f100ee165c2ca832313b60f04371436f820230c40178d87168a1f647de82af06c50c5e0aa8737037e007c017800b08560c5c1b78413140910ae1448a40862f0fb43f2862b02aa007c017800b062e28144688996862f0fb43f2809d058618ac0df801f0e6e240c0b0843d005e002c1f9842b1212292c5298d49135206843708697070a2ecc55886070ce62dfc0c18317069110ae0178c590015104e21e8fa51bb50dbe0aa8737037e007c017800b05133e9462c89fa82ab1cdc00f81bf005e002c14480ef0f46240c0aa8aa102c21cdc0df801f005e1e3c5208a4b13e20dbc0728a5286df24241cc802f0016276c1b3c36f0dc23fe434b86b706363b04101820b0f8629e449e85970b5e101c41c886103820be430391bf0a3a2ddc48a8295828217ba144c43d09f1039621b80e482f702743ec8c8682ab3d6c1e188750139007e01787130f1e007c0aa815b141e285c2528295051228440bd86e10d2e23a4017800b0f9e2784533831b0f961f1c1ed83d90ea6060c0e087c3116e16bc1148c75163a154c656878885130a540ad801f051218ac7ad87e513c2299c1f6842f0636333a144c295005e05540ad84a5142e23a400f839900160a243e085971b5228242df87cb077e0f6c1ec8c590786169439b866f13c2299c41a872d031e050427a85ee851300bc0aa815b094a0a24005429582b6272a144c2890e6e1cb427a85ea8513316450b417b96da0f0a0aac1bf02b6283200fc15b003d01de52989f11a6e292a00fc1bf005e28342529185142d007600f842b005e0554855817b003a166c03b8b05230e2d6c3b54077805e10ac00f817b003a166c0aa90ab0512104c03b907c851310ac0bd81550ed501de017800b082601dc3278d9c82f700bc00f842b01461e7416f8f5b051209dc7b781552156002c821864918561fd4209918720fa1e2c3e38609154905560aa819d005e002c7b787e90525055600f8155033a03ac215802f0016242452c8a4b160a276c5208a530dc21dbc0518f6f0f3a1fa47ad82df0512285c3158379020e04042d6847106ce26a46a487950b86181430586070b522fd408d848d0306035c35c8203074905564888f5a803f3d6c00f842b06c6091c04e401f8ede10ac1ae8363005e028c04f8f6f02aa0a5416f8f5b076a0ef422d817b072e335400f80e3005e2f4c2e58649097e238c31484db0b511e564d48a411766285c3f484132156461a3c5cc2b0e4626fc5238ec113ad0076791801d12a90a4e01184f880ef316405a401d9e460a4c03b801c8edf02747ad476d8ede1cba3b5c7dd12f21f92392c31511811c7e3f386908bf70a3421385fa84a3094444146fd8c661c7a353c66b0cf51a96017800a8bbf070c2ef467b8ffa181c2f7465d9dd6111c58088d3108510de1468ed30d0a1cd21f5cc65086e283a0c4c18907d5166e0fc859b190114e68358d0489f331643e489d107a62832044c4ff09f20222110c69911760704110874109f21e2c39042c9820e0d8a131c3791db9028642a83e704f23c04392405b84123b04608833902e21ca2005c05b1416273c51a8b6500b6282c4e78379146a02845188a2d150228cc16489f907a6098c3e7800b0fe628ac47886130c2224e44f2866914fe243c7e083fd0e6e060c33d83490fa61e0c51788cb1da6447c3968313026a1ecc3818fb88143273c0508a3489c714ac3674357818a14e20f7c22d03de00345bd40f587a22e147f780f4825704046c285bb097640fc6b78363188604ac1ab81531a1912ae05f8916872b2c0419180a9001214e21bdc3f51d1e2caa145c6fd04b909fe13d803e84c7098c4e7400f801e2082131ca35146e028402d8a0b07a61f2439b8a3112a627e41318ed30139098e0058a2b00b6282c5b286110c260f4c4a989f911e23d6c4f28af10175074604e87e482870c841f040a18e26016c50583d3150e1f2202dc9cf146a028400389f900b6099451b405b946a050c51889cf03a2016c517800713f209fc22e826284ff002c5158a3500b628bc4e78143196623c451880191cce065400389f9042e32ac131c9e5006226dc8588a2c842f041431983828287273c51a800b00b628bc050828b000e27e421e8a2b11e21c4c1328a371966085c519827f09c61f241df83d9039a065445f81430aaa0dec1c1856b0cf216ac2a28b0f021a0fb41a186a7036e1ea4131839486f7016c51780a1139e28d400581d1000e27e41328217146628b4478827f145632cc51b84e30f920f640e0888506f6023c01b86651b52286c37b845d13ca222401884ab136d155631a88810fa5050e51a81d100b602844e7800713f2099451b84e30f920efc0a182170e261cb4397805f0d4a40e44f2831b1dae3ac433c44e3939e28d42718ea51459138e4e78a350016074402d8a2f01420a2c00389f904ca28dc10b87370e5a0dec0a1872f0d4a017c76987c5145609fc6598713087a23c40e081cd032a1fdc428887709c60e0c2b586790a8a2c3c6b683ed081e25cc0db894f036a082410180eb045e02c2271c9cf146a074402d8a2f0142001c4fc8265042e28cc3968a371b52286c14286f7136e13661048dce86f709fc02d8a2f0142273c51a800b03a20a2c00389f904ca28ac6598a3711e20d843e387cb1b961cdc15583bf0e5a1cbc0ca828f0706017c81c845d13c909fe51a800b1456))) (q (ReplayFast.packedGroup 6 0xf564e984eb13960c9c4e8802f13b6417c4e483718c9202b45508f4900250c9e33083270ac22762193c4eb0cc200e4352829313b504f6775813c83d315d42df8b270b26341c0de8349027b1ca45cd40f18b7e15d459385dd0ce900be4e9802f007227644ed874909d6272c4ea86e11b5a23743528bdf15161824306860f00ee24bc35a87c90a8e451c1ea819503060e0c078813d05be0dc47ba89c6827b27544e986e1005e00e44ec89db0e921a945ef807717ca30fc25086491ddd03c60e0887f0b3a125400682de805f274c27589cb0d4a00bc07889db0bae008c2cd40f193ae27544e986e11b5a23744ec8d171dfa100c54581e9125e01845c68aab17b62ebc10684ff108a213442a8349074a08b413c813d07e6165c19384ab01e2032a017c4eb005d175e4eb8a8d13b516b634f8f4520d9169634f877b1589166e3e3819d00ed164e2ba86731af2177a275c4eb0ac2056c4ec45878252352c69844239a621fac2118305096515864e889d30d4a31944ed44eb957e3a52259c3651d8a04a21f2c37f0e16001c4d4430d8f36149c3cf40f7913212cc2c584eb061a0f9407b442d8e0a08fc216455d9396007c5348d3306fe0a244cc41d983b2139434642fd89b60c5a14fc29f05f90186031806080030c7c000407b8f8201ea2acc8ff0ed9000e39d80028aaf176c32f45158bb614520afc5db02bd002e300800a8aa717fc005415982b2002a297c6210015148e311800a82a30544005415782ae002a289c65500151446322800a8a17190400544e78c7e002a272c61f0015138630e800a89b7186c00544d58a22002a258c65100151296289800a8923142c005406180c21d42000c00109c9118e0d08cf288bb0da422e445b9c421eb221bc0a314d510be7c686b28857316c2c9441386f22efa1c3cd1b19dd0dde3808662810f0e1c043436f8e02367a1afc3790b0d0c96016849084bf1c1c12f42df80561ba2162cb5521b50abe20e8f5282ef175c0bb428f8e060b1209cc02b02710a0604f846283db174c60a41b38baa32fa02fc28f00bd04c615481ec820313040984035807200d200fcd3314d20d94157837906fe266400f8b95142101365ec8b270c26184419480371eca15aa00fc01f055e0de41bf8999141a34cc5348ff105020fb4080401f855e0de41bf89991a6629a41b2801f009a0dac7f881b3050101364fa8007142d007e1578379142e0c9402682af06f2283416f8a090b7e0dfc534800713ea007c8b6804717f218142528a1320d62daa00fc01f00390c96157837906fe26647068a68809b0abc1bc837f133229a4706804c862f17f4005404d94d20abc1bc837f13320b7c5048a15141a15d42df86eb1a662c9c0db804d0942134c02485cb17710136157837905be28245068a150b7e1bac5938d33049e0dfc4748bd902de01340c8899914d20404140404d8aea071c41f8841101a01347ef84d50ace148c3b9894485bf0abc1bc837f133234cc68f8a68855f34cc53489cb070a264c55f8ff0836706cc2b0896a820334cc534823b020216ec82d8e3322da2b9c00542ad8c06002a144ce6b16aa08ec140402f93960e144c98a69005e39ac315864922da38243e9402f805e002c4e889d70512139c53482ad18e245b2156c01d055d00be4eb89cb070a264c2738d3314d200bc8b68e0902023d7468f89cd0dd631bc5d0428993b60de450b428182020e341af426f8dca1b220ccc28d1a5504fe5428a5c81cb09bc1c78056818f3f0401b834880f717ac2f88199018d01de4ed860913a100e609f807b01de0e6403b824f01ca06fc00f802f00161c4c3c78281087a29a4017800b051200e451d905913a90a264e3905913cd00e621e802f001613e43e7871300721f2c304860f0c1a337447a89d10eaa374c18d8005038222fc1444039887a00bc00587cf0e260efc1e990b707ae0f5446e8dad0ea61b8400281c1117e0a24192803902f61ba43f28f7d085e196c4e642898dc21f0c49e85af045231d461f85530f110a0621e8a69121229045258a5313e2276c370869706361f0c53c8ffb0b2e24f40e283d106ce1b3c30391bf0a4214ac35c82030b5e101c41c8861122a0be433d8b77028107162cb831b0222080c2d788611136070c0e286e2827f1e3c0df801f01ca01dc389824f005e002c1408909140a29045258a5313b60c741e0869706f20cec3e18a791ff62dcc2cb82030b5e0e9442c8861104e456444d81c5027d0a0621e82ae80f701dc7ad85fb013901de03d80771ac60a220fcca052172292a03bc07b00ee428a03dc0e5013a1f940fc8281002606bc03d84e10e1d01ee0fc8077003e10f401782ad1f7a01ec2978cba855b01dc396428181ca01dc00f843d096215742ac870f0e621ed4156881283f302743f281f9051210bc03b801f087a1cb488f8280851306fc0aa801e8503155c40941f981ca1c3c04e914081cb01dc01781f911fe3b4c550809d205203947ad88a10db507e603b872d0e5e00bc1408b1105be07e403d8fbd0da61c141448248855f00bc0059147158e27ec1bb89d0851302747b187e4850306fc00f8f3302ab10f4017800b02aa451c8c28ac719ba27ec4dc828113a105565028a4b138624dc4ed4077805e1d740aa807705c21e8c34282af0da901de0aa89030eba1d6c39b81bf003e0c5c0868161005e002c1b782891212) (q (ReplayFast.packedGroup 6 0xda409489d10b7e43e4384850d02ee36a41a38c51086a07d404f899b01c63f6215ec5750a3e1b9a13acd8f0cd9062e09480cb1a6229a41b2873703160c441b489db04ea274462f846e84eb34c40658369014a277453481290316276c46e90ef06ca0c4413a90f90dee1cdc086824f087a16fc02387c70f923e3430983bf057a123c1af89030ffe3e1c15382df0382002440c8bfa86bf075c55f87a8857b1ad435e869d054e0b7a07dc6d301f616d213ac0530e123e6c15e8274866b1ddc17b432da0de02720c5c0cb1a620da4052832d18f63e22070c1510776062c07084a500150cb687c80cb06d2237469880a513ba23bc1d990ef0e6e093c534843d13b60ccc4e885d506ca29a469883b301960da405289dd13b610f4127873721de23bc46e90f9066627440ee832d066a1f4c3ea8a830c560fb44e4868d0a761d948058c84866b3c7c71e87d507da3212196d0f9076634c40658369014a27743bb89db11ba23bc8778737049e29a421e87c70f9205d40c087a10e6e34c40658369014a27741d989db0f920efc3e3860514d210f412790ef11de237419989d103ba1d7c85f83650aca0cb414b83a700fa272429a853f0e6a2ab42ea828d0b521a340718cc311190cb6292856502ea18144e881dd13ba237421e868717ee18ac196868c83030a8c368829f1726124c42f869d03021af2199c575007a1e843bb8bdf0c26184436882a30f910cb603685cf13a10c2e29d858e80db15d437d866113b61fbc3d082e700d9064626a8316830b1cb43ff415f89c2135428583168197057c87c89c7025229a41b290ef0dee061418583b306be433c0c881dd08320fb423282e713e21d2475280cb0fa21e6a0fbcb55015a22b2065c9f10e921bdc47087a10ae207dc01b833506660cb41ed85ab0d6e060c0cb819b0f7a032c333441986be433c3eb862b06160ecc87789f10e920d7c8638191219e061409489c714d2334c3ff8419031a3b8c2e78c1b13be16cc2da899b097a0a44636441986160ecc1af90cf138e057c87c90ef13e23a944708d31049e29a421e87d50eee2c041a4885d07061d2437b829f0f4215c40ca83db0f91064618583b306be433c0c2815f21f243bc37b89c706fe2384698824f14d20d944f3819113e21f5c3a48f8d1d4a32cc31a87cd030506461f685750b7e1bdc21e836117b22c9c0db816f0322119417387a10f3e1d343a587770dad0d8631a86330fa21e7c8ad8e7b124a0a7a1afc9f10d4a0c2c1d9818521de04a44e38a6906ca31944f381dd0fd611a420d81f70792277a185c18521de271c6988a6906ca0c4418589f300721fa43ff84670836277c78189f08617057c87c812906ca06145348d31062211bc4f385bf138e0dfc21e830b13e2001c4ef804706c20d7c0a8880886c329a421e89c706fe04a41b281851a620c4423789e702be43e42df89f1008e075c1af40478c5e1824023435fa1de057c87c812906ca06145348d31062211bc4f389c7061627c420c85bf06fe32cc21e8f8d11c23a940ca883f184e38141b0835f15f510660af90f90dee271c39b89030f921ffc1998f8686c343bc0af90f902520d940c28a691a620c4423789e7138e0c2c4f8800713be16fc1bf8cb3087a3e344708ea5032a20fc6138e0506be19cc2b287b50e0a27ac5fc87ff076a0a1c146807d03c2124418b435f91c218ac31a83170eae0a144f5430ba1de057c87c812906ca06145348d31062211bc4f385bf138e2384302830b036e381433786750c6a15944f88ea50f8e32cc39b8757166e27aa185d0ef02be43e40948365030a29a4698831108de279c2df89c706fe238421e846507da27c45808361000e3e3475287c719660d642b589df0e6e1d5c16188ff083227ac81482f38e0a1b4a0c2d0ef138e04a46988a69077e061418589ef0e0a27ac21289e706be0bcc86789f117ce077457d862b1e510bce0948a6903ba108c32782f30b06112c38f430b877e07dc8774185877e43bc18590ef1a6229a418889c713e210944f3835f0fda16e41488184884b27c41df89c714d22e443ff80070f961f244ef86050c121cdc80584910e66002a185c3b303ef31744f8415f83ee057c18590c687d31354396430b98f634c20fbca691a6204a41b287090a1a014c188827503ea271c7cd8ff503ee143402983110e1209d40fa853d0b02097c75389f1076a061600389de82bf04a46988a6906ca057c18887090a1a1fa42128b4f193a25bc0a78f5482bf061409440d382be034a0c2c6a5030a279c1d989f10c122f7c87741859a62014c534836503ba17642ef85eb026e15fc2c285fd13e61fac25984690616061480583e88bfb177c2fe8d308bd704a42ef8d310bb217ac86785fda0d231ec4f545eb825229a4211864f1da115fe6988a6903ba31ec4f5857f156e17aa2bfca690afe0bcc2f5d069219d177e0948d3114d2161c8998899102e14322edc1510015175e7328bac86fb0df4096459d93e20074502435da31a420c1ae44e582b2154a270c4e109ca01f22cdc1570a22154a072c5830a161a4204dc31101ca026a2c9c62f0a81158627a83168a8f1f543c084ff9f822c041c144b182ae0eda0f0c5130962004a0d6c91303c1057e0d6815e837b16bc0e04081838606f404043d59afe26a2052c32713a20f544ec819d139200e427589cb014a276a1f9cecd0ed5) (ReplayFast.packedGroup 6 0x27148588a5a8bcb1f0c104869900561ae45f6833d09260f1c4078a9c8bc718cc236c77f0fa502262ca8597080e0fbc04482850cf5018634b806112b21ad220fc1d5083e11b22c0c29108d514ce0a88536831f14cc39c889f04061bc45fa86990636360c6a785970b02063a20cc5c30de2360c4948d4f0b2e16bc1d281c110f610642ba84948bc315d418d86f1007a1e846568d1d0da1177e7b089fa8bbb37d440e45d992260d722e7c9b9137e2eb43b4911b170e1ce4774862f007a2aba2dcc6050aa501c66d189631ab60c8c202807088af07840c8c19108ad163e2d98587931e0c5a288c9a70b8628fa278d0eb0259134615789c081db13c44f740a992c613446ad80ed01510e7e38885e0853714440f141eb8ed22e645c3911b19a62eb45558d4f03d60b3c14d839f0c9913c64ec84f114a115865d6911b0c5615820c3c0ad0b8e2e240c3418f880e161c318818f0cdd161e417838301e624aa2c2c21b181d16062ee85e50bc636fc000867a8af3082c1e7895a850b18b4142455d906a2e3a103ca890af100b61fd87c30d2e1572015c699040d00a6016802900563da446e457f91aa23722b8cb871e02446a2b4c31d07823a345b94567919634ca2aec8d30a873b5c33c453da10a154a29dc369051234ca29ac19f0c75147e27385b289c3139c2da44b5896a393c27045118b9a1b7453284b50f5d119e1cb835c888f111c7e38444861b0c34233437586ea082474f82330de913b60f8822c88170d2402d881d17ca102c7a344e196aa29f225cc31f1039034625a8a7d01a22d52259c5710a5a1e8224cc1430671122e1048dba85db0bb4394879a88d314440094467912a1e7a22bc01302ae154a229c013051a109c48344518e4a1e1a225c31d078e1bba219c81b0acd050e18f8142884b3cec17c43a3860e408a09dc3c1063a29e43e18b7306762edc1d185970bd204ec2f281eb176610cc4168a9c83f70c742d7866b10b207ec0e04423838613b2092c203024910663058ec888170f4439443f995862e2425a8b4102122e9c5b78557020e01546734079894a01e2110c69906361f0c5fa84471e6e088469443f794721bdc50e43b3840616ba080c101127d0e160518556801712442ac800a86f327342e2899286d315741c285f886bf0de42ae42b788a20ada103c743040d0d162b4862d0ce50b1e3e085f0840f081c35b4221858e08842d78969043a1d041b682f8860b07742ea8542846f2b2453f8a6082070cec1a08bb102060c6c0fe89c5046e27ca179c6970ee22b12142c631070509b61fb83f8834f361c6b781a717a501e624c8aca804300845f18aad00f21452135c7270e461dfc280405784d609b4384805684bf12e40ac4231894a1cb20fbcb1f18ea128425183a50172129453a848a83eb1c14491418b98ea062c35083e0831731d436486c704561c720bbc5cf1da60e9a07fc5cf074d032e76988ff0e5a135425284910522004c80588de813f1ddc424406d998a32ac42487d2808f032c1b480ff1392027c6988a6902ee0a4425e82f30462032c1b480ff139229a40bb829103ea43e40fb89d10b7e02944ee89db031604a4086843d06ca0ecc036804707d23332118c0cb06d229a40bb809f03ea43e40fb89d11a6202944ee818b049e10f422b845304620ecc37d825f21dd08c638287b282ef07d487c80cb06d207dc4e885bf1a6202944ee89db013e05dc1df818b02520434534843d06ca08c423384650fde06dc38287b5050a159402386750ce618143158316846307d487c80cb06d207dc4e885bf1a6202944ed8177077e29a41b282e706220ecc3f786fb0aea11a43d081b70f8a19d20fbc0cb06d203fc4e4809f02ee0efc698812914d20d940ee85d50462119418281f6846302b414841f59a6231ec04f40ff81960da405289dd080a03fc0948d31013e1c140658369014a27743eb862b0b9603ea07fc0cb06d202944ee8405013e062c09481f513a21f545fb84510c56175405685b30b6a12ec07f9123133507d61d980cb06d2276c05289dd11ba331437e8bf6813f032c1b480a513ba275404f83b31bd643bc1a28c4c813f032c1b489d5013e1b84877409f81960da405289dd13aa027c3ff8e09068a2bd204fd0ef1a62032c1b480a513ba05dc1df8365025229a4188846f13a223740c5810d087a027c4ed804709021c640378cab069207d41184345868a1f52118c7c70462184c153856a83eb23743aa818302c20f344e481858e5a447c248807c82ef032c1b488dd014a27740bb90ef081627440c289d50f0a1e0c4ed84810f921f2c65587551095061620590ef03ea34c40658369014a27741278a6918f643e40c2835f0765061687780cb06d234c4534818b18f60a144ed8b910309102e0658369081629a455f8586881743bc0658369076631744ed43a796aa22b21afc43d13a2097e46e89db0e920cca0fac6dd01960da40c581291a6229a487788ef0dee1b8418887b521f227542c0825e82ef05dc0658369014a27743e986dd01960da4094862b0b9643bc37080fb13a905de09481770baa29a40ee80cb06d202944ee89db0fa61f545f3862b07da1a342c38565076637bc877417781960da44ed80cb06d202944ee89d11506272446e818b0f921f2c3ea87d31956181403b8613081618ac31983490e8a154c2ac87fe813f34c453483110196))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c1538ea31f0e27244eb80450f7201f42c181db0b01037e0ca8687109e0c8c20289631dae25a4117409580560c4421e870500aa271c4ee89d311ba276c39b87530f6a159449189d100ee18bc3e58bf70ce205b42fa402b80aa271c4ee89d311ba276c4d686f900561d245ef82010f9205d404a890f17c22cbc33287e0812b276c5ef89ad0e921f240ba88dd13ba080466286f9007e19843088ee9195608441a8868710fe0a9c27b8c4e807f05d43a4828f0f7e1a6434e8f090c4220dc42b886911161854033827b07ba101401f8d5a8057274c4d686f900aa271c4ee88dd13b6276404a802b1396354c4878b2f200a1f545808fbb0c56031c3e387c9225618148a3855302a203746df828f032a13fc1ad82c308ad03761d48b4c818f1afc39b80230e7e1d4c0c188b70f0e0b0c76b8c33030a148c0c8402b812a27644e989ad0df201544e389dd11ba276c35f843d01321f1c3e48605077e05d4063821113a227243088cab0d0e0a9c0158dcf13ae19e41f680cb1206054476f85da818f276c4e987c9077e1be43e389d911ba1afc33087ed051e1efc5a686991e123b5c33c83ed080a2724065911f0962240c0af801303b6113204cc9c713a6276c35f873700461cfc06589c9186610147848542812b27644e989ad0df201544ee88dd13b61afc04a89cb1aa60044487824711a602b45808fbb1b5203fc4e682c30cf20d2434c8b93030502564ec89d3135a1be402a89c713ba23744ed843d012a1f1c3e48c590c0a01dc306860f007627342e38099052e0a9c751802b00d60a8c10c86bd1392275c10d8b8109be12346db899301c616a204cc0990d0d025621e89d3135a01544e389dd11ba276c01187550ea602543e580c7042227442fa862f195631040b680370b7e23ea063c9d90e6e10f446e89db0cc21fb431489cd015a031c1e6816d02e2272404381771325031e2fa809980be247204ac9d90e6e10f44d689c711ba276c30287c500ee1824307803b0382273441580ad00be264c06f891d02ee052a02fc5c50096037202ac9dd13a6276c02a874917be18143e483bf02ea017c04a8099228e15844eb8abf076a0a3422b409993b61d243e486f111ba00c44e48e7d01321bf4774842f0fad026601889c91cfa276c1e5843d049e05d43a488dd0fc21e8482381811399025637888dd13b6189430689c90062272c4878b4311a60654310405f93b6274c02a8bdf0e921f240ba86f113ba23744d6820100be272c624890f17c2231c3ba81830fc21994063405f93b623744e989dd00aa26b41008bdf0e921f240ba83bf0c0a1e3c21e80990fde08444e88ef50c22105481c83b50d0e15840ab8151012a0a5c4eb807d035a032c636805f0a7e097a04cc9db11ba274c4d6820117be1d243e481750de21e3c330828b139a1c4412a80671bf61dd404c425597be05d43a486f110021f8429484b30d7a095463f84ce8517276c46e85fd04032f7c3a487c902ea3cfc3128c650c1a02643438183028f2d0c469834881331bc415382f10d7a1e8414584c917b901564e989d900aa1be446589ac80ab27644658055139627644ee89d313b61afc04c821113a23bd412381470f920efc1008abf083e0eda100c9ad13b6275c1ad820117910d6e4ed890f1f1a23743e38613030606547e089d7090a178c2a3865907fa02820a3c9db0e6e008c76983e90ab22b94009919b12ae06141188146848f27447e089db00ee18bc6028ae71f661f2c01b8451088237fa04cc05513b227744e988dd13b6198404c87c70f920efc8a38247051e2d3455f8d63223e12c40af8012848f05d44ed91471396243c4ec88dd0c1a060c2e380ad05fe004c1618247084e10c46db90570042275a04cc66113b627744e980551396243c4ec88dd0e6e008c39f875307160fa457280990ada1f2c8c283bf06b502664ed81611f76061404c42e98b161c0c174438b9396277435f88d30b8e02b417f801305863b4c33c809987ea272202ac9d913a6232c4d686f9087a27644ee89d311ba276c4d680550422274477a8f8d082a02643e387c918b2184c1df8687076e00ac0a883a913ad02664ed87370046032c2ac807716da40e202ac9ad13b2274c46e89db0cc202643e387c90c0a05d401d89cd19ca0154147838b13260de431686bd1702124c151856c87171fb41c581dd0baa1f8c07280fd002518b60ba82a70d5e1f846dc428f82ea261435b4055939a05d4330843d11ba276c3068e5d13260de4025898901b900ee38185d3007633ec02a828f18a60c24009409993b21fb44d687370c5233944e685c7015a397417f910d13260de400984a10096026488540dd832a070441f882b03960372314c58b0e061ec2311c31b1e123314310c383013e2c346f7461f9ec226822d1c6e70b450da66088503017a18e42f9430d808e0da46178d32811f023c73d830c8c3b260481c45df8bbe267a2adc7050fd20c4481187b90ab61f6a30dc7ed03ba1f8c4be45b982c210ec1ed890309ce1f2c2ac85b88c0700e41ac45cd8aa6107e0a883a99206156211dc5cd0b163bdc34a868116a9015e3f683110712107c02b823b07524282300c9c7008e17342c589dd0cc2139c89981d91aa6240c3ef8f09030a30ca2ffc00713f9136622e84d9135d17f62738a7c8b030f8c2c045f98e1a27d22f5ca0f0ece292a2f4ca61149a) (q (ReplayFast.packedGroup 6 0x4a010c0150042298448689c51a36082421d8ea51db607340e0886310fe00b453f8ec10f8e1af462c8c4f1cea1efc302848d1486012c608803f9356035421f402d94c22714752890d1db610ec0e08209005a28641e9827316ca374c19c86090d72050c521848f0ba628a2016ca61138a30ec52d8a5f0e6e1cb427a8edb1d4a243421d81cd10c6082421e8e75005a36a4514402d9db63a9421d824d1076070400382091efa012c0a1800118220ce42d787c5171d008600a803f005a00841aa86f9023a04ac0668a7f1365057e14b820b04963f6c75580d504a61aea095cc59137103365f8803a80431afc3e386050c12001c7108a7f0f921bfc1df806b137226c44d989c1137e1fb401d85c7015a008407b85b30b6a1a2c25d80cd0b12127c2d440f78fda47045aa406b8f8e183c710860d1d4a070443f81cd10c6214c0c1819514fe0824760800d1b9e1ef4333848915d20e0c05e8637192100b601f80151212297454b89c321f6461c35e87bd0f7e2c1434c869d0d3612346088ead01aa0efc0b8815f00d6285c0fc802d04c6447c4f88183074a035c4d480f702562f4c25e8cc30aad01ae06a89c3087a01ac04a415f8926052e6d48a2680d70efc54b89c30d7e0a5c1e2806b0432281410d84df01ee29043178c0515ce00dc1f6814b13e21224228854f1e1e17ca0a5d0390db60d8c6b181a9205103de3308fdb053a16a204ac171121207340c1885b10da0e941ef80bd00b20eac3ea82d104f500fe00a803f01ee02543a987550d7e001c21d8029039a06540c18863107e20d40a583d30cd22d9446986cb07da0ff430483830a8a18dc3e9854f02be26bc44d81c9021a119a0afc20917620ce448087c10be5052e3aa87530876070443f81cd10c6214c4d9800d08ba031a07bc03f002a242454b89c321f6285c0fc839911a6038c05f80df0132070c015862f0ce219bc01b85bf117902fe50b8f95017e35aa071c0650a5614b429086b91ed21ef434e869b171e17c441c80bd07c102fe50b89c3152e1cdc14b87431f2a239c10c8a5907da086c26f86db1ece415a04cc8d31212026406f83d11ba62ec419c86b9017e05940b587c1063e0b1c22285ed08ea0ff431b87fa81bf234c48486cf0306196446184308133242401588a6807f1cdc00a86bf087a025401f80290132008c39f87550ea6001c21d84d9032a031c4d789b109123b4c47f85590cf20e0c12483ed0a8a2c3431b801301be26e43048dcb0ce2170c3f840df9b6e2d540ea8fc30369031e3aa843b0ea6073443182fb038221fc42981950e7e082400682570222122410e87c5070616bc31b85d0813300a421e86bf21f627c418d84890132084452080170c5e1d04295852d0ba21ef435c409993e22ba408881710556122422e89c314ba10f439b86bf00aa010c51387410a56149c52c867906de443c4d480ad02ed02561aa80499b52047201fc343087a1cdc00a86bf005200fc21d80230e7e1d543a98007039a0704429886310ee22fc43f800d009226e43178ae70aaa2bf2024c049138100361048dcf05f6095c119800d00021a745c088ae80931fb44d884150ab23b4c396903921c21464283845906b900fe0148343087a43ec01f804904222904502862f15ce00dc4a38f61034101264e18a5d087a1cdc0248055144e339404a8043054a2e047364095812a0d040b680871cd9025606a80d9135217546e840558fda1c0c01d858b1c0e3f6a024c7ed13861cdc29585270c52289c672836f1cd9010e52e86cf039a070434c88630d7239d424680490086289c7be804b0286179400b40438e063b9a01fd0fb13862974014843d0e6e14b4015803f0422290450280170c5e301457387c1064200dc02a8a590d9e23fc2ac8ed3054a1cb487082570a0e142410d80130086167a02ac62f0bc61c542de403f805614b430286610076289c7be8619114e228c1558498805705cc0ba8340802b1afc4ed88dd13a6277402a89c70056093c04a878f0e922f7c30287c9013200fc21e8b2f056e451c31583170aa6064424884a502a205642ac801500f900fe04c8bdf0e921f240ba8cc50de200fc19986111956037c31082a710fa313a04ccbdf0e921f240ba8cc50de23cfc3068099032a037c469862081332f7c3068cc50e921bc415382a31f0e2a2c3cd87bd0f7e1a6c784862106a221bc2c688510a0630e41a5834f0fa2350204ac02b049e01544ee89d3012a02646a980c70dee27344e589c71cca2cba06ec5d30b161c1402980f7113213cc24e807d03b206cc76a8cb8818f272c4ec89c713a623744ed8fbb121e2cbc3ea8b010c56031c3e38969225618144e4855302a203746df82df0d6d02664ec8705049e274c18880990dee27646d489cc813310f44ec89c713a623744ed86bf01321f1c3e4860502ea038c4e886111956037c14b82a71d463e1c35b89c913ae1efc0228ed7019601f433c81510bb60fb4395853681c7276c3e483bf0f8e27644e988dd0d7e19843f6828f0f7e2d3434c8f091dae011433c865300fa0fb464b409593b200ac127805513a602546a989cb138e277446e89db0d7e091c4878b2f0faa00142e3862b10a616d40758d15069a0b540f8822e812b00ac382824f00aa271c4ee89d313b60c4404a80e30dee27343e38cdb00ed038e21e88dd13b61afc3e380770c1a183c3f687c901be) (ReplayFast.packedGroup 6 0xf640e688631b52287c0f88a47020a022c244808705f627a419b8b810c3d041652587c907b21f1c309861111f2178c082814905ba424a043cf650912021c30f89e881cb26ec52588f90cc2136c3f6803b143e001c4fe80fb0f8e1f241df83d907b620043f0852906de26840ee863d01ca113423440fb8e6e032c0114049887a008400a86bf01f601241aa8a5d120a3abc4e08a3f041230ec752816f1966373c52b8183039a070445b886310fe155473a80cb0e6e36bc62784cb02e5012607d8211004200540d481c903b201240fac7c71c423a943e48da902de0f6c690856d038208242df887f189d07666d4811d1b5207243e386050f920f6c1ec843d0d7e00a40b781cd038201a40c1856d10b622fc43f888f0396076435b8f870f7e199c2aa833d01ae15ac1618dcf0036115c4df41d98412080c73981d903e3032c22b875b1206105c146853283b312144df86af091e178c135850104f21e0455441cba24a313a0e4c7370046032c00d41a98422008400a8a97138643ec50281a9230e2c140d9c0cb1206148c0d6d09108ad06a65028909087a1cdc0658a590e82005c6d48a271efa0606484843d0636050c4f888611ec226a40258b81054a39d20b9c04b0ad505be7c68edb137103ee01084db01f61fb401d84e70b8e16cc2da815f8d1618f434784bb0b12076c24f86170b5103ee0108661002a0d5452e89051d5e270410486ff1d4a3b6c52b80cb0e6e1f1c016c02b0ad9008600a8021005a292c07d8a0f02be416451c415f81be292207dc021005a29243828a4d14960c4406f8a390c5e2b8450f85bf015502a6525843b0f8e399c22e84890c1a424c31b846c805b00840168a6114be00d401180a914c2316452140a9802a00d452d890d14c2198406880fb145100b60168021002a001c054815f0e0a037c3f984f905261cdc21c87b082d73ee4396415f9d4a10ec4828a03142a0f4c53f866911a642f439b875307da0ff47f58ed3032a0e0c11f854521060d8a06fc5c701bd052e50980fb8dee1bfa06fc70511621b4c7668c0b20522d547e185b4819b282436589e2815300b400a8ea50876001c01080a9019a24145018a3f006218243178f8d13de00dc0ca848918f60e0c51285bf1b9503360548705062203346d483f7008a3162066c31111961c140548ea5087600a46d480450f8e1f2462c91270c1a0efc4f386ff032a0c6c22e8489147a0e0c3238ecd15fe15145ab816e808b1cdc01187b5008a356436940ab98b2182439b827481533a9405586dd0dee0a6c21d88cb06221fb405487c70f9218341df8cdb11da201c4f181950306117424483830a8a18dc14887d308d619640ed89231206288a055c6611d4a10ec00386bf00521bfc0558a0314ae00c44f7845d091219e41f680ad0b8e03343e387c90c0a0efc0688bc31ac60edc1d38486819b1cdc3a98ed3032a004c5aa83830b6616d431b84bb20d63f0a055c3110fda02a43e387c90c1a0efc66d8195015a171c055862b0c6e18e42da838316a20b0c00940ab86221c143eb83ed1246302c05590ed047a026a054c7050e6e248a016c021002a00b40548a1714ba033438280df14823acc57389f107da08fc5ab8c0b0591037e46987050b8e02b445880d102d6289c315863701f616d44d480eb0b8a2e1406f814b0706116c1908597016635b405c87c303fa0f0411c8b0509be28120a5c2c308ba004c08489f081bf0f3c0af40a994ba02a4066c6f7029502a652e8021119627c400a845d09120c6c0168705121202a4520862f15ce30145fb83ed221e2d5c60580b9019a289c2df8d7902e6037c305866f02da1bba0b9ca5d0e0a302c35f820b17ea3ab422883bf1d9a15140b7c8df0025037e22d824d03060e0c41d86670a9e050435b82030cf503366d48a5c81531174244831b14ba242412786bf03ea03347ed82970eba2c1452c86b70f86360c10185af015221641a8827909fa1c9a066ca5d0fda1984188870519b60a7405688b111ee16a406a833b1daa0efc0098b5516a216d2016c021002a00b406f87f3148218bc50b873714ba1c143d8816f15ce159406683ed1ad6342c625838d1351037e06f86f701a2289a06fc661142e2974382816f053a0344513816b0c5616cc07d85b5094226a407585c5170a037c2958527099905ae597816a819b14b4066416f8af205ae46589f0819b285c52e80df07a205bc22288cb1ad500b652e8737119627c40fa8a410c5e0c6c188843d0e0a242460287b509122fdc2b28da9144e16fc6bc866d002e182c10588c90d9d008600a80211496293401680cd02cb29fc50740ff80c608141778b8b0682112419081c91fca036a066ca49149603fc08e80cd0257316451c40cd819a292a07fc43d1376292452588f9000e1f1c4fe86050c1218343078a390f9200ec1df83d9143e07340ca8863107e072c05680ff1342012c04383371ce903fe3f681dd089a03fa016ca490092292452580230e261cdc4dd88f9000e27f42ac843b0e5e1cb40168a0f216e2d9433486050c1218341f68a390fee3f3410282ef05d2255c12e83411cb616a408b856e805b292c01187371492001c4fe872d09ea1cbc21d911f0ab23b4c38988f90d7e00b451c86090c5e30146848ae70f9617bc01b87f7077e065c228851b2072151428a844f1b6d00b65248fdb0fda171c0568b551f32))) (q (ReplayFast.packedGroup 6 0x292c52c911b175a179c0f540498042289c52580190f1e078c79f8661002a1afc38889c321f637a47798a5900920e0450b810d05ea104c5a188d3073a1bd432e83510e960fec428800104650126330829d015a22c43d78291008a27c408883bf076e0ed46368153051a40a2022c2ff010900d6378803480430344260866100321e3c00a82bf10663cfc010843b065200d44dd80451a32017450790b7088618345a19092808b27f447c832908763cfc2608661087a011402487c70c1a065444985770f32027c24484b513d1012647c878f0e6e1d3c7698183032a224c2bb8d5706920634244801313d231dc2ac850721c1011647c878f148e42ac6e18bad19a602a404786390ef100d6194843b1e7e2a043a48bdf1c4218340e681950382218c449887f0aee313c6f787a104120cd2010c019057e3cfc26080150d7e242452589c321f600845a182f511a60d4412e834907062034428804f0166163402d87c106360dd2010ca4b00320afc00a89c31de643ec3c788330ba600848c38daf1d5a1ef43df869d0d36123460880d502e216a43028fdb052e0f7c04a88670a3a1572010c9090e96005c18d84b513e1006600a8021008a298452f8a4d121a012452180cd14521bdc0038ea51966281c0458705006a232c52d8cff046e27cc34c80191f0e123c50c831b0f86060c0fe820301360e9410d80c50161022e5308a4d1d4a1bdc4868a5f138a17a41048edb1efa07340e0814310c60ce41e98a191cea022c87a40cd808a36a452f4049808a24345268a5f14c2008400a866109b6012451486f7000e1bfc7528a0714b6021c01a8737138a1f243b187c6809300840228a5f14c2012401a8cdb01ba008c1d040498042136c0228a5f14c2005401d8a1901b229fa022c021002a01140248a4b1492283c85b80cd14721f245b2873700460dec07d89fc819b292c85b801509b61f2439b8123004501260228021002a012452e8a1507a6033451f87cb0c0a0dec3e48a030e6e039401140cd94ba00540228a1507a6008426d80070f9242f45018737010d02861f48318809301240228021002a1c1409a80df0fe636a40a580a1019a240c291843708ad03360b587b081430e646d4802302a21f242bf814907a60f641ed80cd1426278437b8f871f1a31ac2f1831b1dae057410180a103050546382823f023210b41d18012829700544658b4b0afe001c2fc41498f9215fc1e9814b0199037626d859b0e0a03742e9858b0292142c009823d060e1ed4465839116ba43b20a4c4db0a7a1a3209ac0490e0a011400a8a1711961b5459a89f08233055c08485130852068c0da40bf942e281487f831d07823004595811903ca0b2c3d2885d084901260228021002a01245258a49141e29fc52581350fe602fa09aca4b00461cdc26d8123810e17fa024c045004200540248a5d1d5e28541e98a7f0f961cdc011860501cb3b4c22b4049808a008400a86bf01ca1fcc02480bf1b52047407081f50f8e1f24308861307a60f6471089b30306082461d8dcf1d8222dc3338555016615aa05fc73700461cbc39680bf0e063ee44798134817f1cbc32987b305b20c4a024c021008a03941088015152e43ec5028049230e3ab458283bf01f6240c2918151118a115a024ca9701ca08445028a17148243ec4e18909002a1cdc05f8da9144e3df407d8a590e8201244f88d6b15d2117425584ff1e6e170207dced3030a148c22b4049944e16fc50b8fc121f6270c48480491c1a00dc3e98fc10bc6135c015855e81cb005433085fd09ce02b42e3811d0b6616d425d80e501f6036407040fb83f2285a072c4db09ca154c18b81571cb644dc2d4848702460c02070c7c71c4229fc75287c90ec626ca06cc4db0e6e008c2be808787d208c476988ff08d21392024ca2721f6270c484839713520f5416680d9043616444b3404580420054024808711f2292c52487050622232c4f480df147236a402287c91dc60f641ed89fd0f8e32ac22e86050c2207c40ca8217148d021e0248021002a021c07080e5147e03ec48286bf000e3a947c68cb30f8e280c0ca8605006227bc655845d042e19e452b83ed08ae0a3477240fb8e6e008c00380cb140503960438705062236a402280e51b52232c3828ea50f8e3e34659860501f60c6c655845d15ba060c0ca821716ae302c05c86670f86208c23b86b50dee201c0f88a2281f71f1c3028cb31f1a3a9400388e10db2278c0c181f10dee21541f389ed22121a647c385e3091e3c04390820304d61e0413c40e591ea0fdc3e386050dfe449c0f88a3c81c300540108049010e093c52e8a41119627c40708da9144e1bdc22e8cab0d7e039450281b3160a296435b86b517ea178c101848f09260e0c42b886f04f209aa072c40512c62c044b4896c81c300840248015010e297446589f1148236a451386f708ba32ac39b831b14ba1c14484824f087a1afc0708a05019629643a085e3002e02440fe820310a6026c117823d047202c41a581e101d60fb42dd84bb0dbe40a2070c45d150610145808679072a0d245fa874116ea060a045c0cb0eb6240c805852303ae0382043c66109b6021c06f89050bfa139c05685c70a3e078c25d80070dfe280c52b829115fe1392043c0df14b901260108015009229244dd80e5042227f45258a4901f628e447c843d0f8e181430886130f92) (q (ReplayFast.packedGroup 6 0x27cc42e834b016221940cd8410807f29840038a0706522434378878f00e6198437f8bdf0c0a2a0450c87490d7e060c01f89c5006227cc024c31b0092207c3cd4049839a22fc65686d119061e3201fc90d041236bc760848d0f7e199c60880b3007d008600c801500420124026824f00ce01c403680790dba2b840c94079947223e40038329196627f47748079143e15d4053808b0f8e29fc5cd86110da101b600a8019004201240268067049e2a04378874917be001c33e83290f920f6c63d80811f1a0ccc0e6819513ee28244318031053e278c3d0866500d9020619487490de22a041279127141a1f840188def0f42279c3bb8775053e122449240718f1e42ac0388a39148e370c01e85d7143d01c63c790ab049e2a043788bdf00e2184430980070cfa0ca477481cd00d20654431888f053e15c43d08a130cca01b40424067809a01240108019002a024c03381930bfe136c2cd80ce80cf024c47c80810042136c330804d049e012400c8015000e0ca44fe859b01421cdc3e38a7f0f92283c1ed80310fc227a4889879900ce1e82049c02101021984026824f009200643c7801515021bc43a48bdf0cfa0ca43e4828f07b620043f0851b0a5237bc3d086bd0eee1dd4173829f03fa250c42e84a509aa0d24333818d091202e400991a505ca451c20e86d88103005400c802100920134330807111f21e3c6e180810bfa064a040c78f21561f1c3cc85250652200485e40718f1e42ac1278a810de22f7c003867d065242f414788010dfe1efc2928a131bde1e8404280678eee1dd414f8f0912490136024802100321e3c00a82bf10660ca40338081009a26ec51c89fd19663ba403c8a1f0aea355c04587c70c2201c4849408b8e6e1d3c0454079947201e473280370fae41ac1f68159076e0efc3e587c90c221cdc045d093031a0282026c08100ce005400c8049057e0ca43c7883300422a043a48bdf02de38843e4860510020f6c0e0819510fe022c0e585bf066600f405b809f0c6a0132045c16f0982313c1048e7308ae42444d9408180ce005400c8049057e0ca4010878f215602d41ac867d196618440e0806910fe223c0408a470bae024a040cee919660ca42e785710412373c62790a500e315d42df86352345019e02480210032005433084db00ce1984194878f1066020447c89fd0b36028439b8a7f0f8e1f2450788010a3601c2040c661057e0ca43c788330e922f7c71080e10f92200428d8edb1362032c038c9430eca135414882b280cf0afc194878f215642f41ac867d07b620043f085290f3212146e14049804200643c780150d7e2424525917301161c4c0248a411dd202041278c7b144e31840338a1716863f04048834910a6216c022807113e235ac18d8ecf027a1f543c9896480e308fc08c8ccb08a5019e1278ee9121210f436689f106363314784809104b2214c431883b00e2281404a87a1053e018c03385e0812b1cdc06540818032292c0248a411dd21e3c8b98909002a08444e190fb1bd20254513871118c216fc6ab80a90da6128437984d3019a285c17a84131f82020422483d1008103366ab8909087a3d844f8831b1e120444574838302e2065400b8de28153289c4e183d5159a118a04ac0190f1e37a4010808b17122b0c0f08dc505c6358a024c0190042022c3c780490982136c330829d09ce138418b85530922396c243842b0215022e525878f14b241dc141911b175a334c167854d1e86067c4084049804217f45134045942e281487f85688043006400a8021008a01240458a390c1218bc5ec8c7b143d022e54086f10e922f7c04d86090c1e23d45068329224e0654018862313cd012615f8f3f013610ec194808b0e92388463280490dfe060c02d89b88117026c47c8a39032a18243178c0518b2027c3c886888093319401a4045804200643c780151212292c8b98a41180a3cfc317919f0eee2964022824f18f6289c5ec8b2703d2182c3038f65142e0d2439486cd0bc227c2022ca410c5e24243c786bf138637a48358045144e2f646308b2703d2182c7b28432808b2e2456183f903620e143d5402180321e3c00a802103c63cfc024800708760ca404d804511f2287c4fe8183012a022c0a38a0e8117171c3c7808a808b011412780190f1e00840f1804901360054194843b000e198454087491c421f2437f8195077e217c14f879b013e063424486390fae0fb405489f51426278457f80ad0a2e0a3416240a9810a171c366808b13bd0216500803113d9011602480190f1e00840f180150e2201145408084808b00643c780210e22012404d8015065210ec79f88f90306171c3d7804513d2444c6628f090691026e3a78f8a812b23e43c78a472156370c85e80a9175a334c39e90250c7239ec2d54085865210ec79f86610e922f7c01a8e210c1a1bfc0ca818310be016c14f879b0b8e1ebc04f8045091226ba02dc3e71c4208247608dcf1efa1ef43df866706d20d22024c01900423cfc33080151496289c024805b142e104c5a188d306a20e0c418829d010a0fec5978ae31849021648489f1047e30bc4d485c50db603d425086f30329016e00c878f0042016c0248661053a1b344f8808501162812047cb550b65022e0568bc301160c2c1488d6302fa25fc009408b815a3b4c0bb872f16aa061c14388aa810b101444e87d680b7) (ReplayFast.packedGroup 6 0x14650889bd125a2d92021cea52006209433087ed00a21a5c15d848100d6010c3878e110e6e240c3e38ab10f9205842b68203065e0ad2035c5c71d4a06340ea864b0eae1a3c21d84da80a310f43c79003104a001c4de89ff0412373c028805589b606b2028c0c700d5004601f8029002a400c7c488dd13ba36b44ea89ad09022d9c38c80551392171c02889cb0022019c036c4db09ce163a033c91918fa060a008c9cb13ba0aec38c89ad16ce2374389805f138e354c008918b165e3eec30086390e35017e2e382ff06e6114a028c5c7002a27543f6803b00a21c3c4a584a1039e402c07b85b280b31fb426d859b1dee05a428586810025015601489dd002a36b480189d505761c644d68b67090223747c4803f0e260e646af89c700a2272c8a3911707ea07947dd871a80a326b446e8661002a10f43f680430e1e33944e681cf1cba264c02f8161120606ac03e40438fda00ea01fc029002a1984021803e809316bc4304043804630ac8018ec111b21bfc4df403f804600544ee89d513ae26b461084030fa61e2c111821f1ff2249c3e48aa90faa0e6c326403b8476404c2c584ef047500c652c8a5317a21d0470d890902c611cc0c0889080530054529869714c243ec4e189db1212400c33091871c363f4415d802900622974459847b1bba2b3c6268bcb0fa611cc0cf864308161de2018c71314a6270c87d8e1b0a561a5c15d8fd10e6e276c330878f0062281401d8a17007e234c26d8086807f0c5445a8759079e0bbc7e6824b01fe045c12e403b93b6270c52990fb1c3614ac389878f0062281439b8909087a005c18d89f1082a171c17f88ff1ac60b12018c909007e369c367402994a6386c295869714c20aec7e88aa314b21f4c3ea8bc504261ce40cf80590ef2026433f4021940a10f4484818101c6005a00cc7030b1600ec02a8fdb05721ee200ac019002a00a43528a4b004228e430480a50f961f1c00390b70e6e01b44fe4029802a1a9400c8a4b0042020c51c40218032005452580a5000e0dc44fe4019802a029435287cf0d7e00643c786f10052008454087490136001c1948c6508761f2437f81c103060efc43f8043141a449c51e841b18da014412780310092279a028c9b904123b04627866709820e7a021c39306e227d2010c0190de200a43c78015014a1a940108a410086093c028806705c225dc12287f5144e27c421e85bf063601c425084bd0de6331c2f087e50c1623aa038c6db219a086c04e8c9a80cf1c4c52086f10f1e1a9439b874b0e9a1cb439784f504ee0b844bb82450fea289c4f8843d18c216fc18d80670f7a1654078807103f601b450240718406009400081f3022e086c7ea84d280cf0c6c2df8e9f0f861a6c3568dd30d562ba400b84cd02e21a9c3358551032a10041d54051849e1bc43c786a521562c1452c90770d6e01345fa82030f8210644d48c7b185e289c4f885bf031d010e01080190de21e3c00a80a50d4a270c87d8ef314b2010c8c387bf1822035412289f100ce339438880a90daa2d5c2e580510582090c8378beb025e034a033cac30b0a2ae2021c0a513863bcc52c878f0e6e1cbc122844f0daa2ae43884021802a02941c98a1715be0dc412280eb179a420200cc0210032005405286a5000e019c5018a3f0c1231645b2807106b100860108019002a029402186dd00f2078c03f839314fe285203fc6a50e6e008c39683931d9a033c88883f30da6193c0d284af03da145203cc0150032010c37b80210072067401188070f92336c8a340438cc2029400380290dfe010c1b88a028043006400a802100f2019c1aa40798042006400a80a50d4a001c03389c1140628fc61d860918b2295c5b280718e6e2854036ced3013a0992033c6a50072008c1498c590ff2449a010c01500420d5408e839300fd00863308019002a029400380290dfe008453f804307262852021c039033a2802010c737004600e41c989c114062854769872f04121564139895f0ed60eb458b80ae803300540528a5d00722c1400c81bf00860082026c7c31a7a0c6c2ce4021804229041278a5d0072296448486a50d6a1adc5fa8203009a28143fc801d142e27c418d8d830f8616bc0e283d112ee07042498a26809b093c52e89090d4a34f42d7886112ee156c5138a1709260f040e0844b11350086520802100871bdc4bb8a268043297439b8021142e00e452c87430e82093c48486a50f9e1afc0218a05003a27c418d8d830f8607141e8824d03820654416887f0b5e080c01280010d72108c2e1849504420d14136404394ba1cdc0108a17007229643a1824f12121a9418e8d3d0782360c0e2824513e100863f485628033005452e8039160a02944e190fb230e0064010803f140a1fe400e8a1713e20f44088403f878e385a010ca97014a297401c8b0521f6270c35c8a59230e1d0c3a089090d4a09340e0882d10fe008400e89f106362ba46c187c3153a12542d7821d181100864848a5d0072296458291870e821d0c0e0887f049a20b40e68863152e029487d89c30d721a940aa8a051cea0c7469e8c111b06415454e40199386297401c8a590e861d0454b8909033a28140fc8e17078e010a00ac6bf002a00640108a61149a2a04378874917be286400383290f92281c1ed803f0a4a14a476d8dbf1bde1e8435e89c50f7e0b2c128803105ee)))) (q (q (ReplayFast.packedGroup 6 0xa652982bb06a2214418a888f14b22a8c63881ef172d008652986971a7a1f0c502831b13e20e2420a8cdf06d6402458d821b0212100c0098aa3002f2294246854914e90046530801514a61b840028fd10d2e0aec52089db121210f43c789c321f6461c108907f0cae1cdc2958017063627c40188011083e4384297800a8023242421e852b002e0c843e0862f15ce16f423a80211121001600a8661000a1a9405280110dc200a4021882500b610ec02880551d4a285453f87530382171c7ba82730766011202dc015000a029400886e10052010c41286970d4a297432485c715be16cc07584a1163e09046bd877107da06bc61289f11eea377c8658a05228a079c1f78d3c80ab1b84003882514061b8402840458d8a03b2021c393000900a60df80048023294c0088a5115020e4c508401194a600e4011815b14fe2842002c661002a00441278029000a29947c48825008a014452f805900864132028c6971d4a1d245ef88db024e1f246df820302ea06f44004043808a198453288250dfe001c8738e9b14ae0154532800721ce3a94412843b008609c2022c66114ca209437f800721ce3a941278a5114aa293c540874917be41343e48175008a15b414787e10a361e8414f894310ba129426a866705222bfc05c404594a22f7c53287490f9205d452a8a81209a001c8738ea5104a093c04d81cd032a218c14f879b013e010e0c68639091214e486385050589001601480110cc2005402180050dc21a5c412853100a2277450c8007046e29fc5b28a070ea61814022841f0ada166c2a98ca50a1627cc2fd8012808b1b8453f8753000e281c1e986970a6210ec0e085c704e6080c2d787c306360cc44f9810305fe0112028c6e10f1e093c330805109b601644e580070dfe27d4509859b083e154c315850b0fae074c00940598dc23f4424086970a6201647b283ff1f760db422340598dc21a5c15d8fd104e202441eb88630cee1f2a028c6e10d2e0aec7e884810a6219840368067139627d437f843b14261d5c0c68639091241ac4f080458bf60b12002c0430052005452a801513aa28441e988fd0cc2001c5c88ea514fe2d944ff8a4f0e6e1d4c002856d02c20612002c01513aa28441e98b91149e001c4ff8a7f0f1e171c00281450d62017c4af89ea800b3a9447e8a7f0ea610ec126883b000a22fc0e0819507a6374c5c8800704e6080c38685af03ca0ff43e18b9f0642050c31b87d31102050446b84fb0be5010e02189dd008a00440148311000e281c03580588087016c3708045002200a400a8cdb104a010c37086970a620aec18887ed00da014421d87570c721f5c1f6801b00d601c685085190b12470a028c06d0dc21a5c15d8cdb139201441bc899300d601e4038875680f3171c30787cb077e05c40b680f70a9501c618887ed0c721f5c28c840d0bf6271a036c06d079a1372036cea30dc21a5c15d84810eae15ec49a405b805200544ea80450022001c4ff806b000e016c4ff406b8b8e240c31381db07c603dc3d3405b862201663f68ed30a3101463f6805080af171c157808e80a32484182900a808b00a4011801518561fb400886610b8e011437087c70c0a20947fc8ab11b7e1f2424682a710020efc0ba85a91242323c02883bf0dc209c431c8bf90fae3ac43b04045802a293c4ea88fd00220c44022802880a3277437f8a5a808b198437f86dd18a60512021c4db09ce161c016403f8d2e1b84484831506a222d40a187c31ff616bc10180e9156100b62e3851e8053005452986970dc229844ed89090022093c3308fd1057600a40168a17007e297423d8acf189a1f4c0cf83fb0972102a01fca170e26276c3c7803f0086136c27385cd017d010e50b87130d2e1b8415d8fd113b624244698351012216bc42d87c3008a0c6c19089f112821c7402f8a26807f1a5c3708909063e080c012826306722ac435c817109c500b63308a530dc2298401485c7005a297423d8c95123d00b62e38035144e01b43c7871314a61a5c37082bb1fa200fc55886b91efa1cdc295802d031a122431c80431c2227c43eb826704c210248048a04805b242418a8351116a050c016403f8f1e1c4c52986970dc224240fe8203008609641a8803f107616bc03284931b7e1f0c69e807b0a421ad2021c3110fda122431c89f10fae0a241c4805707da1d6c0a7403f8416080c529869712120c541a888b50b5e1d643e18101028500d63f6823b20260b6a016cffb0eb100a65308aa302c61f4c250862b053a16ca008c011007e00a400a9003005a271410480351432171c139403594aa2714104812714be2f4439b8e1b20063b6c0038a071d4a209421e87ed006a10ec0ca885f0b8e00ec73a870f1452384426282ff070d00d626d80590b361c3c708402d8052004400a8ea52006209401f87130cc2010c01a8e9b1fa212044e0820900a241345b280670059014600a8661200600a401f8713002220940218035000e439c02a85c71d3627041048e1b091a1a5c7608737000e439c7529003104a10ec138818d091218e486385391ec2085416281990b4e3f6c24340359d4a29444de874917be082476d802b0ada060c79f805b0069010e00a8ea520062094003804300a201ac4d889b30b720f4c0f2827080d7171c752800704122f44139873713ea16e4138818d0912278447f8ed30589) (q (ReplayFast.packedGroup 6 0xa401b8a430dc23e346598007140e1a5c29888250082016c01989c500f227cc20a801716b6296c10d877d080501e6656822b0e8d00ce34b82090065016e34b86e10f8614c46598f8d00d2223c0e688bf10ee216c0e0887f0306001c02d8ac914b633fc35b8c5908ee125410185a5075d016e34b86e10f8620ac503878f0e2609f401f89c5002e27cc02d83ed05220d2c6128545045203143c48c9907c1016e370843d00b610441a582290b5e01e202dc713110a1a5c3c7808d0f122bfc3638c7508fa12a42d783a503ee02e448184a50a46176a00bc415185a042400b4041863627cc20a86e1104a1a5c0e081cd032a050c45f847104d227142f48209006611c40208383094e30fc10d836315fe041a020c7130f1e02343c48aff0e8e041c7ab40378dc2001c34b8531002a2094002848105761c6401b8cb304e207040e68069049a060c31a8f65195620ac428888510b6223c3eb8bf904fa065c020803f003601ec6fa805b045a008c61f8ff908fa12a426185bf0ce501ee2ca86090a0617ba02dc7d707da01e201fc7c1182200fc54e4041800a1b8400a88250d2e14c4003848105761c6401b8cb304e218d465587d707da07044428851087a1f0c0a180550082093c2768c3f09463a847fc802300f2006a020c7d707da20943c7804100b601e620f8b71001714bc3ad800a80b7008c760891a80ab182448540418382050c6198e731ae23df44cb85c302fd00de37087190902001c34b85310dfe27ec51e803719461f0c13881cd03060634244885b13ce09f42ef8415007e26e400bc3890bf6337c00b8012807f08240ff8e1b016611dc1d240378dc2001c4fd86970a620c6c4f3803707b610ec3e5841f0c0a2ef422b40378636279c00389fb082a1c6424086e1087a1e3c0e081cd0286218c23882fb15fe041c6168363091626e2014c00f001a1b8434b80050a620054412843d0f1e27744e8848105761c6401b87c1005238bc30989c916d20d643e583bf02ce05b401f841f20720eec4e38f0907060964020884710fa37d4127820d0d7211dc24a85990b7e02e42a0804f894a18ac1564041938e1f044d6894b044a0d3c23e80c50b3100fe309862f0b2a17bc62086710a0616fc1034037800a27444ee800d0dc20054412800f087a00a4717861313920d643e583bf1e22107c1db88c50522078426a82ac805327444ee86e10d2e14c4138863519521f4c4e48e090902274437082710d0e32ac3e589c70c0a01dc008c457083e2ef2006c00f002a295400a800513aa28ec008800d028a1724801800713fe1f040148037007e3b5c4f5403f8712105463484ad19bd00a600a80050f1e275475288fd14763e34659824d0022070400686dd20060c440148df5000e1be40c183e710aa065445c884f087a08bc13c80410aaa00fa020c7bd0e7e1c9c23f826a807f27fc47e819510e220bc3e0878f042e19e45cf8a4f07da103c20f834f018a03cc2e18b0f021e0edc1df81de805318bc2d780010b8602aa006c8fd1f1a3a9465981c110fe20ac0c18835032a22e442f884f049a001c4ff843d0f1e00344de8029007e11744f58389082a3d8466f89a3185a11c42e180eb0b3203046b6811b077e06dc181403f9d4a23f47c68cb3049a001c0ca88b9030620d40148df507ce21543de8279007e155439f8bfd1f0e09ac08083b0807f3a9447e8f8d1966093400381951172060c41a80291bea213c42f81c1105621fc006822f10e220bc3e087bd042e19e45cf840f069e031407985990b8611e46e58b0f0d6a043c04b40298c5e30147d985970c1200dc3c3854f11020a52006c7c10f7a0824858800d1cea3b0460881111b9e155402087c5153a170c6e54011802a00144ea80111475009e21a823502650046008900311fa001c7c68cb31d4a27fc0e080290f8630ac35487c718b218140d6401191fa10f43c780071f1a32cc75289ff032a060c0e088b9002226f401380290f8630ac34c8667083e1554018862b0c660ab45cf849108ba43844f54031a0d602e42528735055a0a340f0402991fa0c6c0a189eb08e20e2420a8cde804f18bc7d986090aaa1742008cf8d1d4a32cc0e0887f032a22e442f884f1016060c10490b1001a39d46e78ae90aaa0c6c3e1866701ae15ac2df804e801f10f43c78005002a276c5298a4114c21b8434b82bb1fa2004401087c11ff600a41cc8027006227c47848259062a02446fa888f10b609e401f8713083e003c7fc84770b320304062833b184a0efc1f683bb077202e414684a503c20ab2007c6e10d2e0aec7e887c11e120c5445a82591bea21ac4168ffb12121d640328dbf0a4e0f7c19d80c1153a003c2e1847d1f9619b458f8043821e1f44612403f94c22964551816308fa2dea018ca53071210541b590091636337c14c81e104360424865840300262a8c2d088a4804f1b843e08ffb049e3f4434b82bb148231c43178ae700623d94655819b13e20e247b090091352068410d811f1266394c3398c3f098e009a014ca530dc200843e08ffb1fa21a5c15d8a41140a32a412c80911076216c01489f1221e258c6ad8abd15ce08a413f402994a61b8434b82bb1fa22904654809110b6096401087c11ff6093c3c7834300521c4c0188df5128209ec250847d17a616644d481a1018203240628d6d02360eac1df81b707da0c0a018c595007d) (ReplayFast.packedGroup 6 0x1b2c15489e90682017c06a90d90b51002e00580011496293400a800d1c0230ac52380230fa63edc3e3400d800a00540008a45001a400c01a8cf6801b002c00287ed0002292c5268015148a274c47c8007087627f46fb803b143e003c31c800d13d2444c2d88a7907060d4442380110b2e1f0c23090930c1a01d43e380bd01860cf43618fb502610046090818b0fa20d2a006c06b11fe0032007c7ed0076287c0358a4520d61f5c1f6800d13d2003c173830906220c3c5aa89bb1fb618f411283771341003e3f68070801b1fb401d806b0b8e0bfc1628e110bf61c3a005c005002a002626d87ed0b8e00b4273868f0d1618f477b81db0b062c9425f8fcf0b5100160008a4b13a628e40028a0f20b200045258005216e00544e98a0f1472292c52687cb001a18141bd893913fa00444f44005800228e45258a4d002a291400286dd200633dc188800f19c2002431780aa801300045268a4b002a291451c80050dba400c67b800f00de274c00389fd13421bb447c800d001600243de87bf0d8227a478b85b7069d003e2e4831100a60e3c28680f9068e009a005c0011472292c00a8a4513a6001c4fe800b083e002480589e922261f0c65a8a4b196601bc2d88f09070609648498829108e37d4308820f0f8e2ba406080db0b863f2c0878879076d001621e8001149629343c78015148a274c47c8cb300de0014602862f0c1231646848c710f0a1fdc29385f70ce2170c4544005800229345258015148a01bc4e9800713fa10f43c788f9001a002c20f800920160eec4f49113000a16c478486a10d460e0c20380b9009e00c2006ca4b149a380452380230fa618d408240098016107c87040058002292c00a8a4513a627a48898d2314961f0c03785b11e1209646fa8349107a0e0c42388291966424c34186110f8e149c002820f15d2030406d85990b8611f43368fcb00861b1a002c353044a096c338866d069e04540e34001802a001400486a50002294c51d860917be180c52840018012029400280150dc21a5c0078825001a290400087f5142e1a9461880ef140a2f3409d4001801e00340028a41002a002405286a5004a1c4c3708a5d029a209434b802100ca005c502831d16ea1f0c53c800103f500963708a5d029a209434b90ab093641dc52c892f151600f40924021887a1b8452e814d104a1a5c35280290e26009418e87c30b2e00cc2b9874b125e0082019c6e1063a29e434b87c3029a07040ca81fb10fe080c11380010d72125417980f103760e0a014ca5d0dc2209434b90ab093624bc760806104dd009600b8a0480433b0422d8eed0f41005e20d832d0fc900363708015000a003c4128009014a1a94006801700a228fa00bc713014a1a94370843b0d2e14c400386091f1a319489e87cb038207341df885b078601144f787c10b5e080c1148c75069607cc16b827c801f002401c878f0d2e1b8405286a5000a0054412800d148229640268bf50f82003c50b801707a2070c2d6833908920824101804905f1005e35286e10d2e00e402687c114b22fd43c78017140a00744f883670e8207042d78203045231d438b81f2802f1b841e08b730b5a080c04485af17b61d040e0400f82b60022006c02318b21bfc51e4009800a0054004807302f23e240068a5314a23e340038ea519661d245ef8c651dd2439c3e48605077e1584527845701460b0c1468b9f0a2e12244f5400d802a00245328005104a3e240bc80730d2e0aec7e8800d19da3f041a4835110a2003c7498a5d0fa636d43ea826f05da18ac6b583fb08160f446c384ed1ace33aa007cea519661d5a006c005001201cc00a8a651fa21a5c15d8f8902f210f40068e9314ba1f4c3ea84e90c6a0d2418a885d110e003c1cc877906362f2c3e182bd2305003e002801500122994039869705763f440bc8f89001a3a4c3e9863504b2301452e826f0faa41fc873824f004210142ee400d80e629947e88697057620940bc8481000e3a946598e9b21ce09c424490c714ca18d468287d7104a3d8486f85111b4205fc70e86050c12012c26884568013001400a800d0012275452a8a5314220f4c47e8a3b1f1a1f2c496861312721c344de89eb1d4a3f041f683fd12623fc45cf8b3d134500260068005002a1b84412800914c227745218a19000e32cc7c68b65046e281c3028609083e154c0f08a61000e281c1e98bbd051a27cc1de83ed0175002637086970012276c4e889cb0a623f048dc827080131e3c0078a41142e00243708fd10d2e0aec7e0834910ba0e0c44b835100c601941e881c3113608245e88e1b06721d640a18473174100263708fd10d2e0aec7e08383105200241e7820b1ff6092c75683211c3e3f32004c6e11fa21a5c15d8fc1070620a40ca8dbf237e005c00480db0049005e4d486e11fa21a5c15d838310520d4400b87c1153a304401483fb0faa0d5c612402993e236944a04017832a1f0c18d8321028627c422d832517a614842508482801f1e3c0078cb307b628343e58059041200aa007c6e10d2e14c4138800f141a0ffc386400f8dc21a5c298848100d2223c0e6885b038220ac13884890306001c7e882bb0c6a3f043eb8bf9142627d44f083ed032e09f4835800f007e01ec4d9841f0bf60edc158818908ad003e00389f513c21f0c02a8143083e11c44ab833e801b001400a800f001a))) (q (q (ReplayFast.packedGroup 5 0x2c7c4400f89e20002005c00300e60014000837f21bd0016002800b1a620002005c6931ec2000c039800522f247547148ace800b00140238000800b0014210838f1add00160018073000a002c4e889d50006276446e8f610f762722005c0051ec215f2002c24f087a00141508a26800b294c0018a5d0dca29040398c611a8a0d8409f4003800200140238567000500160018001008e232c09690eb0002011c001800511961fb41b281dd0fc600642ea830519ca04dc07e80e7002601f42c1830f18ce1a5478f846e800b000400f80030002011c465837d13a20c9c0008003008e232c1be84f1042246ba001c001000602941af815b0007000c000800b001e27544ee89db11ba00041b280470c3613c400289d3001201b4385400f8002000c005804706ca186c278800907c9002e29d80468007000400f843d0022002c00188dd13ba276c4e88077119a164a001c001002213c400f804706ca0dfc4d089ab13461b841f2841500064024134821b172e26942878a9907c6003a005c001003e10f40238343002a23744ee89d313b636b464989d113aa14c403780171392002c0d989d6802f38bc6548270802b0044000801f06fe26844d489a30d2e1b844c183e50366008a008c001003e011c1b281a6801f10547b0861c80172af45fc8535172d002602b8415000612dc134400580121fb42e384db09ce17f428f815f09c1000e61682af2105000600a8001148a292c0028a4913a60ca447c8a6500061a9404d843b032a00345078a7f216e06e4005800713fa171c56f86491eea16cc07589e9222612841a7895f0d8e089409c400d8006000452589d3000e27f420d8e950017000452580051492005453280030d4a274c522800713fa28e4006860900460fac3e5841b077e003c0058a1e801f292c30487cb077e2d9447c8329013610ec0e0887f032a23942ba85bf0c620a141f884970cea1b9c0db87f102260b9c1758465125626ec1c489e88017196c55084548007000452589d3002a29140028a49000e27f41948a6511f2293472580030fa6291c315800b1472003c507805d168629fc302874f00ce0bf42b681910aa6129449d802b02b234640fe8280801f29145248a65149a392c0058a39159e292c3e9819f0c56000c52383ed000e27f419485c7001e026c21d8f3f21260b4c195400f89b60bf40c884912385002e5678a4b0fa6067c19488f900de32cc6d99093038239ec16988850b45001600089d31496001401c802300160592006c12b1495002e0ad80058002002c4e985eb0002292c4e9800713fa002c5078b65149a29fc29687370c0a1c4c00285c7216e1e3c47c85b90fee) (ReplayFast.packedGroup 2 0x1401780031f110016000800706fa000402380090009001e0008047000a0df422f83e4800b001c4ed800513520dfc0004007800a001c0948000800f0014007800b09d6004400389fb07120dac21081d08023002c21086a50c121f2c1df8011003a30c40bd87e4802313ac35286090f960f2400d400b8006)) (q (ReplayFast.packedGroup 1 0x14003c35f000100160068365008e001400380ad0bb1001e00380470019001e0028245000e0844006804706fa46bc2784007800a00343668046800b) (ReplayFast.packedGroup 0 0xc002830d0001000e0018005000e00ba001c0031f12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312359 : (runProg 6 (evenMask 217) (s2312359,get4 s2312359 0) p2312359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h42 h58 h59 h60 h61 h64 h106 h107 h119 h122 h125 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2312359 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3323,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z849,Z4085,Z849,Z849⟩,Z1545,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 Z286 7),Z3641,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1034,(R u1 Z1659 1),Z2471⟩,⟨⟨(R u107 Z510 107),Z3929,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1191,(R Z1874 u5 5),(R u60 Z2667 60)⟩,⟨⟨(R u70 Z673 70),Z4005,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1392,Z2043,Z2821⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3386,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z903,Z4107,Z903,Z903⟩,Z1567,(R u106 Z2360 106)⟩,⟨⟨(R u71 Z312 71),Z3743,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1069 6),Z1746,(R u57 Z2502 57)⟩,⟨⟨(R Z553 u140 140),(R Z3947 u90 90),(R Z553 u140 140),(R Z553 u140 140)⟩,(R u57 Z1226 57),(R u6 Z1915 6),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 Z714 71),(R Z4025 u114 114),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1449 u157 157),(R u122 (R u106 Z2157 106) 122),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3471,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,(R Z4145 u126 126),Z935,Z935⟩,Z1590,Z2410⟩,⟨⟨(R u1 Z377 1),Z3825,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1105,Z1799,Z2598⟩,⟨⟨(R Z601 u5 5),Z3967,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1951 70),Z2759⟩,⟨⟨Z752,Z4044,Z752,Z752⟩,Z1482,Z2241,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3547,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z981,(R Z4167 u126 126),Z981,Z981⟩,Z1631,Z2435⟩,⟨⟨Z448,Z3909,Z448,Z448⟩,(R u71 Z1150 71),Z1833,(R u60 Z2649 60)⟩,⟨⟨Z633,Z3985,Z633,Z633⟩,(R Z1373 u123 123),(R u71 Z2002 71),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z787,Z4064,Z787,Z787⟩,Z1509,Z2280,(R (R Z3261 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z4090,Z860,Z860⟩,Z1550,Z2332⟩,⟨⟨(R u7 Z294 7),Z3661,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1041,(R u65 Z1679 65),Z2480⟩,⟨⟨(R u107 Z519 107),(R Z3935 u126 126),(R u107 Z519 107),(R u107 Z519 107)⟩,Z1198,Z1884,Z2692⟩,⟨⟨(R u70 Z679 70),(R Z4011 u126 126),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1406,Z2051,Z2830⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3413,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z913,Z4112,Z913,Z913⟩,Z1572,(R Z2379 u126 126)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3750,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1076 6),(R Z1768 u43 43),Z2542⟩,⟨⟨Z564,Z3951,Z564,Z564⟩,(R u57 Z1235 57),(R u6 Z1923 6),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u71 Z723 71),(R Z4030 u126 126),(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1453 u61 61) u157 157),(R u106 (R Z2165 u105 105) 106),Z2900⟩⟩,⟨⟨⟨Z141,Z3491,Z141,Z141⟩,⟨Z945,(R Z4149 u114 114),Z945,Z945⟩,(R (R Z1613 u64 64) u160 160),(R u107 Z2414 107)⟩,⟨⟨(R u1 Z386 1),Z3896,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1118 7),Z1812,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z609,Z3971,Z609,Z609⟩,Z1339,(R u7 Z1967 7),Z2764⟩,⟨⟨Z761,(R Z4049 u90 90),Z761,Z761⟩,Z1488,(R u107 (R u106 Z2251 106) 107),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3599,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z995,Z1636,Z2446⟩,⟨⟨(R Z468 u90 90),Z3913,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1168,Z1842,Z2654⟩,⟨⟨(R u6 Z642 6),Z3989,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u60 Z1379 60),Z2016,Z2808⟩,⟨⟨(R u1 Z795 1),(R Z4070 u114 114),(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1532 u90 90) u126 126),Z2289,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z870,Z4096,Z870,Z870⟩,Z1558,Z2343⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3689,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1051 u69 69),Z1699,Z2485⟩,⟨⟨Z529,Z3939,Z529,Z529⟩,Z1207,Z1892,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨(R u7 Z694 7),Z4015,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1423 u90 90) u124 124),Z2061,Z2862⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3425,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z923,Z4135,Z923,Z923⟩,Z1578,Z2386⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3811,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1091 70),(R u107 Z1777 107),Z2554⟩,⟨⟨Z576,Z3955,Z576,Z576⟩,Z1277,(R u70 Z1938 70),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4034,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,(R u107 Z2214 107),(R Z2906 u119 119)⟩⟩,⟨⟨⟨Z164,Z3501,Z164,Z164⟩,⟨Z952,Z4154,Z952,Z952⟩,Z1620,(R u107 Z2419 107)⟩,⟨⟨(R u65 Z405 65),Z3901,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1126 7),(R Z1823 u164 164),Z2630⟩,⟨⟨Z616,Z3977,Z616,Z616⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1976 7),Z2768⟩,⟨⟨Z771,(R Z4055 u90 90),Z771,Z771⟩,Z1493,(R u107 Z2258 107),Z3231⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3608,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1001,Z1640,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z486,Z3921,Z486,Z486⟩,Z1176,Z1850,(R u60 Z2658 60)⟩,⟨⟨(R u6 Z650 6),Z3997,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u60 Z1384 60),Z2023,Z2812⟩,⟨⟨(R u1 Z806 1),(R Z4075 u126 126),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1536,(R (R Z2301 u61 61) u173 173),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z897 u90 90) u114 114),Z4101,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1563,(R Z2355 u42 42)⟩,⟨⟨(R u71 Z308 71),Z3701,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1060 6),(R u106 Z1721 106),(R u57 Z2493 57)⟩,⟨⟨Z544,Z3943,Z544,Z544⟩,Z1214,(R Z1903 u69 69),Z2706⟩,⟨⟨(R u7 Z701 7),Z4019,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1428,(R (R Z2086 u42 42) u43 43),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3445,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,(R Z4140 u114 114),Z928,Z928⟩,Z1585,Z2398⟩,⟨⟨Z368,Z3820,Z368,Z368⟩,(R u70 Z1099 70),Z1784,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z580,Z3963,Z580,Z580⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1946 70),Z2754⟩,⟨⟨Z745,Z4040,Z745,Z745⟩,(R Z1478 u125 125),(R (R u107 Z2221 107) u123 123),(R Z2910 u119 119)⟩⟩,⟨⟨⟨Z190,Z3521,Z190,Z190⟩,⟨(R Z975 u148 148),(R Z4160 u126 126),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1624,Z2424⟩,⟨⟨Z433,Z3905,Z433,Z433⟩,(R u71 Z1139 71),Z1828,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z625,Z3981,Z625,Z625⟩,Z1365,(R u71 Z1991 71),Z2777⟩,⟨⟨Z778,(R Z4059 u90 90),Z778,Z778⟩,Z1499,Z2267,Z3247⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3613,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1025 u5 5),(R u1 Z1650 1),Z2466⟩,⟨⟨Z503,(R Z3925 u114 114),Z503,Z503⟩,Z1186,Z1860,(R u60 Z2662 60)⟩,⟨⟨(R u70 Z664 70),(R Z4001 u114 114),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u60 Z1388 60),Z2034,Z2817⟩,⟨⟨(R u65 Z830 65),Z4081,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1540,Z2311,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3325,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z854,Z4086,Z854,Z854⟩,Z1546,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 Z287 7),Z3644,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1035,(R Z1661 u161 161),Z2472⟩,⟨⟨Z512,Z3930,Z512,Z512⟩,Z1193,(R Z1875 u5 5),Z2679⟩,⟨⟨(R u70 Z674 70),Z4006,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u60 Z1393 60),Z2045,Z2823⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3388,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,Z4108,Z905,Z905⟩,Z1569,(R u106 Z2362 106)⟩,⟨⟨(R u71 Z313 71),Z3745,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1071 6),Z1749,(R u57 Z2503 57)⟩,⟨⟨Z554,(R Z3948 u90 90),Z554,Z554⟩,(R u57 Z1229 57),(R u6 Z1918 6),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 Z717 71),Z4026,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1450 u61 61) u157 157),(R u122 (R u106 Z2160 106) 122),Z2896⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3472,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z4146,Z937,Z937⟩,(R (R Z1609 u64 64) u160 160),Z2411⟩,⟨⟨(R u1 Z379 1),Z3854,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1110,Z1800,Z2610⟩,⟨⟨(R Z602 u5 5),Z3968,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1322,Z1952,Z2760⟩,⟨⟨Z755,(R Z4046 u126 126),Z755,Z755⟩,Z1485,(R u60 Z2242 60),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3550,(R u6 Z261 6),(R u6 Z261 6)⟩,Z984,Z1632,Z2436⟩,⟨⟨(R u106 Z451 106),Z3910,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u71 Z1153 71),Z1837,Z2651⟩,⟨⟨(R u6 Z635 6),Z3986,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1374 u89 89) u123 123),(R Z2005 u119 119),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z789,Z4065,Z789,Z789⟩,Z1510,Z2281,(R (R Z3262 u119 119) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z4093,Z863,Z863⟩,Z1552,Z2333⟩,⟨⟨(R u7 Z295 7),Z3663,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1043,(R (R Z1687 u105 105) u113 113),Z2482⟩,⟨⟨Z521,(R Z3936 u126 126),Z521,Z521⟩,Z1200,Z1886,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨Z682,(R Z4012 u126 126),Z682,Z682⟩,Z1407,Z2054,Z2831⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3415,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z916,Z4132,Z916,Z916⟩,Z1573,Z2382⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3754,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1077 6),(R Z1772 u43 43),Z2547⟩,⟨⟨Z569,Z3952,Z569,Z569⟩,Z1237,(R u6 Z1924 6),Z2736⟩,⟨⟨(R u71 Z726 71),Z4031,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1454 u61 61) u157 157),(R u107 Z2201 107),Z2901⟩⟩,⟨⟨⟨Z161,Z3495,Z161,Z161⟩,⟨Z947,(R (R Z4151 u114 114) u126 126),Z947,Z947⟩,Z1615,(R u107 Z2415 107)⟩,⟨⟨(R Z391 u137 137),Z3897,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1120 7),Z1814,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z610,Z3972,Z610,Z610⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1968 7),Z2765⟩,⟨⟨Z763,(R Z4050 u90 90),Z763,Z763⟩,Z1490,(R u107 (R u106 Z2253 106) 107),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3602,(R u70 Z271 70),(R u70 Z271 70)⟩,Z998,Z1637,Z2450⟩,⟨⟨Z474,Z3914,Z474,Z474⟩,Z1170,Z1846,(R u60 Z2655 60)⟩,⟨⟨(R u6 Z644 6),Z3990,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1380,Z2017,Z2809⟩,⟨⟨(R u1 Z798 1),Z4071,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1533 u90 90) u126 126),(R (R Z2297 u61 61) u173 173),Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,Z4097,Z872,Z872⟩,Z1560,Z2345⟩,⟨⟨(R u71 Z301 71),Z3690,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1053 u69 69),Z1705,Z2486⟩,⟨⟨Z532,Z3940,Z532,Z532⟩,Z1210,Z1895,Z2700⟩,⟨⟨(R u7 Z695 7),(R Z4016 u90 90),(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1424 u90 90) u124 124),Z2063,Z2863⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3427,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z924,Z4136,Z924,Z924⟩,Z1579,Z2390⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3816,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1093 70),Z1778,Z2560⟩,⟨⟨Z577,Z3956,Z577,Z577⟩,Z1280,(R u70 Z1940 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4035,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1468,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R Z2907 u119 119)⟩⟩,⟨⟨⟨Z187,Z3505,Z187,Z187⟩,⟨Z957,(R Z4156 u126 126),Z957,Z957⟩,Z1621,(R u107 Z2420 107)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3902,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1127 7),(R Z1824 u164 164),(R (R (R Z2641 u113 113) u119 119) u123 123)⟩,⟨⟨Z618,Z3978,Z618,Z618⟩,Z1353,(R u7 Z1977 7),Z2770⟩,⟨⟨Z772,(R (R Z4056 u90 90) u114 114),Z772,Z772⟩,Z1494,(R u106 Z2260 106),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3609,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1002,(R u1 Z1644 1),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z496 u43 43),Z3922,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1178,Z1851,Z2659⟩,⟨⟨(R u6 Z651 6),Z3998,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u60 Z1385 60),Z2025,Z2813⟩,⟨⟨(R Z814 u145 145),Z4076,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1537,(R (R Z2302 u61 61) u173 173),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z4104,Z898,Z898⟩,Z1564,(R u106 Z2356 106)⟩,⟨⟨(R u71 Z309 71),Z3703,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1063 6),(R u106 Z1724 106),(R u57 Z2496 57)⟩,⟨⟨(R Z550 u140 140),Z3944,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u57 Z1220 57),Z1905,Z2707⟩,⟨⟨(R u7 Z703 7),Z4020,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1430,(R u106 Z2154 106),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3446,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z929,Z4141,Z929,Z929⟩,Z1586,(R Z2404 u43 43)⟩,⟨⟨(R u1 Z370 1),Z3821,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1100 70),(R u107 Z1786 107),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z590,Z3964,Z590,Z590⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1947 70),Z2755⟩,⟨⟨Z746,(R Z4041 u114 114),Z746,Z746⟩,(R (R Z1479 u89 89) u125 125),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2911⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3524,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z976 u148 148),Z4161,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1626,(R u107 Z2425 107)⟩,⟨⟨(R Z443 u42 42),Z3906,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u71 Z1142 71),Z1829,(R (R (R Z2646 u113 113) u119 119) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3982,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1993 71),Z2782⟩,⟨⟨Z781,(R (R Z4061 u90 90) u126 126),Z781,Z781⟩,Z1500,Z2276,(R (R (R Z3258 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3632,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1027 u5 5),(R u1 Z1653 1),Z2467⟩,⟨⟨(R u107 Z504 107),(R Z3926 u114 114),(R u107 Z504 107),(R u107 Z504 107)⟩,Z1187,Z1863,(R u60 Z2664 60)⟩,⟨⟨(R u70 Z667 70),(R Z4002 u114 114),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1389,Z2035,Z2818⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4082,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1541,Z2317,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3327,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z856,(R Z4088 u126 126),Z856,Z856⟩,Z1547,Z2329⟩,⟨⟨(R u7 Z292 7),Z3645,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1037,(R u65 Z1670 65),Z2475⟩,⟨⟨(R u107 Z513 107),Z3931,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1194,Z1880,Z2680⟩,⟨⟨(R u70 Z676 70),Z4007,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u60 Z1394 60),Z2048,Z2824⟩⟩,⟨⟨⟨Z35,Z3390,Z35,Z35⟩,⟨Z907,Z4109,Z907,Z907⟩,Z1570,(R u106 Z2366 106)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3746,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1073 6),Z1752,(R u57 Z2505 57)⟩,⟨⟨Z556,Z3949,Z556,Z556⟩,(R u57 Z1231 57),(R u6 Z1920 6),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u71 Z720 71),Z4027,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1451 u61 61) u157 157),(R u106 Z2161 106),Z2897⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3488,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z939,(R Z4147 u114 114),Z939,Z939⟩,(R (R Z1610 u64 64) u160 160),Z2412⟩,⟨⟨(R u1 Z383 1),Z3866,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1113 7),Z1803,Z2613⟩,⟨⟨(R Z604 u5 5),Z3969,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1327,Z1958,Z2761⟩,⟨⟨Z758,Z4047,Z758,Z758⟩,Z1486,(R u60 Z2243 60),Z3178⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3560,(R u6 Z262 6),(R u6 Z262 6)⟩,Z986,Z1634,Z2437⟩,⟨⟨(R u106 Z454 106),Z3911,(R u106 Z454 106),(R u106 Z454 106)⟩,(R Z1158 u119 119),Z1839,(R u60 Z2652 60)⟩,⟨⟨(R u6 Z638 6),Z3987,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1375,Z2011,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z790,Z4068,Z790,Z790⟩,(R (R Z1529 u90 90) u126 126),Z2283,(R (R (R Z3263 u119 119) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3353,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z4094,Z866,Z866⟩,Z1553,Z2337⟩,⟨⟨(R u7 Z296 7),Z3668,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1045,Z1693,Z2483⟩,⟨⟨Z527,Z3937,Z527,Z527⟩,Z1202,Z1889,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨Z686,Z4013,Z686,Z686⟩,Z1409,Z2059,Z2832⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3417,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z919,(R Z4133 u114 114),Z919,Z919⟩,Z1575,Z2384⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3756,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1086 70),(R u107 Z1774 107),Z2548⟩,⟨⟨Z574,Z3953,Z574,Z574⟩,Z1270,(R u6 Z1925 6),(R (R (R Z2747 u113 113) u119 119) u125 125)⟩,⟨⟨(R u71 Z727 71),(R Z4032 u90 90),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1456,(R u107 Z2203 107),Z2902⟩⟩,⟨⟨⟨Z162,Z3498,Z162,Z162⟩,⟨Z950,(R Z4152 u114 114),Z950,Z950⟩,Z1617,Z2416⟩,⟨⟨(R u65 Z396 65),Z3898,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1122 7),(R Z1820 u164 164),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z612,(R Z3975 u126 126),Z612,Z612⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1973 7),Z2766⟩,⟨⟨Z768,(R Z4051 u90 90),Z768,Z768⟩,Z1491,(R u107 Z2254 107),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3603,(R u70 Z272 70),(R u70 Z272 70)⟩,Z999,Z1638,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z477,Z3915,Z477,Z477⟩,Z1172,Z1847,(R u60 Z2656 60)⟩,⟨⟨(R u6 Z647 6),Z3991,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1381,Z2019,Z2810⟩,⟨⟨(R u1 Z802 1),Z4072,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1534,(R (R Z2299 u61 61) u173 173),Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3376,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z895 u90 90) u114 114),Z4098,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1561,(R Z2351 u42 42)⟩,⟨⟨(R u71 Z302 71),Z3696,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1056 u69 69),(R Z1715 u42 42),Z2487⟩,⟨⟨Z536,Z3941,Z536,Z536⟩,Z1212,(R Z1900 u69 69),Z2703⟩,⟨⟨(R u7 Z697 7),Z4017,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1425 u90 90) u124 124),(R u57 Z2081 57),Z2865⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3441,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,(R Z4138 u126 126),Z925,Z925⟩,Z1581,Z2392⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3817,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1095 70),(R u107 Z1780 107),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z578,Z3961,Z578,Z578⟩,Z1281,(R u70 Z1941 70),(R (R (R Z2752 u113 113) u119 119) u125 125)⟩,⟨⟨Z735,Z4036,Z735,Z735⟩,(R (R Z1476 u89 89) u125 125),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R Z2908 u119 119)⟩⟩,⟨⟨⟨Z188,Z3517,Z188,Z188⟩,⟨Z963,Z4157,Z963,Z963⟩,Z1622,(R u107 Z2421 107)⟩,⟨⟨Z421,Z3903,Z421,Z421⟩,(R u7 Z1129 7),(R Z1825 u164 164),(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨Z619,Z3979,Z619,Z619⟩,Z1354,(R u7 Z1978 7),Z2771⟩,⟨⟨Z775,(R Z4057 u90 90),Z775,Z775⟩,Z1496,(R u106 Z2262 106),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3610,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1003,(R u1 Z1647 1),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z500 u43 43),Z3923,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1181,Z1852,Z2660⟩,⟨⟨(R u6 Z653 6),Z3999,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1386,Z2028,Z2814⟩,⟨⟨(R u65 Z821 65),Z4077,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1538,Z2304,(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3384,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z900,Z4105,Z900,Z900⟩,Z1565,Z2357⟩,⟨⟨(R u71 Z310 71),Z3706,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1065 6),(R u106 Z1730 106),(R u57 Z2497 57)⟩,⟨⟨(R Z551 u140 140),Z3945,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u57 Z1223 57),(R u6 Z1912 6),Z2710⟩,⟨⟨(R u7 Z704 7),Z4023,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1431,(R u122 (R u106 Z2155 106) 122),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3469,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,Z4142,Z931,Z931⟩,Z1587,(R Z2408 u43 43)⟩,⟨⟨(R u1 Z373 1),Z3823,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1102 70),(R u107 Z1789 107),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z596,(R Z3965 u114 114),Z596,Z596⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1949 70),Z2756⟩,⟨⟨Z749,Z4042,Z749,Z749⟩,(R (R Z1480 u89 89) u125 125),Z2223,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3545,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z977 u148 148),(R Z4163 u126 126),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1627,(R u107 Z2427 107)⟩,⟨⟨(R Z446 u42 42),(R Z3907 u90 90),(R Z446 u42 42),(R Z446 u42 42)⟩,(R u71 Z1144 71),Z1830,Z2647⟩,⟨⟨(R Z628 u69 69),(R Z3983 u90 90),(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1997 71),Z2783⟩,⟨⟨Z784,(R Z4062 u90 90),Z784,Z784⟩,Z1502,Z2277,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3633,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1028 u5 5),(R u1 Z1655 1),Z2469⟩,⟨⟨Z506,Z3927,Z506,Z506⟩,Z1189,Z1866,(R u60 Z2665 60)⟩,⟨⟨(R u70 Z668 70),Z4003,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u60 Z1390 60),Z2038,Z2819⟩,⟨⟨Z845,(R Z4083 u114 114),Z845,Z845⟩,Z1543,(R (R Z2323 u105 105) u125 125),Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3328,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z858,Z4089,Z858,Z858⟩,Z1549,Z2331⟩,⟨⟨(R u7 Z293 7),Z3651,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1039,(R u65 Z1673 65),Z2479⟩,⟨⟨(R u107 Z516 107),Z3932,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1196,Z1881,Z2683⟩,⟨⟨(R u70 Z677 70),Z4008,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u60 Z1395 60),Z2049,Z2829⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3412,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z911,(R Z4111 u126 126),Z911,Z911⟩,Z1571,(R u106 Z2368 106)⟩,⟨⟨Z315,Z3749,Z315,Z315⟩,(R u6 Z1074 6),Z1758,(R u57 Z2506 57)⟩,⟨⟨Z560,Z3950,Z560,Z560⟩,(R u57 Z1232 57),(R u6 Z1921 6),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u71 Z721 71),Z4028,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1452 u61 61) u157 157),(R u122 (R u106 Z2163 106) 122),Z2899⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3489,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,(R Z4148 u114 114),Z942,Z942⟩,(R (R Z1612 u64 64) u160 160),(R u107 Z2413 107)⟩,⟨⟨(R u1 Z385 1),Z3868,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1116 7),Z1806,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z607,Z3970,Z607,Z607⟩,Z1333,(R u7 Z1965 7),Z2762⟩,⟨⟨Z760,(R Z4048 u90 90),Z760,Z760⟩,Z1487,(R u107 (R u106 Z2250 106) 107),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3598,(R u6 Z263 6),(R u6 Z263 6)⟩,Z992,Z1635,Z2439⟩,⟨⟨(R u106 Z460 106),Z3912,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1163,Z1841,Z2653⟩,⟨⟨(R u6 Z641 6),Z3988,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1376,Z2013,Z2807⟩,⟨⟨Z792,Z4069,Z792,Z792⟩,(R (R Z1530 u90 90) u126 126),Z2287,Z3298⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3372,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,(R Z4095 u114 114),Z868,Z868⟩,Z1555,Z2339⟩,⟨⟨(R u7 Z297 7),Z3670,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1048,Z1696,Z2484⟩,⟨⟨Z528,Z3938,Z528,Z528⟩,Z1204,Z1890,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R u7 Z691 7),Z4014,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1418,Z2060,Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3424,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z921,Z4134,Z921,Z921⟩,Z1576,Z2385⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3757,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1089 70),Z1775,Z2551⟩,⟨⟨Z575,Z3954,Z575,Z575⟩,Z1274,(R u70 Z1935 70),(R (R (R Z2748 u113 113) u119 119) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4033,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1457,(R u107 Z2205 107),Z2903⟩⟩,⟨⟨⟨Z163,Z3500,Z163,Z163⟩,⟨Z951,Z4153,Z951,Z951⟩,Z1619,Z2418⟩,⟨⟨(R u65 Z399 65),Z3900,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1124 7),(R Z1822 u164 164),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z613,(R Z3976 u126 126),Z613,Z613⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1974 7),Z2767⟩,⟨⟨Z769,(R Z4054 u90 90),Z769,Z769⟩,Z1492,(R u107 Z2256 107),Z3211⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3606,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1000,Z1639,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z480,Z3916,Z480,Z480⟩,Z1174,Z1849,Z2657⟩,⟨⟨(R u6 Z648 6),Z3992,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u60 Z1382 60),Z2022,Z2811⟩,⟨⟨(R u1 Z804 1),Z4073,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1535,(R (R Z2300 u61 61) u173 173),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z896 u90 90) u114 114),(R Z4100 u126 126),(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1562,(R Z2354 u42 42)⟩,⟨⟨(R u71 Z303 71),Z3697,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1057,(R Z1718 u42 42),(R u57 Z2490 57)⟩,⟨⟨Z538,Z3942,Z538,Z538⟩,Z1213,(R Z1901 u69 69),Z2704⟩,⟨⟨(R u7 Z700 7),Z4018,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1427 u90 90) u124 124),(R u57 Z2083 57),Z2869⟩⟩,⟨⟨⟨Z88,Z3443,Z88,Z88⟩,⟨Z926,Z4139,Z926,Z926⟩,Z1584,Z2396⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3818,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1097 70),(R u107 Z1783 107),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z579,Z3962,Z579,Z579⟩,Z1286,(R u70 Z1944 70),Z2753⟩,⟨⟨Z739,Z4039,Z739,Z739⟩,(R (R Z1477 u89 89) u125 125),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R Z2909 u119 119)⟩⟩,⟨⟨⟨Z189,Z3519,Z189,Z189⟩,⟨(R Z973 u148 148),Z4158,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1623,Z2422⟩,⟨⟨Z424,Z3904,Z424,Z424⟩,(R u7 Z1130 7),Z1826,(R (R Z2643 u113 113) u119 119)⟩,⟨⟨Z622,Z3980,Z622,Z622⟩,Z1356,(R u71 Z1988 71),Z2776⟩,⟨⟨Z777,(R Z4058 u90 90),Z777,Z777⟩,Z1497,(R u106 Z2264 106),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3611,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1004,(R u1 Z1649 1),Z2464⟩,⟨⟨Z501,Z3924,Z501,Z501⟩,Z1184,Z1857,(R u60 Z2661 60)⟩,⟨⟨(R u70 Z661 70),Z4000,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1387,Z2033,Z2815⟩,⟨⟨(R u65 Z824 65),Z4078,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1539,Z2306,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3385,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,(R Z4106 u114 114),Z902,Z902⟩,Z1566,Z2359⟩,⟨⟨(R u71 Z311 71),Z3742,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1067 6),(R Z1742 u114 114),(R u57 Z2499 57)⟩,⟨⟨(R Z552 u140 140),Z3946,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u57 Z1225 57),(R u6 Z1914 6),Z2713⟩,⟨⟨(R u7 Z706 7),Z4024,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1439,(R u106 Z2156 106),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3470,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z933,Z4143,Z933,Z933⟩,Z1589,(R u107 Z2409 107)⟩,⟨⟨(R u1 Z376 1),Z3824,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1103 70),Z1795,Z2594⟩,⟨⟨Z599,(R Z3966 u114 114),Z599,Z599⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1950 70),Z2758⟩,⟨⟨Z751,Z4043,Z751,Z751⟩,Z1481,(R u60 Z2240 60),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3546,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z979,Z4164,Z979,Z979⟩,Z1628,Z2432⟩,⟨⟨(R Z447 u42 42),(R Z3908 u90 90),(R Z447 u42 42),(R Z447 u42 42)⟩,(R u71 Z1148 71),Z1831,Z2648⟩,⟨⟨(R Z630 u69 69),(R Z3984 u90 90),(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1999 71),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z786,Z4063,Z786,Z786⟩,Z1505,Z2278,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3635,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1032,(R u1 Z1658 1),Z2470⟩,⟨⟨(R u107 Z507 107),Z3928,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1190,Z1869,Z2666⟩,⟨⟨(R u70 Z670 70),Z4004,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u60 Z1391 60),Z2042,Z2820⟩,⟨⟨Z847,Z4084,Z847,Z847⟩,Z1544,(R (R Z2325 u105 105) u125 125),Z3321⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312359 ok2312359)
