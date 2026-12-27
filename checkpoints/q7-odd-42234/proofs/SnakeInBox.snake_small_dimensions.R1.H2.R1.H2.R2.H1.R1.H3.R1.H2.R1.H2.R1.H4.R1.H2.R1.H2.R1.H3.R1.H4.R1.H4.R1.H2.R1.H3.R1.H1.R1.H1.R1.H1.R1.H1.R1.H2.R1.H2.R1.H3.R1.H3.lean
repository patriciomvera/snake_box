import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (lf 101716705222793) (lf 14832738507) (lf 132507057873101)) (node (node (lf 1695879) (lf 10201653272) (lf 1695879) (lf 1695879)) (lf 797232803100295312) (lf 188022797295638) (lf 25233924152)) (node (node (lf 119307280507029) (lf 98966247473176) (lf 119307280507029) (lf 119307280507029)) (lf 33539064504365) (lf 139103053717709) (lf 3162371)) (node (node (lf 1335331) (lf 14631469140) (lf 1335331) (lf 1335331)) (lf 125907840311491) (lf 127558718357668) (lf 3391803))) (node (node (node (lf 303109) (lf 3359103) (lf 303109) (lf 303109)) (lf 129205167055019) (lf 14027448523) (lf 8855504637150434525356)) (node (node (lf 1234000593027235859) (lf 15033491552) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 101167217803412) (lf 136903762043033) (lf 1024059)) (node (node (lf 120409073868947) (lf 116559507521576) (lf 120409073868947) (lf 120409073868947)) (lf 851282596235411612) (lf 123710025195727) (lf 3227913)) (node (node (lf 95119098552483) (lf 138552827412566) (lf 95119098552483) (lf 95119098552483)) (lf 127007083520195) (lf 130857387475110) (lf 3375433))) (node (node (node (lf 40134926082057) (lf 12080021509) (lf 40134926082057) (lf 40134926082057)) (lf 15906218155) (lf 132505178595529) (lf 132507192058063)) (node (node (lf 83418980732527781374738436) (lf 10201735192) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 66524279119913) (lf 14967087323) (lf 139104060407996)) (node (node (lf 14832378013) (lf 123157382692916) (lf 14832378013) (lf 14832378013)) (lf 140200551866527) (lf 9371954918370892693662) (lf 3277077)) (node (node (lf 56628003282983) (lf 139653010145376) (lf 56628003282983) (lf 56628003282983)) (lf 128106595147973) (lf 128108474212521) (lf 3408215))) (node (node (node (lf 1286277) (lf 15435874309) (lf 1286277) (lf 1286277)) (lf 11879702695) (lf 1761427) (lf 9372022478413690945710)) (node (node (lf 10256524826167014998022) (lf 15033573472) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1116994424494424216) (lf 68725718556749) (lf 140203706269886)) (node (node (lf 12819095703) (lf 16107651130) (lf 12819095703) (lf 12819095703)) (lf 13624713411) (lf 9445746397716005191840) (lf 3227941)) (node (node (lf 22542605918217) (lf 16644964472) (lf 22542605918217) (lf 22542605918217)) (lf 120410282221763) (lf 131407411765419) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (lf 8560118005452542083208) (lf 15906513101) (lf 130307900350637)) (node (node (lf 927837191354318982) (lf 12080701492) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339638464533) (lf 122610110881943) (lf 141303956185305)) (node (node (lf 6789122479188201341064) (lf 14630977560) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4094074909) (lf 9298167940976811344028) (lf 3227907)) (node (node (lf 11476967587) (lf 128657088397396) (lf 11476967587) (lf 11476967587)) (lf 8412670170696942895236) (lf 61029808136231) (lf 3375425))) (node (node (node (lf 1351813) (lf 57349) (lf 1351813) (lf 1351813)) (lf 1053944579064430763) (lf 13893198023) (lf 1957999)) (node (node (lf 10403111059) (lf 15436144742) (lf 10403111059) (lf 10403111059)) (lf 12819308695) (lf 136903762026697) (lf 1702429936700964922)) (node (node (lf 2214830101) (lf 125355600674856) (lf 2214830101) (lf 2214830101)) (lf 1135011022027194524) (lf 140202833862863) (lf 3260685)) (node (node (lf 125905692565667) (lf 15436824678) (lf 125905692565667) (lf 125905692565667)) (lf 127007486173379) (lf 128108608659625) (lf 3162443))) (node (node (node (lf 110512261243017) (lf 13422362629) (lf 110512261243017) (lf 110512261243017)) (lf 12684992677) (lf 132506252353741) (lf 140203773485287)) (node (node (lf 99516339626131) (lf 12080783412) (lf 99516339626131) (lf 99516339626131)) (lf 8120639513) (lf 121510733373595) (lf 8523735103)) (node (node (lf 8117414157133615939732) (lf 16107601972) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228358177) (lf 1585320401457348688) (lf 3277079)) (node (node (lf 96218610196643) (lf 136354743648356) (lf 96218610196643) (lf 96218610196643)) (lf 128107132035269) (lf 136904835670185) (lf 3539287))) (node (node (node (lf 1679517) (lf 1966085) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 1744981) (lf 141303419347177)) (node (node (lf 14429659287) (lf 15436226662) (lf 14429659287) (lf 14429659287)) (lf 105016045559963) (lf 123709890978005) (lf 141304358969585)) (node (node (lf 1318945) (lf 116561655005256) (lf 1318945) (lf 1318945)) (lf 1613893) (lf 1876069) (lf 3424553)) (node (node (lf 10920724719606218145828) (lf 139654620758136) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 981897982156300482) (lf 129758144315562) (lf 3408231)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (lf 25841543503907) (lf 8707854109071898132676) (lf 132507057823949)) (node (node (lf 401425) (lf 13422878792) (lf 401425) (lf 401425)) (lf 1387139475112755220) (lf 123709622509781) (lf 140754200363224)) (node (node (lf 7969822190145161576584) (lf 128653061865496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 95509714816837451367415836) (lf 53332690001999) (lf 3416479)) (node (node (lf 29139809902627) (lf 139652204838996) (lf 29139809902627) (lf 29139809902627)) (lf 47833655337027) (lf 196819494158374) (lf 3522881))) (node (node (node (lf 188423) (lf 139269) (lf 188423) (lf 188423)) (lf 4094042157) (lf 16040714439) (lf 69826438291535)) (node (node (lf 29138736029715) (lf 1966215) (lf 29138736029715) (lf 29138736029715)) (lf 12349390998) (lf 123709622395033) (lf 1711436585126035516)) (node (node (lf 6241624093) (lf 136350717116456) (lf 6241624093) (lf 6241624093)) (lf 8523341883) (lf 122610245099679) (lf 3211535)) (node (node (lf 125906229469349) (lf 16913219708) (lf 125906229469349) (lf 125906229469349)) (lf 8486466154191170060422) (lf 136904835915977) (lf 3342673))) (node (node (node (lf 237585) (lf 14362001413) (lf 237585) (lf 237585)) (lf 1433647) (lf 8855446076609906966672) (lf 140203773485231)) (node (node (lf 117110136316053) (lf 13422960712) (lf 117110136316053) (lf 117110136316053)) (lf 16711622837) (lf 14698504347) (lf 141304358887647)) (node (node (lf 6375858207) (lf 109963645616186) (lf 6375858207) (lf 6375858207)) (lf 1441185969646010416) (lf 1585320401457250336) (lf 3473689)) (node (node (lf 15503532199) (lf 16108011622) (lf 15503532199) (lf 15503532199)) (lf 8560262142083443769540) (lf 9150634525732254580904) (lf 3318163))) (node (node (node (lf 385041) (lf 16912449541) (lf 385041) (lf 385041)) (lf 16040583343) (lf 186922681532436) (lf 9445818464107210014928)) (node (node (lf 7895918115861830975622) (lf 1966225) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104466222637210) (lf 121510733455565) (lf 141304224751841)) (node (node (lf 2214830105) (lf 125357748158536) (lf 2214830105) (lf 2214830105)) (lf 55531042021443) (lf 195719848296484) (lf 3195179)) (node (lf 10920724719606218129416) (lf 5436448837) (lf 59930565189709) (lf 3178861)))) (node (node (node (node (lf 873787397950718084) (lf 3441021) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204227498147) (lf 7449747535) (lf 139104127590605)) (node (node (lf 1450129) (lf 14362402902) (lf 1450129) (lf 1450129)) (lf 103915996881045) (lf 136904298930391) (lf 1153058409375531192)) (node (node (lf 120407194837147) (lf 139648178307096) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021037) (lf 69825498701855) (lf 3547567)) (node (node (lf 55528357437477) (lf 126458199326806) (lf 55528357437477) (lf 55528357437477)) (lf 56630687883331) (lf 130857454854342) (lf 3342661))) (node (node (node (lf 1237127) (lf 10200743941) (lf 1237127) (lf 1237127)) (lf 7315365933) (lf 53331750412361) (lf 140203907735787)) (node (node (lf 46731190542357) (lf 16912539772) (lf 46731190542357) (lf 46731190542357)) (lf 3825639465) (lf 8265118743802991411352) (lf 139104127525053)) (node (node (lf 12684861595) (lf 109963242962996) (lf 12684861595) (lf 12684861595)) (lf 12819325103) (lf 140202699579551) (lf 3326223)) (node (node (lf 8412526040113556504708) (lf 128657893703776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1477220814650114056) (lf 132506789388489) (lf 3473749))) (node (node (node (lf 9887797121271134814212) (lf 15033171973) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228243495) (lf 1745091) (lf 9372026984762366017710)) (node (node (lf 1237015) (lf 14362484822) (lf 1237015) (lf 1237015)) (lf 101716973658265) (lf 68725987057749) (lf 140754603065566)) (node (node (lf 14966595743) (lf 123157785346106) (lf 14966595743) (lf 14966595743)) (lf 1441184869865881632) (lf 141302345474209) (lf 3277083)) (node (node (lf 15503581351) (lf 16108044394) (lf 15503581351) (lf 15503581351)) (lf 8560262142083443769480) (lf 61030211084363) (lf 3514795))) (node (node (node (lf 1433745) (lf 1187847) (lf 1433745) (lf 1433745)) (lf 3288703017) (lf 990910679573102740) (lf 9445818464106941382832)) (node (node (lf 10330428896601853558792) (lf 16912621692) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1548349) (lf 139103053766813) (lf 1157564759124410592)) (node (node (lf 123705863954585) (lf 136352864600136) (lf 123705863954585) (lf 123705863954585)) (lf 97926681079912863791333380) (lf 128108474179749) (lf 3424565)) (node (lf 101716705222821) (lf 7315497029) (lf 13429720636300764741676) (lf 3285391))))) (node (node (node (node (node (lf 548899) (lf 3408249) (lf 548899) (lf 548899)) (lf 6789194545579406164104) (lf 15906480331) (lf 132507057873069)) (node (node (lf 1433759) (lf 11274616839) (lf 1433759) (lf 1433759)) (lf 1080961229026328720) (lf 188022327394326) (lf 25233924152)) (node (node (lf 119307817394327) (lf 102264782405656) (lf 119307817394327) (lf 119307817394327)) (lf 33539064504349) (lf 139103053717661) (lf 3187075)) (node (node (lf 2617548835) (lf 123159530176596) (lf 2617548835) (lf 2617548835)) (lf 125907840344261) (lf 129757741613220) (lf 3277117))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (lf 129205167022243) (lf 14027448519) (lf 9298240007368015970476)) (node (node (lf 10134659219) (lf 15301640199) (lf 10134659219) (lf 10134659219)) (lf 103366241058964) (lf 123709622493385) (lf 1040491)) (node (node (lf 837756402579759250) (lf 117659019165736) (lf 837756402579759250) (lf 837756402579759250)) (lf 1135011022429913260) (lf 140202833862875) (lf 3178765)) (node (node (lf 99517145063587) (lf 139652339056726) (lf 99517145063587) (lf 99517145063587)) (lf 118211393167559) (lf 132506789404901) (lf 3408201))) (node (node (node (lf 79790579942186610048679940) (lf 12080685108) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686309) (lf 132506252353743) (lf 132507192058031)) (node (node (lf 83418980840616371454885892) (lf 11274616849) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 66524279119897) (lf 122610379350219) (lf 1153060608667254972)) (node (node (lf 12684861589) (lf 125356405981236) (lf 12684861589) (lf 12684861589)) (lf 17114325167) (lf 9371950412022486253726) (lf 3162391)) (node (node (lf 56628003266595) (lf 126459138850916) (lf 56628003266595) (lf 56628003266595)) (lf 119311039013063) (lf 136905372803273) (lf 3424599))) (node (node (node (lf 1417349) (lf 15436128358) (lf 1417349) (lf 1417349)) (lf 12819243183) (lf 1794243) (lf 132507192107241)) (node (node (lf 10256777031044682629126) (lf 15301640209) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1531963) (lf 68725718556701) (lf 141304359002361)) (node (node (lf 14966579351) (lf 136351925076026) (lf 14966579351) (lf 14966579351)) (lf 1614019) (lf 9445746397716005126304) (lf 3211559)) (node (node (lf 26940786663433) (lf 16913399932) (lf 26940786663433) (lf 26940786663433)) (lf 129207314784459) (lf 130857723322570) (lf 3506533)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (lf 8560118009301034123400) (lf 14832738501) (lf 139104127639757)) (node (node (lf 1187857) (lf 12482723847) (lf 1187857) (lf 1187857)) (lf 33538661720085) (lf 14967038103) (lf 141303956185273)) (node (node (lf 7969714099905612644488) (lf 123155503644696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8389107765) (lf 9298167940976811278492) (lf 3252619)) (node (node (lf 11476983971) (lf 16107864148) (lf 11476983971) (lf 11476983971)) (lf 8412670172895966150788) (lf 196819964190790) (lf 3408193))) (node (node (node (lf 1613957) (lf 1105925) (lf 1613957) (lf 1613957)) (lf 1417261) (lf 14966972619) (lf 69826438324327)) (node (node (lf 1237139) (lf 15704342535) (lf 1237139) (lf 1237139)) (lf 12819161239) (lf 119311307448473) (lf 2072701)) (node (node (lf 6241394717) (lf 126455112319016) (lf 6241394717) (lf 6241394717)) (lf 1564735) (lf 140202833862815) (lf 3293453)) (node (node (lf 125906229436579) (lf 15705260138) (lf 125906229436579) (lf 125906229436579)) (lf 127008023044291) (lf 136905372803303) (lf 3195211))) (node (node (node (lf 6198790635083801870468) (lf 13422862408) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218149) (lf 132506252353737) (lf 131407411994831)) (node (node (lf 117110136283283) (lf 12482723857) (lf 117110136283283) (lf 117110136283283)) (lf 66524279021593) (lf 14967070923) (lf 8523604031)) (node (node (lf 1302559) (lf 136351522422836) (lf 1302559) (lf 1302559)) (lf 4228259873) (lf 12986944728738600452128) (lf 3375385)) (node (node (lf 11342766243) (lf 138553766936676) (lf 11342766243) (lf 11342766243)) (lf 128107668906181) (lf 9150666052579048063176) (lf 3195229))) (node (node (node (lf 1679533) (lf 1966213) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 51132995510293) (lf 132507057856721)) (node (node (lf 10671546515) (lf 15704342545) (lf 10671546515) (lf 10671546515)) (lf 103916399583387) (lf 123709890977997) (lf 141304358969569)) (node (node (lf 2214846489) (lf 117661166649416) (lf 2214846489) (lf 2214846489)) (lf 46734143692867) (lf 59930162274341) (lf 3457321)) (node (node (lf 10920688686960707141640) (lf 139654889193596) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1053955576194228418) (lf 130857655943338) (lf 3424615)))) (node (node (node (node (lf 1335443) (lf 3277179) (lf 1335443) (lf 1335443)) (lf 10994736881380318609451) (lf 1695823) (lf 132507057823917)) (node (node (lf 663569) (lf 14227767303) (lf 663569) (lf 663569)) (lf 11363464596172608667668) (lf 119311441764553) (lf 140754200363192)) (node (node (lf 7969822190145161560200) (lf 16107372568) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399665325) (lf 69825498701911) (lf 3449251)) (node (node (lf 55528088969251) (lf 14631485526) (lf 55528088969251) (lf 55528088969251)) (lf 56629748359235) (lf 1612349146650951718) (lf 3547567))) (node (node (node (lf 319495) (lf 1187845) (lf 319495) (lf 319495)) (lf 7315267629) (lf 16040845519) (lf 69826438291503)) (node (node (lf 46730922074131) (lf 16643981319) (lf 46730922074131) (lf 46730922074131)) (lf 104465954029718) (lf 136904298930329) (lf 141304224653533)) (node (node (lf 85837127663781805736280084) (lf 138549740404776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8523341871) (lf 140202699612367) (lf 3244303)) (node (node (lf 125906229502117) (lf 17047437438) (lf 125906229502117) (lf 125906229502117)) (lf 8486466157489704943750) (lf 136904835915945) (lf 3375445))) (node (node (node (lf 368657) (lf 14362386518) (lf 368657) (lf 368657)) (lf 3288719399) (lf 8855446076609906933904) (lf 140203773452495)) (node (node (lf 117110136348821) (lf 14227767313) (lf 117110136348821) (lf 117110136348821)) (lf 12416524441) (lf 999920078253801626) (lf 141304358887615)) (node (node (lf 10805829787) (lf 116560715481146) (lf 10805829787) (lf 10805829787)) (lf 1441185969646010400) (lf 1585320401323032608) (lf 3490073)) (node (node (lf 11745419427) (lf 136354877866086) (lf 11745419427) (lf 11745419427)) (lf 7969930299079227113608) (lf 9150666052579047833768) (lf 3408225))) (node (node (node (lf 647185) (lf 16912523388) (lf 647185) (lf 647185)) (lf 8781505959783715651750) (lf 1531274456545656852) (lf 9445818464107210014896)) (node (node (lf 1253401) (lf 16643981329) (lf 1253401) (lf 1253401)) (lf 855787295844155546) (lf 139103053766869) (lf 141304224686305)) (node (node (lf 6509830173) (lf 126457259802696) (lf 6509830173) (lf 6509830173)) (lf 46734412161093) (lf 1603340847750348836) (lf 3309873)) (node (lf 128104447402149) (lf 6241787981) (lf 59930565189677) (lf 3195245)))) (node (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (lf 129205167038635) (lf 6375989319) (lf 139104127590573)) (node (node (lf 1712273) (lf 1785863) (lf 1712273) (lf 1712273)) (lf 846777897163456660) (lf 123709622509721) (lf 1153058409375531192)) (node (node (lf 120409073885339) (lf 98967321215016) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021021) (lf 69825364418639) (lf 3383707)) (node (node (lf 55528894308389) (lf 128657222615126) (lf 55528894308389) (lf 55528894308389)) (lf 56630687948871) (lf 130857454854310) (lf 3162439))) (node (node (node (lf 1368199) (lf 10201636888) (lf 1368199) (lf 1368199)) (lf 11879686315) (lf 53331750395977) (lf 132507192090831)) (node (node (lf 46732801155093) (lf 17046683655) (lf 46732801155093) (lf 46732801155093)) (lf 3825639449) (lf 9150593986187843240088) (lf 140754468831452)) (node (node (lf 14832345243) (lf 116560312827956) (lf 14832345243) (lf 14832345243)) (lf 12819325087) (lf 9371954918371161194702) (lf 3522835)) (node (node (lf 8412526040113757855876) (lf 16107962464) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1477224663142154248) (lf 132506789388457) (lf 3490133))) (node (node (node (lf 1286289) (lf 15033475168) (lf 1286289) (lf 1286289)) (lf 7449468967) (lf 1745043) (lf 8855513644349823500462)) (node (node (lf 47830433718291) (lf 1785873) (lf 47830433718291) (lf 47830433718291)) (lf 136901614280873) (lf 53332555767837) (lf 140754603065534)) (node (node (lf 10671579287) (lf 125356808634426) (lf 10671579287) (lf 10671579287)) (lf 4765294659) (lf 141302345441441) (lf 3490077)) (node (node (lf 8486285992611741450374) (lf 136355146301546) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8560262142083443753096) (lf 131407546245323) (lf 3375461))) (node (node (node (lf 1695889) (lf 1105937) (lf 1695889) (lf 1695889)) (lf 11215841098488869093392) (lf 1761367) (lf 9445818463007429755056)) (node (node (lf 10330428900450345598984) (lf 17046683665) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 4094124085) (lf 139103322218709) (lf 1157564759124345056)) (node (node (lf 123705863938201) (lf 138551887888456) (lf 123705863938201) (lf 123705863938201)) (lf 112713432342723) (lf 130307497435301) (lf 3473717)) (node (lf 128104984289445) (lf 7315628109) (lf 13429788191944845393964) (lf 3342703))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424633) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123428) (lf 14027432133) (lf 139104127639781)) (node (node (lf 1695903) (lf 11275395112) (lf 1695903) (lf 1695903)) (lf 1080961228892078224) (lf 1540282755446259734) (lf 25233924152)) (node (node (lf 101715094462601) (lf 116558433779736) (lf 101715094462601) (lf 101715094462601)) (lf 68723570860085) (lf 9298167940976811344076) (lf 3195139)) (node (node (lf 1306066984232058915) (lf 125358553464916) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 125908377215173) (lf 1062977070777794724) (lf 3309887))) (node (node (node (lf 1122437) (lf 3441023) (lf 1122437) (lf 1122437)) (lf 837765199746654370) (lf 14966989007) (lf 9298226494919463764140)) (node (node (lf 10403094675) (lf 15301927012) (lf 10403094675) (lf 10403094675)) (lf 846777897163456660) (lf 136904298930389) (lf 1040443)) (node (node (lf 981871590655615122) (lf 14631108648) (lf 981871590655615122) (lf 981871590655615122)) (lf 1135011022429913244) (lf 123710025195679) (lf 3195149)) (node (node (lf 125905424130211) (lf 15034171488) (lf 125905424130211) (lf 125905424130211)) (lf 127007486189767) (lf 136904835916005) (lf 3457353))) (node (node (node (lf 79791760533807327459983364) (lf 12482723845) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12685025453) (lf 123709085556937) (lf 140203907735759)) (node (node (lf 86321931657363) (lf 11275477032) (lf 86321931657363) (lf 86321931657363)) (lf 3825541145) (lf 14832853195) (lf 2089087)) (node (node (lf 14832345237) (lf 126455917625396) (lf 14832345237) (lf 14832345237)) (lf 17114325151) (lf 1843297) (lf 3211543)) (node (node (lf 10846892702916925472774) (lf 128658162139236) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 119310502125705) (lf 136905372803241) (lf 3473751))) (node (node (node (lf 1679493) (lf 15704342533) (lf 1679493) (lf 1679493)) (lf 16040468655) (lf 1794195) (lf 141303419363561)) (node (node (lf 10268893331) (lf 15302008932) (lf 10268893331) (lf 10268893331)) (lf 11584834534455803985946) (lf 12839492374438441746460) (lf 141304359002353)) (node (node (lf 14966841503) (lf 138550948364346) (lf 14966841503) (lf 14966841503)) (lf 1630403) (lf 9445746397715736690848) (lf 3227943)) (node (node (lf 26940786647049) (lf 17047617662) (lf 26940786647049) (lf 26940786647049)) (lf 129207314800843) (lf 130857723322538) (lf 3539301)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (lf 8560118009301034107016) (lf 15906480325) (lf 139104127639725)) (node (node (lf 139273) (lf 12483354682) (lf 139273) (lf 139273)) (lf 1387141674337476644) (lf 14430036119) (lf 141303956054201)) (node (node (lf 7969822190145161576596) (lf 125354526933016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8389107757) (lf 9298167940976408625308) (lf 3326211)) (node (node (lf 93469629776035) (lf 136353669906516) (lf 93469629776035) (lf 93469629776035)) (lf 8412670172896167501956) (lf 196819964190758) (lf 3440961))) (node (node (node (lf 1105927) (lf 1089543) (lf 1105927) (lf 1105927)) (lf 7315234859) (lf 16040714443) (lf 61030076833871)) (node (node (lf 1269907) (lf 15704580202) (lf 1269907) (lf 1269907)) (lf 12752191654) (lf 136903762026649) (lf 8389501021)) (node (node (lf 4093878293) (lf 128654135607336) (lf 4093878293) (lf 4093878293)) (lf 4228341807) (lf 122610245099727) (lf 3326221)) (node (node (lf 99517413531813) (lf 1966298) (lf 99517413531813) (lf 99517413531813)) (lf 127008023109831) (lf 132506789404873) (lf 3178833))) (node (node (node (lf 7379382255801213173892) (lf 14227767301) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906349229) (lf 8265082710607389065360) (lf 131407411994799)) (node (node (lf 99516339658901) (lf 12483436602) (lf 99516339658901) (lf 99516339658901)) (lf 12416622761) (lf 14967070875) (lf 69826438225983)) (node (node (lf 2214846487) (lf 138550545711156) (lf 2214846487) (lf 2214846487)) (lf 4094042145) (lf 1585320401457348640) (lf 3408153)) (node (node (lf 127004935774371) (lf 139653278580836) (lf 127004935774371) (lf 127004935774371)) (lf 128106595131529) (lf 9150666052579048063144) (lf 3277149))) (node (node (node (lf 918828892453732484) (lf 16643981317) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226791) (lf 186923151433796) (lf 141303419314385)) (node (node (lf 14429642899) (lf 15704662122) (lf 14429642899) (lf 14429642899)) (lf 105015911211163) (lf 139103322218715) (lf 141304358904033)) (node (node (lf 53328528793625) (lf 14631370824) (lf 53328528793625) (lf 53328528793625)) (lf 46734412128323) (lf 195720318328900) (lf 3506473)) (node (lf 10920724715757726105608) (lf 1679437) (lf 1941613) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (lf 129204361732267) (lf 5436465223) (lf 139104396091597)) (node (node (lf 1187977) (lf 14228185172) (lf 1187977) (lf 1187977)) (lf 103916265447589) (lf 119311441764505) (lf 140754200232120)) (node (node (lf 1269787) (lf 136349643374616) (lf 1269787) (lf 1269787)) (lf 103916399665309) (lf 53332690001951) (lf 3482023)) (node (node (lf 55528894275619) (lf 123159664394326) (lf 55528894275619) (lf 55528894275619)) (lf 56630151028807) (lf 131407277777063) (lf 3490115))) (node (node (node (lf 581639) (lf 1089553) (lf 581639) (lf 581639)) (lf 4094009381) (lf 8781650092566125297862) (lf 13503584176538449985582)) (node (node (lf 46731190509587) (lf 16644104312) (lf 46731190509587) (lf 46731190509587)) (lf 12752044182) (lf 136903761928345) (lf 141304224653501)) (node (node (lf 10805813403) (lf 139649252048936) (lf 10805813403) (lf 10805813403)) (lf 8523341855) (lf 140202699612319) (lf 3260687)) (node (node (lf 6641602578041397330052) (lf 125359358771296) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1646665) (lf 128108608430249) (lf 3391829))) (node (node (node (lf 630801) (lf 1785861) (lf 630801) (lf 630801)) (lf 4228259887) (lf 1761493) (lf 140203773452463)) (node (node (lf 7822122132367603810436) (lf 14228267092) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16711622825) (lf 1810525) (lf 141304358756543)) (node (node (lf 10805829783) (lf 117660227125306) (lf 10805829783) (lf 10805829783)) (lf 1441185969645944864) (lf 141302345490649) (lf 3522841)) (node (node (lf 127005338427555) (lf 138553901154406) (lf 127005338427555) (lf 127005338427555)) (lf 8560226109437932765320) (lf 9150666052578913616040) (lf 3440993))) (node (node (node (lf 9961593105864873607174) (lf 17046683653) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 14832836821) (lf 8892402629997261095088)) (node (node (lf 13745439023113) (lf 16644186232) (lf 13745439023113) (lf 13745439023113)) (lf 103366643761306) (lf 121510733455517) (lf 141303956250849)) (node (node (lf 6509830169) (lf 128656283091016) (lf 6509830169) (lf 6509830169)) (lf 55531042054213) (lf 130307766132933) (lf 3375413)) (node (lf 128105521160359) (lf 7315529805) (lf 68726792429645) (lf 3309933)))) (node (node (node (node (lf 73733) (lf 3506557) (lf 73733) (lf 73733)) (lf 102816082649251) (lf 7449731143) (lf 9298240007368016167116)) (node (node (lf 1204243) (lf 1785991) (lf 1204243) (lf 1204243)) (lf 103366442524836) (lf 136903762043081) (lf 1040509)) (node (node (lf 120407194820755) (lf 102265856147496) (lf 120407194820755) (lf 120407194820755)) (lf 139100905971885) (lf 69825364418591) (lf 3178761)) (node (node (lf 55528894341157) (lf 16107880534) (lf 55528894341157) (lf 55528894341157)) (lf 98530627489893313900199942) (lf 127558852591782) (lf 3211591))) (node (node (node (lf 1630343) (lf 11274616837) (lf 1630343) (lf 1630343)) (lf 11611234469) (lf 12396576851988690042896) (lf 132507192090799)) (node (node (lf 46732801187861) (lf 17046757502) (lf 46732801187861) (lf 46732801187861)) (lf 8120639541) (lf 9150562459341049888920) (lf 140754468831420)) (node (node (lf 10805813397) (lf 117659824472116) (lf 10805813397) (lf 10805813397)) (lf 17114325179) (lf 8265145767599913156766) (lf 3178773)) (node (node (lf 1368103) (lf 136354475212896) (lf 1368103) (lf 1368103)) (lf 1477224663142137864) (lf 136904835899593) (lf 3539285))) (node (node (node (lf 1417361) (lf 15301640197) (lf 1417361) (lf 1417361)) (lf 7449600047) (lf 1794263) (lf 9372026984762365821102)) (node (node (lf 47830836387863) (lf 1786001) (lf 47830836387863) (lf 47830836387863)) (lf 136901614280857) (lf 68725987057741) (lf 140754602934462)) (node (node (lf 12819095707) (lf 126456320278586) (lf 12819095707) (lf 12819095707)) (lf 1450199766641705027) (lf 9445746397716005191888) (lf 3359011)) (node (node (lf 1384489) (lf 138554169589866) (lf 1384489) (lf 1384489)) (lf 1486246156383649867) (lf 131407546245291) (lf 3391845))) (node (node (node (lf 1302663) (lf 1187975) (lf 1302663) (lf 1302663)) (lf 132503030849705) (lf 52232641372183) (lf 2039929)) (node (node (lf 10330428900450345582600) (lf 17046839422) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 4094124061) (lf 139103322218701) (lf 1157564758855909600)) (node (node (lf 725166411895472272) (lf 139651399532616) (lf 725166411895472272) (lf 725166411895472272)) (lf 117111478853827) (lf 129757943210180) (lf 3506485)) (node (lf 101716168319113) (lf 14027432139) (lf 132507057873125) (lf 3482023))))) (node (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 14832771277) (lf 130307900350669)) (node (node (lf 1695919) (lf 12080021511) (lf 1695919) (lf 1695919)) (lf 1482805) (lf 14564384919) (lf 25233924152)) (node (node (lf 119309428007063) (lf 117657945423896) (lf 119309428007063) (lf 119309428007063)) (lf 4094074925) (lf 8265136760400524181660) (lf 3219847)) (node (node (lf 11208532131) (lf 126458065109076) (lf 11208532131) (lf 11208532131)) (lf 7822338331541218279556) (lf 1892455) (lf 3350935))) (node (node (node (lf 1220741) (lf 3506559) (lf 1220741) (lf 1220741)) (lf 1053937981860438178) (lf 16040730831) (lf 9298240007367613317292)) (node (node (lf 1220755) (lf 15435874311) (lf 1220755) (lf 1220755)) (lf 12819308711) (lf 123709622493337) (lf 876603)) (node (node (lf 1286173) (lf 123156577386536) (lf 1286173) (lf 1286173)) (lf 1135011022429847708) (lf 140202833862871) (lf 3244301)) (node (node (lf 99517413499043) (lf 15302606948) (lf 99517413499043) (lf 99517413499043)) (lf 127008023060679) (lf 128108608659657) (lf 3490121))) (node (node (node (lf 79791760605864921497911300) (lf 12483338298) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906250925) (lf 132505178579145) (lf 140203907735727)) (node (node (lf 99516071190675) (lf 12080021521) (lf 99516071190675) (lf 99516071190675)) (lf 8120639529) (lf 14832853147) (lf 8523735135)) (node (node (lf 14832607389) (lf 128654940913716) (lf 14832607389) (lf 14832607389)) (lf 1144019321196232862) (lf 53332690051153) (lf 3227927)) (node (node (lf 10847144907794593103878) (lf 16107995236) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 119311039013061) (lf 132506789159081) (lf 3490135))) (node (node (node (lf 1417373) (lf 15704563818) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 981902380739608722) (lf 132507192074449)) (node (node (lf 10671562903) (lf 15435874321) (lf 10671562903) (lf 10671562903)) (lf 105016045559979) (lf 12839492372788570325020) (lf 141304359002337)) (node (node (lf 8191210140627843104918) (lf 139650460008506) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1663171) (lf 9445746396616225063072) (lf 3408169)) (node (node (lf 89462576903014139050622984) (lf 138555109113976) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 129207314768067) (lf 1071986469458493610) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 15906611405) (lf 139104396091621)) (node (node (lf 270353) (lf 13422362631) (lf 270353) (lf 270353)) (lf 1387141674337476628) (lf 122609976533143) (lf 136904835801273)) (node (node (lf 7969822186296669536392) (lf 126454038577176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570810925) (lf 1826911) (lf 3350935)) (node (node (lf 1351717) (lf 138552693194836) (lf 1351717) (lf 1351717)) (lf 1630279) (lf 1612349146650951718) (lf 3473729))) (node (node (node (lf 73735) (lf 1106053) (lf 73735) (lf 73735)) (lf 3288703013) (lf 14966972615) (lf 61030076833839)) (node (node (lf 1220629) (lf 1966087) (lf 1220629) (lf 1220629)) (lf 12752191638) (lf 136904298930377) (lf 8389369917)) (node (node (lf 6241361941) (lf 16107503656) (lf 6241361941) (lf 6241361941)) (lf 4228341791) (lf 140202699612375) (lf 3162383)) (node (node (lf 125905692598437) (lf 16644784248) (lf 125905692598437) (lf 125905692598437)) (lf 7896134315035445444742) (lf 132506789404841) (lf 3211601))) (node (node (node (lf 7379454313395251101828) (lf 14228168788) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707709976289488486564) (lf 8855378520966094717072) (lf 140203773485263)) (node (node (lf 117108525703317) (lf 13422362641) (lf 117108525703317) (lf 117108525703317)) (lf 12416622745) (lf 122610245001371) (lf 1720444884026638398)) (node (node (lf 4228112407) (lf 139650057355316) (lf 4228112407) (lf 4228112407)) (lf 11806195463340117327904) (lf 12986944728738600452128) (lf 3424537)) (node (node (lf 11745435815) (lf 128658296356966) (lf 11745435815) (lf 11745435815)) (lf 128107668971721) (lf 8855486620552901755048) (lf 3342685))) (node (node (node (lf 253969) (lf 16644087928) (lf 253969) (lf 253969)) (lf 16040452263) (lf 186923151433748) (lf 141303419314353)) (node (node (lf 14429708439) (lf 1966097) (lf 14429708439) (lf 14429708439)) (lf 104466222637226) (lf 123709890977949) (lf 141304224751857)) (node (node (lf 6509830175) (lf 123158724870216) (lf 6509830175) (lf 6509830175)) (lf 55530505150531) (lf 195720318328868) (lf 3522857)) (node (lf 10920724719606218145800) (lf 7315497035) (lf 68726792478821) (lf 3506535)))) (node (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 6376005711) (lf 139104396091565)) (node (node (lf 1319057) (lf 14362001415) (lf 1319057) (lf 1319057)) (lf 103916265447573) (lf 123709622509769) (lf 136904768684216)) (node (node (lf 1270046982769180699) (lf 138548666662936) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 139100906021045) (lf 69825498701903) (lf 3514795)) (node (node (lf 29140078370853) (lf 125358687682646) (lf 29140078370853) (lf 29140078370853)) (lf 56630687899719) (lf 128108608413863) (lf 3195205))) (node (node (node (lf 1122439) (lf 1187973) (lf 1122439) (lf 1122439)) (lf 7315234853) (lf 1712209) (lf 132507192090855)) (node (node (lf 46732801122323) (lf 16912449543) (lf 46732801122323) (lf 46732801122323)) (lf 1515577) (lf 9150593986187843240136) (lf 141304224522429)) (node (node (lf 10537361557) (lf 102266661453876) (lf 10537361557) (lf 10537361557)) (lf 11732696719070832476190) (lf 140202699579599) (lf 3293455)) (node (node (lf 8412490009117514285188) (lf 126458870415456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1477224663142154308) (lf 136905372803301) (lf 3424597))) (node (node (node (lf 630813) (lf 1785989) (lf 630813) (lf 630813)) (lf 7449485359) (lf 1794261) (lf 9372026984762366017742)) (node (node (lf 7822230220957683957892) (lf 14362001425) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16711622809) (lf 53332555767885) (lf 140203773386943)) (node (node (lf 12819112095) (lf 14631256122) (lf 12819112095) (lf 12819112095)) (lf 1441185969377509408) (lf 123709890961617) (lf 3162395)) (node (node (lf 15503515811) (lf 139653412798566) (lf 15503515811) (lf 15503515811)) (lf 8560262138234951729288) (lf 1925227) (lf 3490145))) (node (node (node (lf 1302673) (lf 17046741118) (lf 1302673) (lf 1302673)) (lf 3288719401) (lf 14564368533) (lf 9445818464107209818288)) (node (node (lf 10330428900450345598996) (lf 16912449553) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 104466155389082) (lf 139103053766861) (lf 1157564759124410608)) (node (node (lf 88521357631641) (lf 16107765832) (lf 88521357631641) (lf 88521357631641)) (lf 55531042086981) (lf 130307766132901) (lf 3391797)) (node (lf 128104447402121) (lf 6241755205) (lf 68726792429613) (lf 3342701)))) (node (node (node (node (lf 172037) (lf 3539325) (lf 172037) (lf 172037)) (lf 129204361715875) (lf 7449862223) (lf 9298240007368016167084)) (node (node (lf 1543675923) (lf 15033171975) (lf 1543675923) (lf 1543675923)) (lf 103366442524820) (lf 119311441666201) (lf 1024107)) (node (node (lf 120409073901723) (lf 109962437656616) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971869) (lf 123710025195735) (lf 3211529)) (node (node (lf 88253503491431971867082756) (lf 136353804124246) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 98531217785703672605851654) (lf 1071984270166769830) (lf 3227975))) (node (node (node (lf 1122313) (lf 11275378728) (lf 1122313) (lf 1122313)) (lf 12684992683) (lf 132505178595533) (lf 140203907735783)) (node (node (lf 83417800140907063963435012) (lf 10200743953) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 31339638497305) (lf 9150593986187843141784) (lf 140754468700348)) (node (node (lf 12684894365) (lf 14631206964) (lf 12684894365) (lf 12684894365)) (lf 140200551866543) (lf 9371954918371161194654) (lf 3195157)) (node (node (lf 56627600613411) (lf 138553498501216) (lf 56627600613411) (lf 56627600613411)) (lf 114912455614661) (lf 136904835899561) (lf 3359063))) (node (node (node (lf 1679505) (lf 15301910628) (lf 1679505) (lf 1679505)) (lf 11879702699) (lf 1761475) (lf 9372026984762097385646)) (node (node (lf 47830836371475) (lf 15033171985) (lf 47830836371475) (lf 47830836371475)) (lf 136901614182553) (lf 68725987057693) (lf 1153061708313116862)) (node (node (lf 14966579355) (lf 128655343566906) (lf 14966579355) (lf 14966579355)) (lf 13356277955) (lf 8302034753247350751392) (lf 3391779)) (node (node (lf 26940786663461) (lf 139653681234026) (lf 26940786663461) (lf 26940786663461)) (lf 120410416455883) (lf 130307900137643) (lf 3424613))) (node (node (node (lf 1433735) (lf 10200743943) (lf 1433735) (lf 1433735)) (lf 132503030833321) (lf 188022797295686) (lf 3080313)) (node (node (lf 88520954929301) (lf 92369177608216) (lf 88520954929301) (lf 88520954929301)) (lf 8389107771) (lf 139103322218653) (lf 1157563659344281824)) (node (node (lf 1008894837821505680) (lf 117661971955796) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 125907571876035) (lf 129757943210148) (lf 3522869)) (node (lf 128105521160357) (lf 13758980293) (lf 139104396091627) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ad63b385909557013c088810f027a055c0bf4aa98d261a54550ca9b0ea31ee438a87e10ea12a6e2568ae294f718e45184a63837a0ac23e1c00105ae20e23d3c8070f851db641187be8e1f1c3c0de8a508ed71ba4434476794961f6a387c5bd0e1e2a6a3a8c8690b6e2bf2387cad910b90006000886d05921c3a39cc3970b151c3e0008aa110d9071e03a870f0e71000606c8ab501ba1d4442082bb0ea221040e38021003e007414880010eee1df438887170e9a1eec07e8aad109a12940ba88588ea3071c5738a51037a007c00e8aab10b21d9c38a875116011d9e3b587a51551071e010801f003a071c42082bb05221ddc388874d01fa05d457f44fb8046007453d85b31092298c4304001800205d442c8169159221040118021003e007434a869115ba0b54424883d160607c43b3876d0e221c5c3bb87b50f4e0a4c1de830b086e21c42b384d509f611cc4264b038042007c1a68293149f21a43bd85b70e2a21743f08aea8003007400f80fd0ea21c543d2876b0046008434a8add05aa212441e8a4f077207b40f88277072e0002580c17501f92bfe3b2885895fb2bac42e4afb86562a8a57cc7b5102e1f4a57bc7110f6a11c255acab510a12bd6168869695e70c5c3604ad995b22baa578c12105ed2bbe308806c8edf1c643b74769900e1da20e3caa315de21d419e86e3038d2bbe34e88710dde21a2576ca85148d2bae01180210ae12ba61c2857c958318545604ae7856e008c00e82bb058a210441e8a5103a21a4c43085c91092298e573839714c61fba573c1bd03a21724430884915cb0e5c2c84ae3955a2132570c39708fd2b7e0e8859a9553008c010801d14a20b440de8693153607b4554884895bb1a4456dc5c310d12b66561876695af14dc56ac6530db12b4e1d3859895a307445444a8f8db62a3c36e4acf84da0222566c7130fa92b2e2d5869095930b4434a4ac7958a1e2a54dc021003a172454d4ac5902e1dda561c8170fb92b0630b806c957f03f44058abd8fb21d4a55dc5c30d212ae638988048eaf203c3ab4ab7900a201c3c64ab588ba215253dc5c914f52ace26a82f90d7d2ac62d581da955f0c5c1784aad8046007c2384aab8046008400f801d14a20b4434a84a5095e213442484710f6a1c443b387a303da2aa61dc883d154f0e5c0e88860954b11c44264aa385a20aba550c023003e1a0c40187110f6a11c442a845710992a7e38a876a953b186c0364a9b83da20f254cc63f0db52a5e40b8814952b07441584a9394ba07b2414c8290ed52a46529828c8eff1c643bf4a8f8a72191c0444a8d8d0a200c545c8170eee0a42544c2cd05612a1e38b87ba950b11c4541c7e10ffa1ee2540c7bb14ff1f643be4a7d902e1ed253dc2db0d2d29e6510877a94bf297c1dc4a779046208253ac58b14e7292c4004a7180460084537c57114db28ac34248318f4a20a63fe88088ecb1bac37888750d3a21c20e3c8450d4221c2000c831000220a403a81c70e661ffc3b24a5d94ba1daa535c8010d0929a6010801f0521299e1c283da94cb16943484a638772298638b87a694bf1e9452ec71510121a1a52dc6050d7929661cd847f083e162a52bc3a70b391e7e3ff879e94ab18fc33c4a538d0a28a65148776949f008c00e8a4e94a30b441584a4f877210541de4a4d860a0a32525c8230fcd2926205806c948f0dd42b84a458dd612cc34a4a37880228da521c5810afe1034309806c948316042bf840d070d28e62188a38947f088c2f54a3d839a16cc2ce4a3b8c6e17aa51cc271011128c637486d8941f100c120806c9417282c4dc86a31382283c5188a1d867a1b82507c9a5099a282c4dc86a31382228447089a5143a0cfc42d8a0f146b087417b4a31941626e435189c11462269436b88a111c228741358a33899a0bda518ca31141626e435189c10d3e26fc4d288e1114228d43698a33085a134c17486be946f100c35d4a35941626e435189c10d3e26fc36e86e5137528ce1a0833f011128c650589b90d3e26fc4d284f711c2216c27c806d063228c426382f09463282c4dc86a3067a2702517c645145b1b9436c4a2b8fba28a640b8802944f1ff43f649f393e60012512c33d05e1288e057846e9417282c11188a110b6283c4d24a218e2a1f8250fc37508d9286650c87be943b14d42998088943711b450cc71b0f6528562c1857d0b7e06d2501c005033a280a507c46508c60062506c4f700d9282e45088e1141e270450a8a0b0bd628344d283e50112285e19f82f6942b283c4e08a0d06820bda509c31b13e9283e50688e110b61a744df8a1305ea1a744df831b141d284e2f489f506360bd2506c8e11142216c5068139134a047c5088a0b13821a7450789bf13ea17a2508c5e50bd60934201806c941b283442d88a111c20bbc0ae8a110bca17ac2018a130032269408d83e500da0224125826d0319284e1f389a49423057447088a110b609c4044864f085a27042f4869d137e269408d89f4941f238442d869d137e269418c83e300d9283609089a49417194432780888e631cc4383c0590e0e1c92504c7010009281e1f385e8940b0014501c0590e02203c3914a018dc61b624fcc9f90e5d27fe23f89fd8f7e1c6c4fdc8010cfd27e640787ac93ef0cf417749f58c1a182c03649f380ea1c14408873093e31cc403a49ef86c2178a4f6c0d10541) (ReplayFast.packedGroup 6 0x1c4e168829c8e07026404a8b2a8b1f1e940614527813202540e8820281c718ac2c640c391da163c46280e3018511de2c688e88187163c462819b1192063c15184770185125659d88ec81872d4447a80c30b1e23140cd88c90fba1ed40c788ed00b620dc46a85f1092a23842938b5905420a741ba80af05f2234423784b111820354165809d0d0a201440587130e2e1e343a987028a4f163c462819b1192063c02d8837059e1c8c29382a28e4723b42c788c501c7066c464869f01c623e2381c193033221e4419808b06e211ac00287010e061c8c02c817116a9125646a847b031e151425d849508de1cf6057870b859e0a8224ac4d911f20b3c14e80e3862e2cc2061c58f118a066c46488d9092a0b3c4768b3b031e163c462819b16a2236424a80c300b620dc0718527814e0352248c4d50d81038e3ee8b510b1e23140c7819b11b2125406188d511921ed424880e311c1124e22e88dc892315a404d8099012e01e403b849711a22c641ba85ed08da23c426a86f30ac60a8c58686770912149c18b85d1068e165415a40e391da1f745a888f50b1e23140c7819b0332236424a80c311aa17c446082b7119221e4419808b163e201440587130e2e1e343a982a305f22d6c18b80b3017223340ba805906a60d64391832f03ca1c0c07d874301c5030e46088d9118a23d42348493092223444708b1f100a202c38987170f1a1f543a98041056e232443c8833011605d407e80fb015e027c15182f906a60d640a7827701c61d0c3a387030e161cf439980c300ea04bc21c8552892b23b459d87b51622230424f849511a223541ba8b6116c702bc2384b61812e025407481089623163c4628b5111ea066c46487b5031e2c4424888e1053a2d5c5adc2f916b52c460cd88c9031e235414e82f916ae2c4447845f18be20ddc2b64b118136025c5ad88e10de6125c468837508e61354588856296b70b2c0ba8687100a202c38987170f1a1d4c5aac35903ca03f25a8c58f118a066c46487dd0f6a063c5a88b5516b52d7e26a846c96b72d645ad88d496bb16ac377869296b723b42b685ed0bde23e44788b2f169d2d662388b57815e0a825aac68d0d1e15b4586c09b013217b45864b518b1e23140cd88c9032606643da818f10f220cc045805b106e2d4446884a9095e12d446a88e111820ddc1b88b5308de136c02c87230e061c04002809d01aa0b441504b5390f220cc04580b3017228125a8c58f118a066c464818f06ea2354168847705412d3e37786ba969b01e403b8317068e2d2e37186ba96931a8c35388fd067a23325a2c6bb11f1163e2c788e9031e026404a8b450b5e23c25a3c32b05691c1640887048e631cc403a4b4583a2081a5a1c09b0132017c02e863f14aa189433a4b41846a08bc1ac458f8b1e23c259ec28f026211ba2c7c8ed0b1e2cf459fc6a311f92cf63728b3b8d3e23e259ccb19166f237459ac45711a92cb616d820c8b1f23b42c785ed0bde15ac47c8b2d0d752cce59788d4965b1ed45968b2f89e62372596c4d508da23524f6c0bb08e1163e3ee818f0ada0da42c788d106ea235459688f5165e0adc15e82c9119227b44604b2f91da063c1b4858f11a20dd446a8b2d11ea1a14400871b0fce2cbc31588fd0c521b6c19e8b318d4e2332597c58b072e115446c4b2d813202542e28b2b85aa08322c7c09b013202542e38679040e0f541068629037a0e3c15b858f0fce1c6c400868505aa23d2594c4ed11b92c9e15e82fb05192c9624088d894ab026c04c86e514a92c8e0e882b496431c8c02c4b1f856e1a1258ecb1911a12c6e05d846e96330dd42b64b1790b215b258ac2c30d052c4e47e852311b928263818a089623147c46e4b0f8cfe02ec585cb0b10152c3633d88f096172a1c2374b0981760a3a40ac7a510292c1e1ba856d160b2a0c2364b0394f215ba3d4c80f0f510c961b083ff07150c8e192806706452bfe35f86bd0a062b0257ec1d104152bee32181d50b352b76207806d09fe189256dc40b070d2b66205838a9557017402f809b0c4a19ea554c2bf008203f2506c4f914192a9e21684210cf12a861d28598953716b42cd4a4f857a1a0a42cca2b0cfd21460e582b0909311c4410c7b50f4b1c44401867e8ed720943b2cab90cfd1d463fe87a48e1f29f440144fb849201b2000c001107221b438782b7155221b438784fb10820ae441e8add01b221b438782b709f6210415c883d0eca2164000883915b2214434b84b50ed62a6c42488750f66144c38d87bf08fe2a9c15844fb90da1d9438782b7000220e406c88331056006c410868915b61d444288aa314a213ec555475190da1c3c15b88210046007c22a884d0ea211c2387c86d000220e43878a4f15422b9e16b8694954b0b7434a4a4f8046008400f87c310820a443be87170d221eec55247c385ba1a4a387c86d0042007c3e1870f1082293c148470f90da1f0c3a8868b0d12000441c80d9106620ac011801f00361c3c238884d01a2043c02781f714a11f0e43680011072008c010801f0f86208442082910efa1c5c3dd8697154b12b4552482190da000441c80d90046007c34b84ad096a12cc250884d1092216442884710f661c6c3df88210ed621d457d851308fe1b3c1c783970c521664430476b8ed621b23e1c7c310d92b8e38d87bf08fd2b762e2886895b3000441c84a10d2d)) (q (ReplayFast.packedGroup 6 0x84447e88f10dca2cbc4768b490db9084605788f511ca19fc40288070faa200c40b875f07320e6c0798587012e025428984810a92153406c809f02de05cc084821105a61732108c3b510f2022c41985c7087a23143d687af101e2044380872f0e4a1cfc002807500b202fc0df8195042206125b0c46d150615c224ac8e5092a235250dc0d9090512562c3847b0136025443e807b17420da41ba88d107a6118c1d94475867a0ad21a7c8f1092a2edc53f86ef11ca11d45978b11069d11d646e849509e6235453f88e50dde2edc27688e108ea23a426a88fd16da144c2e18a1911a10d3e46e849509e6235453f88e5176e11d447484d5069e170c468837514362d825cac6e90d212dae2e18baa892b237422b84948fcf026c04a838f072e2e5a24ac8f9176e11d4260809b012e016c02f84d511aa143424a8565096612bc46088d111e223a41cb87e711ca026c04c85b70cf617f434f88ec8fcf026c04c837508da1ecc3da8823102e1f9c3d1858b077218a402088f1118a171433c44958dea23c223ac47509822e545dc847511ba2e542638bb511c22edc24a88fd0a262dac4784b95976a237402d805f17292e9e2548ba6976b11d446e84c109da23e45da869d11f91ede40387b6976b1bac5da4bb98dc62ed223ac475092b16ac478447588ea237402d805f069e1a4447886f517290d3e1a7869088eb11d424a47df900e1f7a23acbb708ea23c453f8b4316b111d62d2847511c92ede46e845d11b11d3e403874e8a171a842854bb58c921b625d9c37508e5142e28588cc97631b9431f86d8975f11fc2c58bad944e1f125d5c09b012a21f403d83d907b60df41d94b7f81360264314862b0cee17fc4764b6d8136026403c807b16fe2db433d4ba9821623025d3c5bd14cd2e96599868694cf026c04a8a669747044c4604ba18cfe2e7e387846c94ff183c04d80990dde16dc33d47bb8f7629fc1474b9d8026005c23347338e6601d253aca750cfd2e6e2d1857c973303640844b3185962cc446247d78fb21f5a285c33d0a152e5e1e988d0972b115c286450b8a160bc426380ac8a17142c5c9c6ed11e1142e02d805f0d6e143422b850a9713025c04a82dd095a2e225c8c45711b92e3e06c8480971b0cf436d4b8b91da18e433b4b8981a2044a5c3c097012a03a416b8110970b0be42f686bc97070cac36d4b81833615ba5b5c5ff013602645bf86290cf61adc37788f50ed61b3c352832b16d52dfe04d80990cf21acc33a4b7d813602643778b7b8b5619e25bcc5ed0ad92b36566867e96ef026c04a83a70b6212741ec4b758d0223d25b9c0bb05212dc641287eb900e1faa5b7c19b051a29e45234b6d8bfe19825b5c2f111991e9605d87a494330e5c1ba847f143211b25b4c09b012a01ec43e805f106e0ecc1c583d496172c2c3414b6785922d6e0ba86830a9a2b365668804969b066c2b84711817611bc3da87110fa62cee0ba854c96671db440044c189822372056c07700b602b4092471b8e361efc2404b2f8136026431c85ff0ced2c4647680c308ea2c442b787db0e361f9c5ac85690136026404a805f106e1ba45a1867911d218a42c5838f072e234425483d506c60e2a588cb5b11e111d606188ed08ea23f447885c3169a23442b7876716211f8626a86ba88eb23b423a8b3a8e2b148c2b144758d12030c38a856f0bda1aec47885c311a2291c23a88d48e2b1f6c38d87150b8616ac4688b6111d11c563f087150f721a242b4805f00ba188435d84d5165e238425784a511a2287c46a4b2f8d1201742b4805f0c421aec2a28b3309aa1f8438a87b90d1201ec03c805f00b611a4236850706ea23442d8865b09821b62586cb2f161a170c4784b0d96b22c343718494961b2d6459784a911aa12bc47080c30ad2026c04c809500be0174586856f0fb61f8438d87150fce1ee4237847109aa13641b488f907aa0e3c35d8621168619e447486290b152d9604c809505aa2bf25acc8fd167f1a8c4764b2f91a2030c5ac88d511e223b45978b3e969b23b404d809900f601e42f68b5b0d1216ac3308676965f2d3406188ed0dd21a4c2d588e916c21c6c3ed856f0bda17bc47c8b2f0ea52d861cb86e90f7e1f9c23f858b0a1e18a436c4b4d8ad2030c476809b01321a343478b0d0cf215bc31487db0e361f9c35188fd16862d325adc5ef161a1bbc47c4b5986ea2bb242cc859148d2d5617c86c096a30b6c349416d82da15425a6c73911d12cc604c8095056e2bf2595c8590add2c7e3438a2b0add2c462d5858f11d12ac60eb85a0950b075c2ce47dd89da1afa3c8c6e50d791d4e37286ba8e8f0b24342472396320dd454247198e321e422c7c3970c56162a1a7c6ef11e1030e476818f01861c443a6878b0fd2163c47a87470e4623140cd88c9069e0a7418b8b3a869f063c39188c50336232404d809900ba016c3ee80af069e230425684b502022354468837508e21ee438a87e10ada0a742f68a51055e0c9c5a688f1037a1adc33b86930c52165423b434f918a1f74057818f00f201dc43e805d00b620dc07982c50ea6036414e82f9064e2944157832b068e1b8c349834f02ea238425280d511e2004c558434f858a03f40f2834e8fbb063c15047478b1e23d43a387a585a223223a9c0f901ee01040ba88d1095e23823a3c19b05aa2312391c099012a083438bc5c511e1) (ReplayFast.packedGroup 6 0x1a7c4d54be397c630264ef85ef13992f8e2b689cc979717bc2b64b4f93b217bc4e348bd8866197c04185408a7f00a401382a08a7714fc042853a9173020403e8540916b199433485e291631a8434e8966915b058c078404f812a013a454c6a112ad22660098898914b01a409148a1807a00ec2d0489d8bc62204313487b831221ea44cc0cb112b0a8414f8249036d22462d88696911b0ae4444c19b051922162de86969103178c12085ea90fb05d4162835890f708f40da4873833215ba41bc34f169d006643580189047214c4114817909e205a409c8731025204642d8810901f21bc40747ff90ee1ffa3fcc8670ff11fce42587f28fb3210c3ec47d190761f423e5c8630f951f1e42f87c68f5720fc3d54795908e1e523c9c8570f25022641b80888f0f20dc3c34781906a1e0201bc025006d00b6416802c8ee3006c3b8482f80522f8a415c25f1811013e012804e80970094025404d804a0132022c08d0089010e0468042808f02340234045805e0112021c02f0085011e0178046811320bc044401180220222007c00f011100360068088803322c400c48239132006240bc8950031204e45c80189023228400c480f916a00623ffc8bd00311fe645680188fe7224400c47d9911200623e8c88100311f2e45480188f8f229400c47ab910a00623cac88d00311e4e44e80188f0f21f400c478190f6006203fc07f003101f603e8018807b00f400c403b8076006201bc037003100b601680188ee320ac00c40818102006201cc039003101663c38058800b1e1c00240758fa201d2394c7f90e511c363fc870c8e131ffc38447618ffe1d82390c7ff0e411d7e40887f28ebb20443e5475b90221eaa3aac8110ee11cfe408873e8e87203c3a14185902e061239dc8170f011cb6411872c81431e4c05047378f261d521aec7d906b904ce3ec81328e6b1f643e346a990261aa21aec79506b906163af81848e5b1d740c241338eb604ca050c73b014101d639b80748e531cd403a40598e5a0162393c72700b11c363948058800b1c3400247098e1200125e4c03d17952dae2548b6a95570264555469985be1a621cec03d179109ee048827a8183007c060419f8042067a070c03101c1071601981c486f300d41ce402380460de2022c01d0089010e00e8042887b024c21e4047803a011a05fc01f017d2f8e11e8be2981302646044b8789422e1a597c6e5165d2b6e0158ada96cb16cc5b24ad980562b62229c09b08a50ece01e83b2875f00f41d743b1807a0ec21c4c02b0711013e01b804e889b026c226445181361142227c09b089d035601380d481af009c06b428181320a02142c099050905f604b817c809700dc025404d806e013251cc03d147103c601c80f0870f00ac1c3428381320a0a0ddc029037505fe04b817e83b700ec0ed438b80560e2a1c6c02b071906e601481b8836f00a40db41b5805206d23bbc3ff0eed0c960158324981716fc34b4c0984760a0a603c17505760d4a602c1470a1a300e035832898030f942f443ad875a16825ffc3e50bc52ff633984270cf52fee1f2864b0bc52fe602483d897ef0f9421a48078092044a3bcc8070ef12fd60d7857e97e7057c1784bf18c02180c0364bef93ea1af25f6c21b05dd1cbe397807497d709041134be98816160a5f3c4370aa11cae02c87d10e551c1638280048f2f1ebc408879697cb172434946998b9212d434c4be3831206e25f0c18b05dd2f7e26a854c97bb08f41774bdb8c921b825ecc71b0cfd27e621e89f900e92f5e11182ee97ab0be40c7828c97a714bc3704aef8b7e1a4a38dc71b100128461c1857c8c3f0bdc17781391421184e3098aee8c3b1874035861e8f37203c3cd4bd183a20ab25e7c1d705692f3603480670c412f2e1d78423086219d25e4c33b14712f1e1358226978b140c280806c978713f427f806c978314442a8841508fd2efe034806b06412ef63408a730b212ee6150829d02860352520ca4100561602547c45d113a2a3a5d5c5c516a12a3e5d584930dd22a3c1a1849317562ee25ddc1a50afd2ee61a28088959f00ec5674bb58c8e0cfc36d4bab8a6e28ba5cbc37512d92db624e8aba9693227404445858b6e16123dac19b0f6a2e0253cc8b5011120161a286dc8f7f134c1b383ea8e5f203c39747b594f20a323bbc36107d51d9e2c587670ad9142e28588f08e4b1bfc36c450b91d21c9447e821111f2130431f850b0db11c96108839f8d3a23e2108c8e504220d3c47a88dd09da23a45db84f311aa11ec04d809509aa2e841cf836906ea12ec46883db092b16b4478439f91d22edc46e84f311aa0d3c27688e111ea135433f8ba110062014400836906ee0dd41b88817100e208c3da87770faa1efc237839f0a26125447e439f815e234407988e910f2026c04b8095011620cc23f84810a9215341c780d9013e105409483d502120e7c2da82b70f3a231440887250e7e016405f87fd832e1fb6183828c892b13045d888f084232edc46e84f311aa11ec1a784ed11c223d443c808b09aa125425d80f3042219fc40188091002205c3fe88230f6a1fb43df846f0b1629642c8848308fe096c04f85150e0301d407087350ff21d22108c34f11ea27f45db838f11ba13cc1a7847b09da135426088f511c2125425b84bb11ca235404d80950cfe2e84401836906ee205c1ea87b508de))) (q (q (ReplayFast.packedGroup 6 0x35b631486ce9ad7042441d4d698a461b726b3c655011135960ce87ec9ac708842f24d61800e002400587929abf002c00480070a461e4a6aec46b0521356e1608d5983362c7a6abc529145d35560b481089aa712044294d5182ea0d4c3c68ab90e8d353e32386450111353603180250052352e104820d04c20a0a67ec19b06ea33f41484b4d8016002400385c5169a1eaa6a4ca971a8f0c2c3584ca9804e00946544d4585761f426a1c5630d12157a69ac5b71a6a217a6a0c113021e05540bf4d3f86ea34f60cd8b609a77166c2d085b1075d34e63238d3786861b6a69ac00b0012001c2e285c30f562dbc4254d33994206740ca80bd1a630ddc1b88a049a5f05640bf430d8bee0c343584d2d833a15ba304c6090c0e01b2695c0d1053d189603480670c4934a617c82a2975b120c5d685909a4f170c1ed49f387320e6c4f94d25863a0c7c0364a498d7a1aec18e831f149113ee35e86bb0afe051c27d4d1d84923472691c0bb0f7611c2690c35f0765347e22585669a3b04e41944d1b82760bd268cc2f1047e0bda68bc2f105ea09a45f54d15836215fa689c55d0ace05640be4d1194162562687c8e1001e00344084a03832a280a686c2d10559342e32986e09a13106c683c15113e134160e882d5041102c6058828e9a07003c008803898c70b046314d018c6e166a46ec027005611e242bc4ed11ba215a653c093011a329a42bc8571785329637986be974b02ec58a8a29051d20e65d28480803b02dc3844001803e00740008a69194a20e239bc7370f913136626868096130aec5844cff89da215a67eca8108e12d8e1b48b62953b186454e4cfb990e066c4714cf986e60eda2b2c565012e026c26085668acb025c04d856499ef00d4018848299eb01643d84cf3911a269a678c4d516a933be162817506ad310e6218c9c98c306fc2c64c438d421a9463089eb18861bbc4f24ced872e0eda63fc7210e4d310e352893513d2310c4018ac518fe22344e64c7f8d4a27ac6768c7e97d32fa46774c7f8d4a24d44f48c4310062b1453e899118c21bf43078cf109aa2c9c0c78c7e99e32c9c0c7860f05c61a9c36089df177e33be2c1857f0cca16e44f7838699db1a946744ceb82e604bc2a64ce988ae26ca442c4b51109339e2bf85830b7a0e1a672c5c30d2d32fe65f889a99c7169434b4ce18bee1c1a646c2bb1919337e0878111027a05fa448c4b51121337625a85b119b70b5c34b4cd98dde26b266bc5fd0af9335643d85e89947136c6514cd38b46183c2bf4cd185f6301a663c457198d333e02083b8999b15441f9854c999707642d04cc983a60ab2663c4551851331630286c0998730b43414cc18c0a160a65fc45d112d32f62fb887299730cc465c4cbb87fa113265cc2ff02ea0d4a65bc8c9001a004400787d8996b13644c04cb382a214444f84a5394a60a3a658c00f0f5532be007880e995b027c2404cab8d0223ca654c0e9021d329e1de88ce994b1df455e80f8832f0a340cb81911409318663082e31161328e05e846e994302dc2374c9f883a11fa630cc61193b1a944a74c9b86ee1cc264cc6bf0d7a186c50640b58e5e27c462d8b0b08da0ddc1b88b21016a1c1264bc513090131866308c938d4a27aa648cc5b1635323e0c5822498c3318461986a50d4e24d44ef8c8f12320afc05d8c910efa2a1c58d84d50d7617fc4f24c91851e0a4417c819b14b62732647c6a50d4e277c49a8c8f13d20ae443b88fd05f603cc47d88bb10ea0b8c64883b5096a30ec4eb8c93139a066c44687b50ef61df42f68a21153e2a1c35d857109aa28341bb8371045611bc64ac0bd016e2c843938a090e4206fc02281ec9927296c30285bd0d7615fc1248a0c992321dc47e846912fa2dbc4e68a5b0c0a2efc35d8a0d047e092450383870b05323e35286a713be24d4160868310062b144468b27139a063c30286bb0b0613541b48ba0991b0bec5634c7b896a31ea645c7bb08dd32261ba8470990f023404881f0990b095c12d81e899071a0c4018a7d0e5e1ccc4f88b2118b60db43848c81816e2c2a1b6c36d08d931fe23683690b052e1e4608b8711b131f622e899698f716f43484c798a2611744914ac78176301c563828e98ef08642f24c7585f631ce0b7835298e3136c0b9854c86070c0c637c0bd051d318661986a518c131b6008800d007531ae2fe8c6698d318242c14c678b4615fa632c60f11e1318e0cd8a9098c3115c4c84c5f8a2611744bf4c5d8c6e166262dc4db09ae1c1a62cc4a115cd10ee26b843a98af17ec02c87f698ab07040df89f298a719fc4d7443b88761522628c5810afa092c0da4c4f8c1e19c2180c0e9055d065e180819705193136571880098970da40c785809893051c2834c47872e2eba622c5a50b31310e1608680988322345148a4e987f16ac3494c3d895a2b9a61dc5b10d2130e6049808f0aa12d26138864f068a1e6646e8b48800b008c0028798986f12d45734c3585ae1a4a619c6a5136530c62f686ba8fc317b43f04c2f89ae0ddc2364c2d858e0af448d488d85f62232615c6a512ad30a64d989a50a26264a613c2150bcd309629b85390021308e212842f07b13086111861e983f057c0924c1d859601040f84c1b84d609bc0c64c1983aa168260bc22317e2179260acbf10bc5304e350869f12bd304603e80810a79303e21783b2981b) (ReplayFast.packedGroup 6 0xce43704a6382aa120c5de80d914c533b60de8208992b369442f84370896212c1ba8cec8d370be434d8c9510ee0cf437282af0db61b740b18d4e992b0024003800b1b3a1f6464a8da510be35ec427815500ca203c341880315860db40158025005233fc2f68b191ab21fcc41f844b041207441ea81bd0f960e3c5de4cff8012001c0058d9d0fb232543798cfe992b35ec4278155001600240038065101e1a0c406871910162af4400876d10b6325406c8bb3192e214a64ac85b00c2009c01282af06560cec603817f1ad52ece0058009000e03640748daf0fa12d360ba80f68d5b17bc433469b804e00a4031806105420ca21b6c02700520db46dd44a181ce022224ec6ad17410db60aa800b0012001c032880f0d0e20243a88a9f10062b1453e8ac31b4a217c6bd884f105a006c435849d107e171c2d7884b0f960dd42b68a47046e065457b80b7017602f425083f507f60db41de8a090e3a010a250c835105a006c3838b210e3e0e4e504804307260ee224ecda510be002c00480070336121c3f985ad0f9615c41bb848986e2369442f819b106a20b400d82910ffa02ec64a44879b4a217c0cd8a4680cb369442f8d7b109e002c00480070a7e1f64032885b090e204c37886950d2612cc25787d1109602ec1ba84710f7228845a6448782aa35ec427806510b6121c34e8876890f0024003800b0a7e1f641858da510be1bac6c0869b1a6a0062032c009000e002c6bd8027004a15142438877091220ec2508d41096a0a24429884b0212039c03288130d4221ac3ca86e91a9e2e32032c84f0a7e369442f806300c21b8c03283210d7a1afc2f684d5160d0196371833d00c9122624388770a8a0024003800b0a7e1f646bd884f02aa03cc05d817515520abc06c80f70e9a29f455988130dc6127434a86dd091212e2559c4d91635127634a849d115a1b72554c32b067a323442344878012001c005853f0fb235ec427869d1026351434a86931afa1f4424382af05620cac55487f30b9216c46d84aa9800e002c0048da510be05d405d8ab3155220fc2e28018956702ec3a6874f14fa1e345d98ab3180d121e0ba80bb02aa002c004800701b203dc3a5876d192e121c4114c3189aa30c26bec0070012002c6a286930d2a151429f87d91b4a217c6bd884f004e009425084b50512214c425810906ea036464b87c115862d365a680189a8b001c004800b0d3a204c37780189a83018401380251a8134160058009000e32a622e879291bb0cf43ca486f8dca1b722acc1550d0d0a26030810302fe055c15741558016002400382b70512205c0aa880f0a7e0af43ec4155856e002c00480070a7e1f646a28061004e009461e84ad0226043c46e81550ab205fa144c2b700160024003853f0fb235146df887705121f046be886f1b5a3412250c4a1195136b6004800700160adc29f87d900c2009c01282b9107e371c6d64d058012001c00582b70a7e1f6415780d901d2214c15c883f1a0a1f2c6e285c510d536fe004800700160adc6be886f0a7e1f6415c82bb107e20ec68287cb1b7e370c6a685c90fe536fe0308027004a0d146d682ab021236fc0874dad80c600940148203041217146db4d4d855e0ab406c80e9037a36b2144cd7d10de353443b8009000e002c15b853f0fb20ae441f82891b81372626c846c9b8f0aac084810f02ae36fe259817e9a9b0024003800b056e14fc3ec8d4d05721eaa6a6cd7d10de0adc1448d4d056e36fa6e2c02b004a002c0048007192e120c42d838f072e1fcc25783d69b870adc6e0c6930dd235326dfc00b0012001c34986ef1b7b1a7440942899b4a217c0058007001229f456182b70b92212c1ba8a470a7e1f6414484709a0b009401485b31a0935f615b8027005236f26aacdb91af90d56013802506560aac6aa83549b7b0af46ddc2a1108536e632785330dc136de13182829b6b1b8433286dc9b67020c0784db184da076a6d7c175017603da6d6c853072e2eb2246c5a1056a0e3c24680d90906214a6d5c1bd056936960058009000e00640058009000e00ac0148da50b0536a617c806300c20cac19e8343068a0d4c193808902ea355c42d4b999732120a67fccff0d75369e16682a084a7096412983509b4b17f430788130d3e219a6d1c843004e00a46944da182ea2d9c6cfc553082e10f26cec0270052359e18b82a2883b20d4416801b0b22163420e89f10e0e0ddc2b683fb08d92b2e3778aca80cb002c00480070db61b74314850f00ca359c62387ca80cb018c030800900ca020c29a815f0a0e0bdc35d85dd044d366e183828d045f08bc1a840a1816e02826ccc6390dfd31fe63f80429acf194c6b34d9784ce179250bc221142d365611382f498df0c246374d938dda1b626c8c683156e0d4a6c7c70d0f9a13925d2c30b1749322e18580bb09b2322a6bfc00b0012001c6bf4d8d84d60bda3ddc0bb0f762c6a618cc310ad9362e3418d899666120a6c3c00b0012001c42d8d7f9afe1e4a6c2c02b004a112c24b83da9af7002c00480071af5360e6bd88168f071c343c14d818016002400384b3095e1f4442583751a4535fe0058009000e136422b88169afb08840444d7b88ae1e4a6bcc04701f131d61978c749aa703640748d529aef0b0c5d24d758dce1b626b9c3f107e611b26b8c13106a604ac094846e826304c46b7c12d08dd)) (q (ReplayFast.packedGroup 6 0x204a0efc4af0d21006e059886302aa20fc0b8880310162af400d417180160024003806505aa1564407401b907e02ec6d2885f106a00ac012800b0012006c0038ac5052231bc0ca8af706ee0dd41b887070fe605c438f85b51046011c1d380fd07ae05d424b885a8167001c005800900ca02cc16687d905aa203c16987d11af6213c6d2885f02aa077433f880310162af456280bb02d631bc5d28b0b15ee369442f883500360ddc1ba87070e1a1c7c3e6804701fa05d42724171906a20b400d8b210e0e282438f80db1af105ae183819d052502ce0058009000e360c00580070012019405982d70fa20b443ec8d0510a6369442f87ab02aa11a405d846709420d543a687a30f821f4c3f4885b0d3605d43f980f7088211f428785130b1621dc3148aa90dc102ce68288530b0e002c0048007101e19fc400876d03ca216c0b587d1016611fc570838f06dd05ae0058009000e203c33f8809153e200c561841d1b0502ce0f2885b00160024003880f1a0a214c2c38065004e00a407982e105460be4059816b02e2077c1c7839706df1fcc1d184a3109e0d5423341df9b4a217c0058009000e1eac68288530cfe202451388010eda2964406871910062b0c0aa8835105a006c5de8483037a070406c80db13e20ad462a832b06a209e40ef870706de15c2059c0270052019407982e105460be40058009000e203c33f880d0e3220043b68d0510a605541a9832b01662ef424181bd03c7036415a40b380160024003880f0cfe203438c8155004e00a403280f305c20a8c17c835302a20d640f2885b0f5634144298809144e20043b68a5910162af454f88031586161c1c7839708fa1fcc07d83a303c6128c2c680b3109d07960058009000e1eac6828853101e19fc4048a2710021db452c880d0e32202c55e8a9f10062b0c0328155004e00a424485150f26115c427841d0fa20b840ba83ef054611f417c80f701f621f405c81e48913002c00480071b06002c0038009101e19fc400876d1a0a214c57087f308fe0e3c2a2880b0fae202454f8803158600ac0128469083a1f4425d817517ce0f4a220c0650056009423f8551071e10dc1e9868f07a910766d2885f0016002400387ab00ca055416b82cf101e1f6433f8d590336200c2b88a47158a12221aacd0510a6369442f85450016002400387ab00ca05543e8853f05a2203c33f8803101220045618a7d153e1d44513876d14b20fbc2ec858d0c52107406e844106aa064c2b781ed03d217b407a827503ca11bc43584e3192a19dc3798812888318a4319887710d6148c6c9441d9b4a217c0aa800b0012001c3d580650a7e0b44407867f10122a7c2a287d10bb21d6c6828853144e163431483ef10021db452c880d0e32202c55e880314fa2b0c240850f088202cc0b8841d0c6621dc6c9886a8eb709e40cc81e8816734144298da510be002c00480070f56055441a882d003603dc07d80b9016607941ab81e904ba064c4f941e59b4a217c41a882d003609e413b81e5193615c2220c50f00160024003816b0a3a054443b83530dc2110446e45d987de3414429800b0012001c3d5867f1012289c400876d14b2203438c880b157a2a7c4018a7d158605540e081bf06aa12042ec816b02a203ec0f183568bb307040df83551b4a217c41a882d003627c44f9875d016611bc2388a6301ee0ddc0f0817109ca33842b74355906a20b400d835487df34144298da510be002c00480070f5619fc4048a2710021db452c88031586202c0aa8835105a006c2418bbd0b16037406d81c118aa27c41b8835d0eb615b41f785d907b90e8e6d2802b004a0e8a531cda510be11c41b88835105a006c07c80fd01ba036c0b88c5503da07bc0cc8277083914fe005800700121f4468288530f5601940aa8da510be1f6417080bb09421e8c34d87f3095e14fa34dc39706ea333a29fc1550016002400387ab0fb21f4405d84a10f4601941708d0510a600640158025192a349a244c3f9091112866d2885f03362a2a220c2fb1b450e8e1e983d7089617321b6c0ef05690d5606e80db13e50a6e0ed826f1b2d0a2621b82750ce901960058009000e006414488470012001c005853f0fb20bec032880f1b4a217c6bd884f02aa0d543f9829b06da156415782ad10062b14446828f107e02ec0e784a110750db64238009000e002c29f87d905f60db4032880f1b4a217c0aa802500520cac3418c63101a20fc38c820d04ea0d4214dc36d001600240038065101e0554015802508820f541c783a3074a214c3e586831666298a144c36d0056009c012800b0012001c014869b05361f64144882306aa1fcc6c2885b1766121c22083a307a92ece0058009000e01944078d7b109e05542ac82af10162af45d9448786760ce4044435586da002c004800700ca203c6bd884f02aa369442f802500520dd43438803101a2b0c38c8487107e08240e8820d0f9609d45238af701760a2c41d83551a990a2634d8009000e002c014802705361f641b68065101e35ec4278155004a1a0c401880115861db4144884b090e20fc10481d10f960e5c53142899af6002c004800700ca203c0aa868310021db41b68289071e120c53180d910c60abc15881d9074a0cec044428988f600ac013802507aa0f5c225844109760a2442d810901b2039c6a98c970112143c43b864719ff) (ReplayFast.packedGroup 6 0xda406c8b3311a2025c04a805f1a2a23145c888d5070e11c41af80af0216230402081ed037a1672599c097012a2e9238dc67f00f201dc03d871b0a262e8c3cc8b3311c12ef62d188f094cf2bfc533849511d12cc622d878694cf2bfc533850b174623a404d809500be0f641ed838f06be0e2c5988c4c9747026c04b850f0a26157c4704b318132025c04a807900ee01ec15b8b311182044408980a301a21e1c0eb8cb704160b044624a6795fe23a404d8097012a169c53383d907b623541c78369177a1f0439a8a7d101611c434180af056e2cc45d14bbd95fe23a404d8097012a11fc241850f0a260364470855f09aa11b453e88030d062e9615b81111662230257fc09b012a2e9433f88010eda2bfc5d988d108fe0e3c1ec8bb98b7223c25d9c76d15c12e9628988e100ee01e403d8799012e143c04d855f166713b41cf4aff95fe23842898b3295ff2bfc2b24b338cfe20043b68b910fcf017c23f87e716070d8c1c54aff95be0e7a57cc3d91a420f6a57bc45707152b7e37988f095bb066c581888c95971714560c2d50d252aa618b82ee8bf31a7c54b8a7d09b211b465080bd0bf21ac254ec2b11b620aba521c2230bd1050e150829d0286290a545c29d14c70c4c18a806c94930a8414e857f0b02050c2068a43849a01b250ac2db05ba012a509c40f028e01b2507ca0509fe1e8c3568a0d86321af2502c6bf0d760c6c3564a038a7e0c7c35f47f78b3616641d081d7007912765628a9714fa0af41858d4719421a7c548849d18de17e611b81df07f201643fb85f893eb032c0698124915b02f46388af908dd02ae05588ac91bb23040078011001a1f4245cc2ad0562058407848a187962b6a43bc05d00b60cf419044978dce125a0b8c19d02e121ae22c878690cf0d6c23f486388ae1e6242fc6c105f20d62003c0071491216e0038d2490a7001c681484f800e2a72304c0070c11212e0038bee89f7001c27d4847800e3262421c00718d920fe0038c169077001c610407f800e01fa41ac007182120b600388b88fa7001c60a407d800e01f201cc0070071020600380808077001c01d403d800e00f23e6c00711411ef60038bc48c27001c30947a3800e2f0a30fc0070c3d1e2e0038bf08ebb001c5dc474d800e2bfa38ac00715b91ab60038ac08bb3001c50645d5800e283a2b5c007148515660038a1480db001c036453f800e27d2271c0071425128e0458833094302ec0ba816b01fa324438f8046892f026c04b8714891b34cc237448987fe0fa2243c2450505119e1648d50888304e4091441d847a08921f7c13b02490f7620b8d06874f17fc00c43a3853e0a8c16d81b686bb001c01c803b14a10d56289854883d31b9c35d41df86ee0dc450140b394b20e641ee835c80c70194031808901650556241841b0901018e2b7887300c502ce62a89f103d208cc3834089838232142c640658332018e0c98a0480c3066c1484029832a0a4200dc5c303bd002e2578c3a801302ec67e4007805221dc00386a310cd001e0148877000e002c0048da510be019400d883b059e1f6416987ab03360b5c40781550d0e200c5628b270f2a02cc4318063054e121c32585a10b360e9421480610ba9018e003800b0012369442f8065003620ec16787d905a61eac0cd82d7101e05543438803158a2c9c3ca8ac30166218c6b080630bda2fec1b7835501110dbe3268d6286ab006c41d800b000e00240aa806505ae203c6d2885f05a61eac3438803158a0b3c3ec819b164e1e5408f82f103cb0be454840639b4a2e0442f40618bc617fc6de4029800e002c0048da510be019400d883b059e1f6416987ab03360b5c40781550d0e200c5628b270f2a2b0c059886300c6018419e886b0c7e2a6437086e510260ca44fb8a25183e057c01486ad0add00a619e8d54804f192436d401b8036210c0f28d9d108e009c3528876804f21ac0f2801b1086009c01482a302aa002c004800700ca0b444078687101a1c6405988630c7e36a4187c6e50db5079600d8843004e00a4694800b0012001c40980650036210c0aa82d1101e1a1c4018a970d3e1fe4059886310d618dc0f2800b0012001c358869d0d4235fc43b879510b60cf46af86e083cb002c00480071026369442f81e50ad60c3c6bd8816861f002c004800700ca006c42182d1093a203a0f2c0b310c6002c00480071026019400d884302aa0b444078da510be0b343d5868710061a7c3fc88010eda202454f8ac300c6018401380290ade17b4435863703ca09d4187884b008207b40de82a3064e1794173848c861f05540058009000e019400d884305a2203c343880b0fae02cc43185ad0cea10dc225885b02ea35fc2a941e5801600240038c1d03d21fcc0de8a9a82e30c3c548401b800e002c004801b1b0500ae0ad80f0804b16bc56f401b8176369442f828701e602cc431806502aa00ac012800b0012001c00d830702d62b143c5880302e21eac170827910fa33f442d87f3095e16c41ed844b0031006e05d8da510be055400d819b03ca1ef43bf829083cb02ec23881550176369442f801b0336019414380f303ba0b840058009000e0dd43f982910ef6288458d84d503ca12bc3468d8710261aec2f6856e83cb369442f801b0166218c032828701e60774170800b000e00241ba87f30b6200ac01283db10d6112c42d8ab31596)))) (q (q (q (ReplayFast.packedGroup 6 0x1dc03d88d5073e1d6c1688cb70e22136447c879916f623a42d8849a873f2d944748b7b073d1d6e1f9847b0946037431485690eb601dc47885c316d2005400b80f115391d6e03c807700f616c42cd81d7097f2cc43cc43f38946037431483f311d2121447844ab94d62332242cb7d073d0fce06e82d7008e2384289847b0946026c04a807b0b0e2dec47888f907e6235426c8a1911a212d42e18d271a420f621f9c58708f6025c04a807900ee01ec2568b8916d61a5c0898111196e23442e280af01b20c2c1cb88c5090a0ae40cd87c1158a0a4a06ec04711c223d459488e90cfe202c3eb88010eda202454f86c5094618a431588ed11e22c4c319863110f2022c24988d90a260fcc5f88c110aa212ac07984bf076a10f43d680dd0e5d12ae02388e10926236428988f5165223a433f880b0fae128c318863311e21b14314862b11da2c4c4048a9f10021db41f98bf1182215442a6808b1066230423f8ae10b12234421e84ab0b8e1ebc46a88c50eb6316a608c04711c221e4045883302e605bc3978b2108fe16241cb88d10b8e23143adc2c70eb52fc633f880b0fae20043b6804711c233340ba88c108fe0e5c46884ab11aa135c1bb8ba097470fec1fa855296ff0b3c14e4b29976e2ca44784b3f8e3e0112594c8f507e6011c23d84a30c521b1459485ad172212da594c8f50136026433a8b130bda030c59541b9965206e2251c4a306562cfc47a867f1012289c03c807700f604ac02388e100f201dc03d851317b203643cc82b5166206f45e78476967f128c19888cd065615a4362807900ee017403d869d11f21a8c3cc88ed1662088c17b8aa909a217a451f85ff0cbe2d940eb882783760632056c45500ee115c22d8459015a1e1c17b818b055a0ad416b80f08947011c4708b3f11d22dfc47a849311b2144c3678825104e1f7c3db874f0ed21de43d387eb0fae2b842c5858d07360e640de88d111b223a425188d50fcf2dac47844a391a2011c47085130ad221e4045807900ee20cc03d8469192e036463887e714a212d465b88c10e220aec06e80db09ae018c2514b7f808e238403c807700f62dfa59fc04711c201e403b807b167e23145b288f516ff19fc4008a7716fd2cfe59f839e9727061c0db4b3f9726209455c869b11ea2cfc4784b93808e238403c807700f62dfe367851302552cfe5be8637167d2dee47886ef16fd2d662ff86c0966b0be417f8bd711992cc623284630f0d2ca604c8095041a061c1054b13808e026c04c86790cea17fc37c4adf8bfe1aea435c45b035621aa535c07b00be115c22d845907d228fc3c347a589c20dcc2364723812e025402d81130222028c06b469b858e1a122b9c09b013218fc5bd44978b4a1a4a023c57311fa125c02388f90d361b7419e8bf08d372c4c2b9c047073d159634d839715c61e822a1c18b05ed129e23284631875037606e851d0901129620f8c9e893711943fb449988ca118c06a878703560a8a24bc04711f21a745c988fc8257317446c404795be2ca404d80970aca158c2878c85092e23d402382b70592230424d84b1094e236446888d50cfe025c04a8803100229f43b6848101b204240578c8918ca2392023c09b012e2ca42b1807900ee01ec0958047182104ae6328c84808f2ca459886bf11fa011c46483170d4a2332023c49711ea239404d80971652158c598807b00ee11ec2a18a6b166a125c47a86830136025c59485630a1e15943b684810d7e0be464285ed10062b0c02383750ae63254061404790162af44018ac514fa21e4045883311a212c446080db01762c6c238829300520dc40ef819b0e0a04ac38f804701f9125e64285ed0136025c59485630a1e159424c84a5095e12cc4608b59092e1afc39188e914fe2e8c472472391a21c8c3d288e50b4a326c34947a591aa17b42b483750ada1f8c3d28a8716ca11c40578b9d11291c8e46a88d10bda01e403b807b196e02ec64c872311c932662d28c990b4a15ec5b28b9d18a1326e14a8c998b020d8c5204b59990a2d6464ac5ff11e11e963f18a870f4a11c253fca7f11e1324623183ae96632ca403c807700f62cc2642cb290d7531b603c807700f61e6262ec45d0f3130ee11187869823304446c4c218542028c3ae4c1f813a1e1a3d4c23306a102ce3938b210e121ea40594c1d856a07d41574c178cfe28ac2b84c1582420bd2410c82108dd304628f879897e31a84466412982522fbe67a843c97cf1ebc21e4bc589b22c1a5c5c09b013217b42f78b8a975318e44764ba3894a12bc5db88d511a20e5c5d14ba5951e236453f8b1111c92e8e1ba847f0ada2cce56187c09663125c3cc4aff89b22cda533c38f18b90fce07a8aff11d22ef41f9471b88b22cc2285c097012a0b3c08843f391ca19fc53388031586234438d8a7d166e03641ba8471175202bc464869d0d4a291c47c88cd031e359a07aca6711a22bfc474871b01b22ccc34188010eda20243a88a9f100629f45d288e50a162e8c07a8b368723166422c83ae81eb036443c8097012a022c419837508fe11b4238838f072202bc0978cad0216230407a83bd07e616740de81d1118a01940f64ba5974a0e7a5e1c3690af92e966328a6715fe23a438d80d916661a0c4048a9f100629f403c807700f615f41b48ba5196e2cdc5d4c097012a11c405780bb17512e962bf818f0afa) (ReplayFast.packedGroup 6 0xedc2a38ae08623034413dc2d9054106e6166829c81bb06c459640ad85be1a5a020c0dd11fa02b42b280ad11e209ec2fb85c311a223e40dc804711c201045e288d4808302b40208c3d118109ee05680dd11fa23c454788d9165e01044608b1115cd06e6056834f0bda06e424a8b44837302b406e856511f903060c481b6815b037447e80ad01821b9447841718f060c42060c0ad11e223e40dc8665018217bc47686690bca01e403b807b0d421e6425388cc818302b447a867f10062a5c35088cd158a06e433286690082011c470808b00f201dc419807b04f632dc15e830b02e2351c34f84d909ba137c476828f0f321c3445a85e50e820f9c1118c1f018109ee05688f50cfe1a8446688010eda06e4332827a8723088c2f2427b81ba23f402088c1067a0b3c37082af0a1e03640748b24837306e406e88fd013602642f685ef175219d20dcc8f501ba23f433f88010eda200c54b8041118201e435088cd067a06e446282c71ab2232416784ab055e0ab434f86b101b203a44768b3511b2076c53384828373010446085690132025402e827b05a606e4106427b958601044608099012a0b64106818f0add02b647a80ad11f209ec1c888c5058e1a1c02088c1059e1a844668809144e1a7c47680dd11fa0cf415686db004e06f431484768723125402088c105b219fc4048a270d4223341cf80950132080c0de80dd11fa149c19e88e90db618a42c6427b91f2125403c807700f632dc33f8803152e09ea108ca7d08d902b647a80ad11e1030e169820c815b02b447480dd11fa29542d688d10132026c31f86770bda16bc462869b10062b0c58c857311a902b62c380dd11fa2cbc2b482110082230404d80950cfe200c56180ad11a21aec2f6856d0ade0da406183d307b60e442e388c517022324074850a815b19fc4018ac30ad2084435d85ed1671010638182f9015a23e406e88fd008e23840208a21101219fc47a87e30fae15a403c807700ba01ec02f869f0d421abc4768799119a05d42a6850f14f6189c59882231486134417a47038e0602b447c84950082288440d84ab0d61125606e88fd171623c2056c0dd11fa15a410887030082288440487e50e32011c470867f11ea1aec35f82f9092a05d41a9832b0db602b4478866309470b4434940ad8e06037447e804711c2010451088090cfe23d43f2871902ea15a410886bf092a0be41a9832b0efe01e403b805d00b601ec65b8321015a066c25188c4815b0a4c05d80ad11a9128e25187038082288440480dd11fa19fc47a85658dd223c213dc4ab1a8d09561a9835904aa09ea020cb910ad21594108804711c2235447880dd11fa159402088e90e0623d4164868510162af44048a27165e23b42f8809b012a1c6c46887170ade15b4061836906e20f6c1e985c7071e23142c88873032607845a98b008e2f037438b88fc8e37235447880dd11fa159458c87178bda1d4a381c0dd11fa2cbc41b8ba50bda1c0c5ca456591aa23c406e88fd11f215943748b8b0bee1c0e2e18b1c8bef037447e85690136026433c86391555159646a804711c21364045883311ea19fc401880b14fa1f5c2b285f70bea1c0c38387af143e3682381c2c901722c2a2b2c04711c219fc40587d710062a5c53e84d9011620cc5e2856f0ada1ac41bb823508de02e438387af1b4112ae0238aff11c1128e16a87170d25126e009871a892b1b8c15b8693058a1c5c462439180f60d941d9404181e60104468870307221254251849b0956159224dc04111a212542cb849a8acb011c04d80950b420f4c2b284ba8e37061c3ae456583ae118422f8786895715a402f8b028947165424d449587221c0c02088d101ba23f4079856909461c6a1c8cb650082234438180dd11fa12ac3248391015e125446485690936075c168889489570104468849511922d942d8859b0ad2075c3fb82d1014e225224ac0dd11fa125447a84ab11e1125606e88fd0aca1924381804111a203cc2b4867d092a1c6e023809b012a017c2cc8ad3074212ec1c583da8acb1c0c46a80bb0082234406e88fd0ad20e4447a8565118a16d45a188f0872315a404d809500be2ddc2d888d9161a0e441ed4565857e01042b288d08e070104468849b03ae1c6a2b2ca6d0336037447e809b013215bc47885ed0c7e16b433a404191e2010406e88fd095623d41648687100629f437288f90c7e159446a86a10d3e233453588ec8acb011c47084d9143d010606e88fd095623d431f809b013219e42d788c5059601042d08a6d0ac915ce06e88fd008e01dc03d845508ae14f436c45658132026c06e88fd0c7e19dc2f6804703ae2c6446a845508ae116c22c88350db1010602082cb071e297c1ba8b3689571ba42b94183830615ba251c63f11e1126e06e88fd11e2121631f8a9a87e7029c06a439f831e2caa1c8c3d906be0e2a06ecbb70946037431483f311820e7c468849b118a0e4446a88f10956121447444ab808e2384289856489370e7c46880dd094618a404d8099012a2d9416a88e9072e23c42e287030cea082c0c785ed037a2ad42b7439181ba0e7c468804711c20fcc460851308f6128c31488c5058a23c41c888e90c562dec1cb88ed11f22b8c3c48cb909550e4603d85ab07210e7e23d80dd094618a41cf87e70b62116c3fb439f808e23841f988c10a26128c06e862900f2)) (q (ReplayFast.packedGroup 6 0x26ba05fc0bf11a223544ab48d98082234435e831d10b60c5c20088d911cb17a42f1826b0449236602088d9017e1af418b88d111aa30ac4b3885b08020c743de85e90bc609ac327873f0dba14e45ce48d9808202fc35e831711a22354615896710b610042f182710f47193c1a2873f8082003c00680110f2902fe02088d111aa13541438c3311b20c7442d86b90f7a1e8c2008981134a23944d780bf1692178a05fcc330db630cc328864f0f3219fc4018801101629f43b687d708de1b740a5850f0a722d9c6758993090232b407080bf0e7e1d12472c04111a2235461988d9063a1ae442d840111ca1b7436d84330ca21e640b18aa291cb010417185e90bc609ac470864f068a003a470c2690449236602088d111aa212c35e814514b6269c2f682a3053e063c1688b2b135d235602084f709f2216c42548d18082280c35d48cd80820c5c42586bf028a0a7a464c7ef0e6a144c57048c58b66166a460c5b514ad21e607682b490ef1954370472382b61c8a435c13d02f9210e2d3859a906f046c17a483584361792419c345068632da40fc6450db11ff6539858c84030104100804a8fcf310c49b478983b2166a3c3c3e7075d1d9e1ba83970ecd1e0e4ad819b12391d6e033850c8e831a846a389368e4702a4091471b808200344294717996a26921fec42107fa1142381c1cf05591abe05d82bb1699076e16a82f70316076a32cc20f0bd517e61a185f88caf193c36c45f98ca21b6a2fbc2710cb515ce020800f00220034409456587ae0f64202838a8a4f058451c450b84de017e020805e8a13010429c8c25001e0034255c03b00720ad2145c28b095514161638b5a89bf17cc69644dd808204dc03644c18cae021c32c44bf8a0a01a428444ab803e17e2032c02100c9077e01081de892700d44f944778bfa2fa220ec03318a909e615d8c8a82570ae43fe40f5806a342206ec6490b41025e1338c8e812b062420e408b8082003c00680110f9501ee5508078805702a4015407980820034008800f0f9901de0208ace80bf003c421405d89b2016e5cf86868083037403d807900ee022c65b8041057a0aec47a805f1181011e32e87f680830104472804711f2016c53f88f480b72cdc04a804711f2010447288f100ba15f41b48683100629f45628b5f00b5025602088e5092615fa02dc07b00f201dc0458cb7008223940c7857b012d011e02d85ed012a235402088e50afe063c02388c100f601e403b808b196e017c24a88f480bf017c468804111ca026e16b8884808f01ec03c8077011632dc185804711c20aec05d829315022aca04ac05f11a2010457488e48117026c04588f5012a09e204cc0d917b1025604d82b700be234402088e5013202540d885c10419026e04d804111ca017c4688385092611dc2c1409b813623e446a808b11ea1a0c4018a7d01ba12aa04dc04111ca017c4688bb90135037602088e500be2ee4468409b80f201dc03d812b011623d4023847b00be234404d809500f6037416784bb01ea0f6c1ec88fd1a42295447840dd91aa23d4341880314fa010447280dd008223942c08b630541022e02088e500be23445d382d1110a129c04544ab8082239402388e100b613642f68bc308d9129e00981ab0eb9126622b8386812f2d54146405f812e0ed402f8b9106c60e1a24ac2bd06162a4204bc097008223942be849380ba23c204bc09711ea010447285b711e1025e02088e5177a025a23bc04110d6239204bc09711e1079619e82ac812f017402088e50b76124c46c88e900f201dc03d827908ee23f404b8cb70d0a200c5628583031e21ec0f288f90dca1d4c3c884c110ee1b720f2ca4d119a07944fb40978082239402e807900ee01ec04b858288ef011c470851307e71a1c1eecbb3100109e616388c480bb010447285ed0c1e017213bc75d1842004c54e405d91f2016e23b849510322ae45ba805d1722011c47088d509b211dc24a88190f6e20743eb881f0e32016c02088e501bb06ac045c07900ee01ec25f405b81ba231446a804711c221e4045883300b60be41f982a105ba23040ba887d08de11b42a9854d06a609dc13c80b907e21c1c1ee43f39446235202dc05b053a0a8c16e83f2892b11dc02388e100ba2e4446a84d900b60104472807900ee01ec358879905f2129c24a88f505ba126224ac2f9008e238426c804111ca2c2c05784950545129e02084a711c911de02388e100ba2e4446a84d90082239403c807700f60adc23b86b10f320be4253c29d092b06ac598447790321edc15b804111ca01e403b807b08de02bc1508097835612fa02ecb9111aa011c47084d9012e025403c807700f632dc02e82b708ee0ae46a382bb118a20644608b8716ca1edc3d38723096a11bc47488d1015e0e5c5cc447780f601e403b8cb7057a23d202ec05d00f601e403b8cb71722235402388e109b21edc23b405d80f601e403b8cb71722235402388e109b2017423bc8191a8d017635088cd08ee23d403d807900ee32dc5c888d5008e238426c87a7092a2c6c23788c1015e31b446c86ab008e238404b809500ba016c59882d70212036464b88fd067a0ca45f082ac892b01ec03c8077196e2e4446a804711c2136458d847b08ee2e1c47a447780f601e403b8cb7008e23845c888d509b21a0c1dbcd491005037602088e50b7e026404a80dc869f) (ReplayFast.packedGroup 6 0xba43148d07031e32646964d07802634140c681bd1a0e34d4513858d1a831a744ea4d35901232644f38a4f1299341e68389ea9a6714cc3228c849a5b279c694cc171395349e60b89cc9a4b27a449a89cd1a43066c60b4d0b8d82342614086f90ced341e4f48935139a30246ad894e9a0b0a7415182cf01a9164e22b859296730b6c59c4cb585b60a72652c9eb1342144c4df4c6d994a265a4ccc9b70a262662466c9e5133a144c4dd459398da0cf400b88cd0b7a16941c38cb507fe143c2968a431a05038e071859312ea0e5c4cd4d03933a33f64f289d113b227cc3158bae99f311fc4f9c9d1072e25da466cc6d067a005c195838b064a0e24035840514860f042d885c91972143c46689e315e61b040dd82e7031a06f44f289d113b218ac4f94c998d3a1a7c4ef4c6d88ae0cf41b48c6d0a4232bc6704c6d99320cf41b48c95196a0f2c1e083c90b4e32e46368ce199c2278a67ac9c11b922642670c98b13c226ec667c4d9174132e652184c1086932d622e8579067a005c1c38c8b07fe290c26984c105da16540c64c6d98da1572658c99f0a2626f264cc457067a326429088d9195f1bf435d4c9986d20cf419280171486134c64282ed098216540c6818f1931329628989b4993f13644da4c9b853a0a8c16c80d49933271c60b89e0992b323c1ef8b0c991f134c17486c0991715e400b838707fe1014269843505da0ec42cb818c990b115c1c58389080a0f0421a4c6d87be005c632c457071616f458686f698bb0c6c03641578a4a055c2af4c55878e10141c34c3d856e0ac261dc06d0fa70f8c3e94c258bca18043c5883794be20da60fc16102b60bda605c1131816013a0f6c19b057207b23c2c7850b191ff63fe869a9823253c4e081cb126a0b0402e4bf383822ee6317858c95af003c5dc4ab986ea0842539c31d0c2e1af212fc6770ce2097c11d85bb05011e1653986848a1316a40d28a40866f1e1419b448f8dca2d2221cc0e505c10eb607382e08757119403e436d82be0bdc21c823f044d03b629b80ed0daa1b4428481d9056a0db42478c1881db0eac29b8539075a03b4006834314cd0eb61d585370a720eb436d834300f10eb61d5852f0a72195455c83ad0f250eae23083ab0db218fc56b43ab97e61b841d58bcf08be00ec15a4bf386860d1436983ad00f2117c0404ad795ae1b745f68343068a0eb45f8c00d00310c3e323830e97df073c15a4bed86860d140084be9839e0aca075c34501d60ad2550c653154121e61a280e705650eae0778b8686db0db415a8879170e0eac01c436d868a0db25ecc2d3009e042a5decbb717792f26285859c87570eac2d04bc584c619da5e1c6bb166a32925dec165086609c45dcc00d00221ffa5dbc43302ca09c400746798cf219c4123828097531d843934ba787ce23925d2c2cd17a10eb60eb800f0ca60eb25cfc011001a003c4114b9d8dfe1b72381c2cd0e052e664bd869f12e9108e21183ae97230a045e44b8b83560a825c4c1d906860ab25c3c6530caa1c6a2adc04f021e04242ad84b696fb35cc67c4b7b8c56311a5bbcd890cfd2dd65da86db0c8a1c6a5b5c6b916d52dc618b8af316d70a7c06686ac96d317ac440809696cb118c23287ca954b1f0c55284b50b9d2d8e16b82d500952d7e18c8bec96b7172425482d50d2d2d56164891096a71a9c4ab4b4d9172072c01d4b498e9a2cd435e86bb0a02216a114c23f04512d161a188769687039c0b34b3983460a7259bc6bf0d762cd630a885a9663012c1e9421f843e003a597c2410d792cb60d3831d05452ca60c58229010e306c2d0859b0b4e0eba592c6550db52c7622a845713252c4e17a815d02492c462d3807a961b1b04581c31b063201b2580c6bf0d760c6c4274aff86321ef2574c6e51409283e3798a0e95a7194c370842f0b412b3e2948d0a8f5308e43d4422f846a08ba509c5e30bd209ac31d8a02808301045094a15808228520a1c04102852a2e0208a8a941f01045074a0580822812524c0411491001e020800690b7010442d48538082214a427c041109d182602086089097010442544fb808213ea423c041108d20fe020883e9077010441d47d380821f4a007c041001d0036020800c802301040084ab9808230923dec0410f79184e0208612873b01041ce461f8082187a3c5c0410f151d36020874c8e2b010438a46ad80821ab22ecc0410bb1175602085d48ad701042b5404b8082012a026c041009928e60208a3880db0104036453f808214fa271c04109c50fbe17a82ef02ba0fba096c28d052215c409683f90e4d2ad60ce856f04720a32555c5ad0c822a861d2859e9537010402f800d0022003c01e859e89eb17fc2f344f1808213d4278806c95030b4c18040b1857602c253fc04110b61af412582a294f301040088cae94db0104299853514f129ae095870694cf1b6c28582b494c701040d88d150b0210340a14a5f8082298a52bc54919d62fba52ac0410b620f541e884b500952936020831b06320ba403685d907c6134a501c041002232c2293c04105621674293859a887305945f94395872a10e41dd49f38d9e2dc42c648fd91da23e6232846311eb204c478c69d0ffd23b64d988e98d3a26c246cc9e3119b1a744f240bf8082234446a88d90bda181435c853f0c1a04ec0a280bf119a0bd415182b70446063c1d189a7163e))) (q (q (ReplayFast.packedGroup 6 0x368e4c48d9d8d46264248acba1131d22860a289148553115c4f7857901c62b6c45083cd0b720aa46bd4d359b7e310c596cba112a526f64a986a5132124560a382a28553102c6738c1309da13e42ec840b09aa0da41a2817f08ca0aa406b80d510b62dfa154c32b055236744c68963137a203c48a8b2d1a6936765d0898a98030864600800e978b09c45e24bbd8df62b22515c57314da0044007800d145527be22b80e311eb118c56c48a5931e2e844f340e3914a36744f788f508ae038a47accc506320c6c173806d07fe17a2071c9ef01c636f42328bbd06fe23d25decda302ca22946a88dbd1b82178c2198bbd1b971a742b94da3914a27bc6ce80e308c611946d18dc10b7200626e3ca5f054527be22b89ee9b7b0cf46ce49ef9b3a229407183251a8a11946d189ef0bc61b5c5de8433002236f42f482e70d8137162e185b10cbd27be13889ef00fd368e26982ed0bd1367622b88a51b3a038c2318c8f0b72361a647cdc1191e0e1a6cec0e3114a115c1928d4511f235fc19280110716323e03588e491f309c42f148a581c622946d18d9d1ac223e435d86c106320c6c03683ff07060e04647850f0daa371247cc0e311f2367267accf513d523e619e88f89b8b117423280810f96168c6e147cb8ffe208c3fc87f316f61f2a6e1c65d00f137061ff8361070d36fe4b18dbb8d4a27a26cecda301c636746b083469b63324c4b24daf8d4a25526d6cc8d122d367622b88a501c636742db8d809b3b367429186d50d76038c1b48da988c611946d2c813102e2044667880e9b4702143bb8d448553042c15481129b43310c4b34d9d914a15e4071834508c6119401d80370072362415884d315ca048c0348139026a0e1c67382a30796170408582e0914b115c4524d898eee0d8404047838f0624da1e0c3c106bf0d7c1d74d83815203c26bcc9dd0c562752582c2d9053d22960718325114a35e464786bb0daa2c143788d88960b22941928d79160a038c6ce8c8f0d761b546a286fd0a42360a6cec8a5064a35e464786bb0daa038c3798d8988c636226cbc76d0d46364e4ba8d0b9a16273a6c4c45d08ca20b26bcc0e31af236026c3c4650031361601c8a9c9af3038c6bc85c308c60e226c1c01117e136062328d7d88c600626bcc36908ca118c409880f14571fe43e3867f14562f2a582c339114b0c946a280e31afa2c141a383251a8a35fc4528d7909a52c161928d45068e0c946bf8369114a2c126bfc46308ca0202582cc8509a6004400685730a46205c68787f90f8e13645828bca914b004400688a5071535f60718d609af735ec35286a312bd35ee4b386a713bd35e636a86ba9ad7063c1014ae5814a2b92609cc1312ca1a9c4ee4d6188c6119403f438d879210141c64d4f80d201ac1934b4f87820d7c1c44157969e278a071c45701c6005c0ab8d4f0af235646b0800f023e0594269877707c6088c1c385e50b4e16e432f4d6184da357e10e818c9ab30cfc1a0800e9a9f055c07183251a9e05946a64d4f89a6047c6a6c339001d352664c8d4c993f1a6c49a415781c635241e483cb06d2353c2bc85bd0b72327c3bb8d51001e055c64a86fd0d7635566088d5391621a944b24d5184e209a42f24d4f81c635241e083cb002e0e2c1928d4500d2327c0358013001e048c13884d30bc6325422e8c190a8235442e481bb15921bc46a74d519a9e1b0435d86f30b9a068c5df4d4f916235365f189ea9a93005c1c483870af20ffc64fcc9f1a8b05940ae84d2993f003c03b8269031932561a28343001d2b9609b81228e4b310c4b040e388ae038a09ec9a313ae2b944be40e381c6021c0428017192a15e464f83df07ca10b4210842b19ce0e1c1e583cd0b8216e41a3832b027a157c0f4816912c2278c17f872490d70a7415182cf10d51c964f0892f058e364209ec01306561c94360885b0452063415582a7027a34ce699898a827b043c088813d01ad34d6646894a9a6725844a489bb191a244a692c98b129227b44894c9f81c6021c0428c9f068d342e570899a993f32540718085002e004c2998c85024601a409c86c1070e0f041e485b9086a193c60989e2992b038c0438085002e004c1c5832500d2048c64283469917327c4c24c858a66134a071c45701c5163e4e289971386163c4b84be38d3a34ca2c9c9e913d619fc5158be28ab71bb42ae40e38b26005c07185c30b6e0e22071c593002e004c1958c850b7215e42dd838700d201ac1ff84051486342c071852d0a4210cc6458af30d821aec06b82f905ce063415582a70ab632546928cc31a5932564f489c1123230b46a84c8b810e3422608c9e913d6264466789c081c7164c6428d0b002e16e41c383ff1486101403485a30b7615e4009832b06d2325422e84d319160bb417486290cca063468280e30ac605a46088c991a671a8c4ee49d38cfe274a608c9e913d6253c616830b1b21038e0de8c111a6a289c0718d40982327a44f58c111321342e2dc85330c8a11746454c858b26021c00b836907160c941c4806900d6101452183cb079a171c6998c850a4210cc68581bb15e63422685c433010e342c19582f905ce063415582a71a5e34240888af31a0e349433f8d2d8d46276a692c80d0e321a8c5058947180e2442683cd25129d321600b8593064a34cc1b4838b00d20e242d685c7148632542698c8505da) (ReplayFast.packedGroup 6 0x74c02f409f813e304a6d7c96512b213644a94d5582c6056c2694cf593ca323e3528960813f115c04f486b8d4a1a744b2409f80ba027c2dc80e31b82323c2f185e9031618ec10f811d823a21ac15a42ff8a4a134c0a98562813f0bfc04f89bd81c6115c5fd8dc1191e385c2f48bcf023a21ae0b184d2870b2564289895486470af44a742ff82ee027c0cbc4570931027e191817700ba15e41b483cb07920e142d385c11aaa1bdc2b3855d0a4a147c43589bd1b6236bc6df8ba109c230b4287867f1006200453e8ac50eda2ab42408cf708fe2124097809f1aa6259c17f88fb12ce275c4a789350732065a24ccdc1070e323c2f185e91c2201a40098e13010a197a191cd4f02ee0174191849906d20e144f0867f100629f46a98cf4864f1a944b143239a9e05dc37b805d09320c8c2bc80e307960f246f285670a4a148409f83271a2608fc38582cf0bca03fc28582b2965326dc534c73912dd05de02e8a690d761d4c36080e308ae117423281771652110470a850f0a661b441e08e1d1c560e1c2e98e23177d38ae2e0838310b638ac4b186a713b538ae66188010eda38ac71880d909021a9c4aa4e31856a017c714803a9c57266c3fc84811c56003a70ac6e114de134a594c45700ba15e40718db91c2e17041c1885b1652178c26586e096533894285800f087105de02e8a6903d2115c232875301c614d4594807d0dc2385422e818108ae1b0417c80e306d217041c1885b1c5a17a426889e10296330c616880110161db43eb8e3101ce059c0b48177133a01b467b822b13762f04477886912c2262c4a4812f19060cb46c84e319986200c53e8d2494d329a46fa8e2f9c0a278a716c5e10432134c08c806c9c2b370470a85e8965314d404180850af2115c22e84650dc201f432d85a70b2a0e1c0c6806b165137d629a80e31b6929a622b8df4908329a442043dd87ba19fa6fac05d0af2038c716852308ca1b847128e2f09a610b42858df49c5f048c0348135070e0f2c1e4855e9c5b038c1b48465182636e466786511bf63582667ca79001e343c2b98ccf102d38ae06c8e2983a60ad2713c98712fe2b844b44e2598363582710c0bb1091387e61c88de9c33265426c897e9c2f37046478e11001d017602e8e171bba115c23286bb07160e241c6832500d20f2c70f8e1b0dfa387c70b8457064a38842f48ddd01c638625d4cba9033d04be424812f1741388670b8ddd08ca115c1c68325071601a41c483cb1c3e386c03e805d195e020c042832501c614d426986e102b62f3c32d4e1f9c2e115c1928ddd08ca0e2c034812309a62d3c360805d01c6387c2908bbf1c421734711c2cd1bd1388622e84651c3a142c6f54e1f9c2e377435d805d0dfa385c22b83251bba11941c580690246134c28786c10d762d3c22e805d01c614cc3688bbf1c3a173470f870314d9387e2e6867f10021db44ce848101b2307270ec07918321f32051c0a30071385e02e80e31826115c2328ad907160e241c6832500d201ac1e585e30bd23844472818b1c26385c70dc5251bcd385e0428e170cbe386629a8e149c2f117432485b50e4a37ac70ac11d09a5384e091821f0866134a708c5e304d617a2707c651184d38360068e0b801e0062704c98f129a27b448b4e0783420632702c6a112c1380e5ed8bfb004e14d436880dd0bca099c03c4de789a6157c0a981229b07379c0e782ad056a0b4c6c14e01835a0a72537c42d0eed017602e8a6f1bba37f26ffc8030e760b926fec45715be0c9445a4a6f80ba0da422b846515b20e2c1c4832500d6171c2f185e9116a239431c863b0312087c53785251bc929be53780691a9e34126fdc21f0bc937e610c85e8823b056c08e82b5031601f221cc2b5055a10e401c4a6f9886258c4ad8783185a29ba6fbcae5054537d60068853056937ce4a88df192aa2b844ae4def93422754570897a80bb01746bd4ded837a37ae15a82ad059e02aa6f4c2af055a00e40e9871a9bcf0034429805f056937961e583c90ab9378e4ad87830ae13786198895a97970cc44b2405d81c60da422b845d1b6a2b641c485230ea6171c5158d611992074c15b82b500ba02ac4e589e712660b3c5e54ddf833625326eec4f315b128ae2998535145534a6006812289d3148c376855d09d22b625e5c94d033634a202ec05d1796322e4e4898519162e8202ec9db131201744dc4bcb9796288440486a10cfe258a6edc9d112ee1ce44ce4dd193a218ac4ec40e388c6038a154c5210869038e071840b0552376c2bc8dd09bb7038c2058af69b2b0ce46ca4dd5867e14cc0084dd3843617a2154c463055130f64cd851313710aa622b82a897ef14cc3278bf68553038c154840b09aa0da456c8adb0b4e16e461e8dd309de01b46ea8dd99aa2086c6ebc5e50bd20f9432f4dd593c2368e5d08da29ba72b641b48ce10bb20c6437e88469a6b176418c8846987b0cf415449ef9742205a154c0e3081627bc2bc84631ba230f415489ef1aa215e4071840b06d2115c2628adb0bc617a42d385c10b72197c6bf821900da13bc69a4daf9b5e268a6e6c037040534d626a8d3511421bf46e64c3d93de15e4071840b08c630f46e8c45719cd373e3508962987b118c22b82a91aa2038c26a836908ca13142f1864f068a3254285871b14f230f402d88169b9b23542864dbd89de01b2154c4630551)) (q (ReplayFast.packedGroup 6 0xbc447882f6863b119407184ab0b720e0c2e0857901fe0174071831d0792148429286f887930f2402e8c650ab90c7629186e10c520a84269811b00da085c0c681bd13c230b43408809144e16344e842a194de1344142c22305ed09ee52f8bdd1b8d03fe22b80fe8203068c13d40ff80ba038c07f840b15b22b6c52f82f102421c8a07fc0e301fe0f2c1c4845d0af20a1425b84b90d1e0a840808aa2850b03fc1e583890af21194142868f09661d72142c0e301fe0f2c1c4857905090986290855504c10a1622e84bd0e160b3c08082ae8393003c0e48d5e81ff0174071831d08ca2bcc1b480ff07160e241c68b4f00d201ac2c985c30b9216c414280191486342417c8157138e15b4510881b199e278a684c2ef03121baa667c69f0d62282c5c9c4d913111e0e08f85351c290a16232809f18ce006452184c10552383410e828503a609ca2c9c0ff07120174071831d08ca2bcc2c985ad0f0628ce00c8853948635223fec69d13951e0e07f83890b2616b402e8af301c60c743c146f9801e0874519459381fe01741c6838901c60c744298da90b8e333c579836908ca0e2c6d2806b00d22e4c5798a431b7e1be41b4846504c2164c6824261801e357c60d82610ced164e5218593010e3424314843309a60bac0c681bd0d3a279c49987fd13a936fe04280830cc23422667c0e300ba0da4579846510a636a46fa8cce9917322c4e54da990a603fc1c5806900ba2bcc071831d08ca173400c8a431a92068c2328c9b0dfe23c451986dc90a703fc1c5806b00ba0e2407188530b8e36a45c9c1b7172606241778295055936a602e80e3063a03fc1c58853071a01a45a784651a0a12ac22e8da918ce134c2ae82eb0cca06341548dbe90a70174071831d18ce03fc1c483cd071601ac0348b4f071a11941b485cd10a6006452184c10552388a633c11f0a4a134a429c46515e6148c269855f023e1b840be82d910a6319c0d18de79ac235fc32d4c6782ae0b643148e2504f60a0c0578203037a319c2b687db1442292c404858d13a5319e4e488491309214e5fb8e111486214c53c8817021e02bc42440ff81c615e407f85b70b4a16f41b4845d18cd23c6175821d1c2a32144784c6795460b4406c82a1015e26744c584710f661db43e5c9f309051c966b0822681ff15e402e80e3063a2bcc1b480ff18ce169c1c384050f060bfc3e5831d0f061c9422e8d811b53133417b818b1bd51c962d384650af20e1c034840506d2134c6c0811f078236a421a8597031a0bac39282a29b5316540c682eb1a090f0622e85790782379217fc57918ce1bdc232845d0aba0bfc29083c11b5237926afcd5f001d379670e8e251b8536a67088acf8ae61a7456b47838f061bfc36d86dd164a360432988f18a6a003a3c1c4650a462b3c2698877023e382a07fc05d01c60c7457983690f06156c07f8d490f97290c6d440ff80ba038c18e8af30f0611942bc85b9070e01a42ad840500d6117447880ff0a1e148429287cb1bbb003c10e81d3031903fe22e83b109a6157c2ae811f02fa1994154870b01fe3792478c465187622d47088a430c760bfc47885728ab716e41c384050ab637d402e846501c60da4667cda91b6a14cc2668a35199d156e291855a9b1318e461d478380ba2bcc071831d08ca1e0c57bcd49117b290c04088bc8e4b02bc39248bd8bc6384432f478380ba038c18e846515e61c8c1c38069080a0da422e83b10f0622f44f0867f100629f4715869f13c522f65fb8e11148601f4667478381c60c742e985790a46134c2af811f02fa09ec07f8c1c8e4b2784424898a8e4715e41c18a5f05e2046c682431d87fe0c9452f857905de0bc46e3812109ba086c10b8d8880bb12643928ddd0d8201745df8af680bb115c39284991bba0174360831f10b60ffc18e86bb0de21bbc345878301c60e242e485b1154634343918b9309a638cc45e8b691af5353e6aa80f0977b01f4706472588ae12643c1805d0712170c2e48bbd0e4a017424c838907960e2c0348325071a2b640718e3d055e355439184d30a4211946f44bbd80ba12641c485c307961e0c5de805d09320e242d885c90b860f2c1c6878301c62b64192838b00d601a46a782851c7606dc0c48187002617a470d8de7098214841398e0c8933115c02e85bd0b4a16dc3c18adb093235ea71ec68b05ae344a71dc4650dd51e0e3c1805d0dc6115c35d86bd08162b642ec824919cd245634586da8f07115c071805d06d238f41c583890b86172471d89151c7e256c3c18b6112a538fe4c586a1139624cc69e894c922b01ac2328915036e061c6864e3d80ba16dc7174e199c32268271dc09f131635a64f184d9137524560348d4f0dd70a8c14e82dd01a9027e3758d6880bb017404f891509e62b6c2dc836913c2176427984d5165a135423284c51742205c6fc86a71311245604f8457122938e64ea89a11c6f1ce44bd491586d226f426a8b2d0d4224524decdcf13cd0d3e073871a82ef1a944f2409f82ee027c6bd419788ba264433f88010eda20243a889a317420e5c1a7409f813e01740bb8e371379027e02e8177013e38dc71c85bb032d38e635d8e370ba622d422b8dc09c6f16e467a4e35829e27c2719c30104ed048e2698465024538ae4ee89b91b92262270bc9df0d3e27aa709c05f0e360aca6f2c4651c6102a605480389b7f) (ReplayFast.packedGroup 6 0x6fc396450d80d61d6a274c4c70931132e4508d0484bf2f1c12f44999b2a0bc2071c249065100de01b840b08ae038c231838a81c7038c2318498879b196c37040e38af2115c01b840b0996038c01b83cd095717642638d18879b115c01b840b01c60da41e684e909561432274c4ef079201b21e6c4d5114a1a7c1e644cb88c6339a25eca5f0dd512ae08d814705e110e653c800f13dd0f364ed8ba113110aa622182a8879713041d8843515ae003c0458d0f173e37440fb87f28793374c2648d18878324bc4c589c71a7a252201bc463006d0e3616b8d4e870f14842928010863b386426c8b2885ff2e4c4dc42e18a6607cc00842a1888237da130c93b033624820ffc97513fa342a0fdc425086619da0fbc8c90e7107ce3748bb482ff0bac2f44157925618ac496411d83960ab40ff818c8227047c17b40ff982e15b42f7826081af10bc21985a080bb357c0ea800e809f085c0c6403780ba038c22b8465023a0c940fd811d08ae0e2c07f803707120f341e58069064a119422e80e3009e1aec34586f10542035c0bf8112809f115c01b804f02ae04741c5806b01fe0e242e481bb0b8601a45a78325071a119402e80e300320ca4178811f03ed044e08981f282af00dc22b811d071217242e1838b00d601a4027805d01fe038c5a581bb08ca055c00c411d88ae00dc232805d01c616f46e0811d03f7290c255411d806e115c2bc8ce700d211742de8dc108ca03fc071811d0d761a2434586f101ae07ec150cd55055d07ee0bf8c0b03e703c4157411d806e115c2bc8ce7080a01ac034845d009e16f41d88dc10b6e017407f80e3023a07cc22e85550a1e340a0fbc2f117c2133465c8d5e83e716dc2bc815782ae1a2c1948be103c9055e36e86db0a66306c32d411d88ca12aa027c5a50b620e2201bc46508ae017407f80e306d200dc1c58389071a0c945a7806b02ae1aec02787531bfa171c33281bb03e607dc08f82f7031604720fbc1f71a5a341a0fbc45d0cfe20046ee8435099a0bdc0c581e3079107ce40787d90f8e34843d5404f80ba055c36086bb009e115c01b832508ca07cc2f185e9117a1b4426541f3809e00dc2e6805d02ae115c5a78325071a119407f80e3003207dc65784c118ce0aa40e4800f105e07ec0f9827283ef119401b804f00ba055c00c85cd0d82115c19280e311e207dc0c681ff03c907de0e585cc82af115c01b832500ba038c0ab81f70542290c47e42a181c6017401b815703ee3522130cddf126507de22b838907960e2c0358069071a11941b484e91b6a36246d284cd146a28aa0abc04f08ae00dc1c483cd07962d3c192838d08ca03fc02e80e30b9a2bdc22b832508ca055c5218e1117ee2ef20abc457071601ac03483690f0607dc22b82610392021c29981570507279c101c69f13b5055e0ab8203162e322a101c55f02fa0ca41418be105a6080a130c82f06520bba0fbc4651026040e34f87f8809f115c01b838b00d62d3c192838d0712119402e80ff01c616b42da81bb02061b040278caf03ee290c18e41f798ce119408582a11bc9040e01b8457071216b4192846500ba040c519410b80fe020403e8dc2820700dc027c0ff08ae0e2c03583890b6a06ec2d68b4f064a119402e80e31c06042c00c403788ca038c255804f05c2168c02e8457006e0f2c6e0845d096e319c62a857908ca038c521810b0782117422b84b70a4212f437b856302062f3a027c46501c612ac02e80ff0af200dc1e5845718aa370422e84b7009e0ec4633838700d601a407181f704c2117422b84b718ce12f41948be11abe0aa4332856302060ad20fbc4571b8207dc02e404f88ba0ec46338465141e07a4027403788ca038c25580ff006e0b8422b85a7070e10146e085a30af2017407183691486042c17f84391291132e17584d282171e0c0858be115a6357a21cc45713c219fc4048751194e200c43488af13c6262c6b4849c85c303fc23285a901c60b8418ec03b08710b8602e86c108ae169c1c384051b82168c2bc846501c6290c0858caf18ce0f04150c52109a60bac0c685970b2a0aa2085c8f105ee063426685950dc100de2bc846501c60a8401b810b0956017422b8dc1070e1014035806908ba0ec407f80e305c20ca463382f117c213346af855d0cca0aa2170c4571b8201746338387080a07de22e83b10ba60724154862913c219fc4048a271bb5042e01b846508ae0da46d28457006e0a846e0805d06d2290c6708d49006e115c2ad403788ae0a841c3840508ba0ec46e0857908ca017401b8a0f03d2319c027c5d3117a130415481c9003100de22b80ff08ca0a841c3806901ae0da4027880f006e205c3ec803900fa212405d817f02161f42027c45d08ae017435d80ff08ca0a841c3806901ae10146e0857901c6290c0fb87530b761994027831d0a1e133469782f703160b8408580d90792200466189d312f2267c4f48b7b13b50f26287876d0902266c35189a285c30b84156431d88ba0ec42698435099507de22b8dc100ba290c36080ff08ca0e1c03480d701c60da42e98caf0f0623c40bf82f7031a13340de81f503ee1b84089862913c219fc401880914fa289c4a4858d130e27b448742a188ae01741c18b0d00ba038c2dc831d08ca0da46d283c90542214a2aac4d31972132e08f8ddc85430a8441d8d4887932e7426584cd1486))))) (q (q (q (q (ReplayFast.packedGroup 6 0x137400e894c833309cc09685d114f2146c51489ef1452066463c892683330b1c3408a290332317c4c1485f90161f5c4018ac302ea2e8c2a983f10ad90666406871910161f5c51485ff0332024c047879f8122237c2a984d510bd066651485ff076a1e7c4018ac310e620245138adb15d6203438c8a9f14fa1aac2eb801d0f5206645a789408f3f28a41da879f16f52e4e1bb856d07f62e825bdc6a51a212d3e195833112b22bcc594cb5f0bb1146e28d8d40961b180401b8b0c8a37146c569c69d1265146e33f851b14f209cc2e882c715a527f621e85528f3f2024513851d15b6200c5618aeb14fa144c28b851913fa1e7c3994ad39012289c28e8adb10062b0c575880d0e322a7c53e83b50d3a23dc4c789bf0a2e0664363823318c227f228dc67f04e617442258a79025a200c404880d1586289c38c8a3315a62c34594869d0a3a1374163851a8a3b0704319858c89bb0cac5e58a5f05de2f5c178821b036e1374151451b9012289c56d880315862bac406871914fa08cc22e89a10a36263c4d08b4b0a3a35c43984233901a1c644018ac304652d2e4c78377114a0fec2b64b29858e2bde048808f15ee0d5a58bc21b00d92c3630083e309d6104257bc091011e0cac198835911960be45eb82f10242118c3c04ad39012289c56d880315862bac54f85d715a61a744a6801d131d2b6e01a80330b212b4e46382c119f529e6139812d0ffa29be514845d18d928a627686f315bd21f61f184108f3f1e7c001412d84e604b4351887d08ae28a2519c36916f200da514c92d139e271443288ab11d60a1c4c4867f10062004405880d158629dc3eb87191a921aac4e989b9058e1a94638895f14521b3c3188633146608cc5154a3386ee135c6d14a2b8e0e05c463989f094530c5c1958aa9155e046c0908d05144308f4060487d8d4624b44e78273138a219445588eb025a17441da867f1012202c4068a9f144e35245108a870e32274c4dc85130a2e1464163899b08aa26240cc86c70b1a31840e080b504671ea44394199858e146428b86cd066631844fe873310e6066411982390e4207c443e804493fb146405a4003800606fc1bc85908beb0ddc2fa856c93df11744cc49d389da1bcc5e147f1881a00da096c2731a921aac35188eb115621944e289cf128e24b422b801d1311022616085fb0fea23c4395401d83360b043408803158615c46ad83f91012289c54f8089101a1c64562801d0c6204b419a87a90bf61fd4637872a825b0b0439787f1156a17ea00ec19b05821a044018ac30ae20dc44048a27158a356c630812b025a007414848f1817a0c2414948c9826a05f2429c95d0c56257a2bbca4f14522c9a139c2730aee279232fc65f03661764662481b8926162a32fc2490c0a06ac42d83e311c9181e2ec86c08b4f1a944a942738aee09cc6474305810a14943df4273860a09cc2bb86050cdd15de18285750c1e09cc2bb85a70b0606cc0d585d911ca33141f1885a8b4f0c1430782731af515de182860f04e615d46bd860f0b06206c35d884704921762182c30511e22792072c0e50071050e2bb860702850a6e14d88c903a6375a182c5a70aea214c2fe88f1060a160c0d981ab11ca0f9c32f430593d6259c2dd85fd0aea253c182858313d224d44a782c1031e2a424bcc4650f2923c62d38d529193062c14d45758aea00da429c5a7182520be35289368b4f169c46c472589a6177c17a45a784e617f46a444f189b2270221fc97b12d213644b7425f84e60cf401b8583087e06ac0d9825f09e2297c14a85a70cda104426887248b4f09cc2d387258e4a0bda2d3c11f1afe2ed470944f18e4a0bba21fc0370b06097c2dd827310f6214c0da843f10f60cf437c82f6887f00dc21f82f50cda046c03684d1082113a6299881e84bf09cc01b858304be13a40d981ab0e4a2322274c6ed0b7621ec27484f1180a131c17a44e98b7621ec2d3425f806e160c139882f036606ac2748a5f080e097c464c33d098e0bda417c5bb04e621ec4178853036a13c4602843f85ea0bbc08d833f1ab201b41408645087e19da429c5bb10f6169c139482f8b7621ec2bc85a7849227da139c0370b4e09cc2c1872d0eb6206c23183c90bb2331418d806d07c6119445e43c9849237641e48cc4903716ec332887b0bc91d6e69a86ba84e71d6c13989e48fa30cec6a6478380720ac23adc2730cdf1a8c4ec42738b4e16ec01b85830e5a21ec3ad87d10352061c2ec86bb0d8219b4332866f063601b420883df0f0609ca3e8c5a70b7600dc2c1872d10f606d41248c1508c61ffa3c1c33b06722b5a3adcd2d0b7600dc2d385830e5a283c2dc845d198620046cb86a3187909ce17b8273023e003a396caf303661762391c4c905e9197e23287fe8b4f35242d3846308ca22f41f284d11b02088c14285e51aa2197a37cc11b01c51bde68e82f68ac300dc2c143cf8ac60f3c2b045a7806e16ec6a485a70ab6164c56b87230ab6164c37b8ad68b4f35242c9855b0b7600dc2d385ef0df21c8e2c181ab0d1d1be62ad85930bde1bde2c1811f10f61bdc0da833b05091bde12482f48bdf003453c45a79a9200dc2d38583035617bc347c463075517be2c9855b1b95169e6a485b90b7600dc22e867f0b0621ec2cac5e50c522024513869d1c71164e31e8d628af313ac6de455b87ca18ec2f145558322) (ReplayFast.packedGroup 6 0x1d9440c880f1506115c4f582f90d3e277c4c88adb0bda19a4335824d0f161ac439284f095b727ac34f89df08c611943ff8223077a047c19d82f6901f203c541c01d14df27ac4b7c6a112cd203e00e87fd003a385a3fec46508c61ffc1118bd705ea057408d878b07791d9600e876513d1163e2768a048a3b19ac58b86ac864f2a0c5c042198022343a0d0c78b0c7a309a00ec1a11a5a068400e85c704e6086433f8809144e11742c74219834235ec10c801d0b8e068428e832708ae1a8c35588eb10ca262442c867f1006202c56187d7163208dc50789b9087617ec55c87f509b61caa28ec21904e600742e381a10ffa115c2e3880f141e19fc351880315862bac35588eb1372262442c8b19046e147426d84d718ad203e407845d12dd203e3798a048ffb1354279867f0a3a1f4e35189c48a3b200c53e83270d46287c4c443278d4625d2127c5ff006e064c468866d10f9068600e824f04320c9c2ff8463034217642328c55101d093e5378219003a09cc28e87d3049e17fc01b88230ffa01a4035887d0cce30ea411c5d90986374a3e9c4570bae1aac2e387d30d4a2114465895112a619fc1ba8859100604bc5d08ac318162c623e9c82318ca19fc401880110162b0c53e8a770eda1f5c70f87d308ba389a3e9cc6516f62bac2eb86ab185e2fdc3e986cf06562b6c3328ade95b70d2c5af8ada8fa718a463980690fa531ce2ff834b0bc605941f383bd18e52fde50f8b19148e136c5fb4c7388ca1fca632c5ff0de6112461ecb030d85208e2ff84d50bb213cc261867f100629f46e98c648a3b29bc10c801d0b8e09cc411851d1385208e22b85c7187a208c58685ff16ca315635d82230cca1792411c5c708ae30f42eb86ab145219fc401880110162b0c3b687d715d6387c3528b7b104625444a983751632216421d8c549047171c2ff86bb0d821994526846308ca20ec22e882318db2b843f94c3d8cfe200c53e84d5187a31963528c5d92a2287c4a94a6f843229bc22e8a291961068613f85ff08c60c640d04a6f84e6086400e8c5d14dd317e17d82bd06a12f762ec84f717b9317622b845d18ba28a44cc4c5d8cfe20245138751100629f456185d70d56171c5758a2912de0eec3638b7b0e7225fc1ba8859163230bc62ac12f17ed25be4b5851312dd30f62ec85ff0a9d302e1fd8bf7846e315a5eec85b178d2c36352895c8777024c04688d7072e0eea28ec9710cfe20043b68ae118f911262248b0c8433086428e41a1843630540d0880e978f06b40dc4219843235225d3c1ad19350ef62ad83bd001d165600b8ba6877b18f46fd424f8d4a256a10cc59510d506860d08219049d010e02183bc978718f40074bbd8d4225725d1c6a112a12d6635087948b2b09cc00e85c70b2a17b422b867f10062b0c34e8b4f939625ec58c898e8e4b046c2bc8725162f04fc2b14af787c6290a408c81709b2204256dc06918752b4e41b83e30bd120de41b806c8b2b00742e3845d0cfe23f411185949237164c007454f898a374a00ec01d1236153c2ff8d2c9237007448d8d2c94f331c44f7c5490e0e10543d784dc92370074193801d0a9e09cc2e880370a360d2c19c833b0ab617ba430c46b14ad05b602c87070f6205b241ec6310736162a0b6c9f1087a05b22a7c01d0a3b1a744f344dd93e210f40b7854e833324dc6ad891c829b08ac036412d811e02441ab401d88ae04b42eb82730ba2007447388611256270c4c38d410d5617fc01b851b145226dc33f880314fa2b143528c2f12ba14744a2819b0582356c5488239011100760cc8273025a17441da814d0bfe00dc28d801d10ba238c4c28a29136a1a944ad84dd0ffb2c0c5ac44dd8cfe202c3eb8809144e200c53e84d5174215241f884dd01691a6e621895a803b17fc01b851b1452007449089270cfe200c53e86a5185e247428e869b12351c8e0068a028d3719fc40587d710062b1456188c3110620f42ff86ab0bae31c415e8ab50e561fd42fd856d0ade077c05b8c8119e20a3a00eca290bfe00dc28d86ab0bae0ed4352801d11a621344a9851d127609846ad82c70d36200c5618ac5051a04ac2b8830907f2315a28ec5ff10b6064c05f85d90cca086c39184f4803b2dec2ff867f10161f5c70f801c89bb18c4094c4150b1502d626a85d908de15342a4822b0251007633f8809144e147456d880314fa30bc5618aeb10161f5c54f86a50d56175c163801d18e229e419586c9066a13742c584d5016a1c7620a85488a3717fc1f1844709ee1042282c447082113760c98937069727bc5af8c5c8327216c36040b58e5e1c7416384d50bb21534282822b0696011405a819303e1053613987fd15a605340cc8273025a174434d880310162b0c3eb8a331c3e146c34d8809144e147456d880315862bac40587d714fa0b1c2eb83b50d3a2dec00e894d18e230bc53c83350d9213742c5860107c6111c20884d50a9210544fc4a79900229dc352880d0e321b3c11986311455053616382730d02203438c812d0ba2066457b814c93df0bc4177811b162d05360a6851b8d3a263a0a6c6811012289c56d880315862bac2258b0d0bae053465e851b04650536340880114ee1a944048a270a3a2b6c4018ac315d6203438c876d14fa112c58685d70d3a00744a684dd0d9e18c422e89a1169612046b881710e0e0d4c0a689f08a37)) (q (ReplayFast.packedGroup 6 0x132e1f185e2882f1b9411943f386823564008800d102d0f7e25d83d284e70b3c14f424f987229c465e8a5914ad077e00e86ed0c72065e29186d880cb02dc0ef401d832e09cc00e89c7003a01944f041338a7e13e4067c4e30d7d02262b781df0ad9019600e866f00ca0074044824f07e6323c27183de80cb00740448065019e093c2f6853f024e25242a286ab11de21a4457891305861a044018ac314fa15bc2b68457033a262c1bb81df00b204cc65043f38bb21834337424f803a19bc139801d0b96022401b83f3195e093c36043f38112007427686fd191e0f8627b8b030d79033e00e866f003a033c4f0431f89ee1aea067c0cf063e01940448273003a172c4a482bd0d02200c5618a3307e61bf41f086ba87e7093c1f0c4e3191d093e1278b03191d033e18f8089003a033c1efc6fd0d7d033e18f8065011200743558949057a1a044018ac314fa0e7c36085ed0ade15b40ce80cf191d05ee22b898a819f05ec093886911de151408d8149015e033c4c583771b1e11ba1cfc53f0d810c7e044801d0bb20c7c18c8c8e87270af44a2431f803a022427686fd09f2212a0fac45d0251019600e89e1011209cc00e85cd00ca1bf41198bdd0d7e0c5c6bd406581121174139801d0b96173403282cd02510326231806903260c7c14e82a303ea032409b83a709a6177c0c640658726216c3f8885b088a012425884ed07a60e7c20886b500ca118c607439f87be0f841d9439389da1b042f6839f037109ee25882d9019a05ec403424f888a21f2119c8d511a106860d6806c832f00744f241338f9e1392094c46308ca2d32044c01d11b1019627584450ab9007622b801d00ca171c4be81dd0252065c2878273139a275c4f488bb10ea23ec4c883750112270442c867f100620244058ac30ea21f5c58c8c71087608dc59087270e4204cc4a78195109202dc05d8392826709cc00e89cd13ae01942e3897d13d226440cb81290112270433f880315862c64355850f10161f5c21d8859046e21d447d8c710e561fd42fd85d7026635ea044c50f13a6147c19183f31345019622b8273003a27a409481a101123684127812904e600744e684cb00c9022600e827313d204a42e881a1138224d41638681132227344eb8803158628cc56286ab10ea23ec099894f1a0e066c6ad83f904f6175c20b8089065608ca13dc9e9126a0b1c3408803158a23c413d44178a360d2a099c129032e0c5c26e85d9098604cc30b8dd2834324d44e689d3129e0b04342880313a6253c3798ac5111a163c4b34129803a09cc4e681290b8e25f40d08416889319dc65d85e6882f115c4c8837518210686094801d032e171c4be89d70a3e268c1cb89e90a1e27fa094c01d14de09cc2e883b5003a24d44f58197139a275c4f48765193e1f5440188091586289c65e81a11382115c287887511f626442fa84d918e2152438387af087a106409441a193d2327c40189eb08ae14842928ad713223264224841714be068220bc9cd158a24d44f482c7117621d447d894f1a0e203c24e41a18892088417a8837099e046c0d043038c022bda0dbc1b703122b4a0cbc01d04e627342788417032e0be44f4862d129e318c49a845706461a0440185c712fa29f456186ab10ea23ec4c88d7b0bae28a44e0830309ae2fda316c41709e2007413989cd032e132c127c24f1af5132e4f484d509e613dc42d8302832f105c278801d04e6275c22b8b030c2a118c23287ff15ee27a418b8323032e283c4e0441789e21e6c3fe8065042329e435f4065803a259c4e08273139a275c4f484d509e617644c8822b0cfe200c561830300ca17c420b867f101a1c6440587d71012289c45d887511f60ed42e38935058e2fcc316847302e60bf42a9821106a511ce59087070e5e1ebc0b789fc8607264433f8803158a29f44b388bb11f6253c1918ca1164e0c0c0ef846c80cb27a411589670d56019420bcbc70ba101964e089910cfe203438c880b0fae200c53e84d5139a22ec43a88fb076a171c49a82c700ca0ddc42f8d2708e624640c7873c80cb13540328c7102e60bf42a98353082e0cb4108c32f13f1019656184d50e561fd42fd82110ade0dc40c78065013a132a3fec4f10f3600744e089e913ae09cc3fe813309ba0c8c0cb874d14f319a43604197939a27a43408803158a264413d88f10b8e25f41ba819691e3253c4e689351a0e203e0cd8d5c84f727a44ef868110062b0c4e685f1129e137c40587d71012289c54f8ac514fa22ec43a88fb1572328413d479b8de61f7226ecaf30cd22812099c01d13be09cc4e689d713d222ec43a88fb09aa13cc27b85d909f213b44c8822b138219fc401880910162b0c5628a9f144e1f5c2f88133129e0c8c6408ab904f725f42e389351a0e066c5f983710c5a23c4001cb210e0e018c3cd8a090f5e137428a8002826700744c88273139a27a433f8803158617c4406871914fa08ac17186ab050e203c09982f105ea0cac11e8a8b056e0d4c0ba82cf123104ce00e89d704e627341718991045627a433f880314fa2b0c2f88287101e04540908133174e1742099c2870cfe203438c880b0fae2024513822b05c622ec43a88fb076a171c49a82c717e618b453c817302660d4c057832b04f529e6590870714561cbc3d7815109b918b6316858b083629e2407c87511f635bc0b844f1803a) (ReplayFast.packedGroup 6 0x12762c98669176911ce00e851f05ff000c00e82ff08e636d41878a6c88e7000c00e82ff0dca03fa21fc26909ea130c56f44178dca13721efc78b0ab50bfe00189bc849f191c36d40ff868a0d0c27485ee8183239c1dd88ce80070074060800301fe14cc10ac53504230cf45ba8a668333003c00887c6825f2ba42ec861706321e4207fc01d0a3e000a060c00305c6030400e86e50dda0854287852f01fe0a1c22b867f10062024400880b101a2b0c513876d0fae1c6470f812f076a171c0cc869f10e222dc4ea89cb131e26fc4d08b4b126631c424082c717e629640ff87071c6a28aa0ffc5f310e5066633f880b0fae20043b68809144e200c53e8ac3138a273c4ee89b9131224b44cd82110bea0b1c127846e825f19fc400876d1012289c4018ac303fe065c0cc869f025e38620cbc60312e103fe00e82150a5e143c37286ed0182115c33f8803101220044058ac3158a289c3b687d71c3e065c1da85c7185a0bfc34f887113aa272c4c789bf129a26845a5893301fe018426f8a5910c10bfe4ee8947115621944c482110939065e33f88010eda200c0ff8197087e386434f85d0842b00743328a1d000504be09789be84230bfc4ee41998d3e263c4bd83751149065e0cc819713ba251c47588ab10ca12744c4419990ba238c45189cb130a12744a141978d3e263c55c897a800700740cb82150006148c2768416800700740cb821501820f7c1da85c70c02143c297867f10062b1422b8003042218b4616867f10161f5c70f88010eda20245138803158a2b0c4ad8845111625744af895912aa254c0cc891d126e378c63885f114b217cc5f9806108d611ca001c67f10062b1422b84d50bb208ac53980030c5b18b435389c48c5b1a9c316466b86860c3a316c947125a066c5934003985a19fc40587d71c3e20043b68809144e2a7c4018a7d1586256c422888b12ba257c4ac8955165a254c48e893718e20ddc1b88ca114b22fcc0014601803a065c10a8a2f07be117406084170bb229cc11585c708ae19fc4018ac50db236d43148647065618043538947125a22344e24601985a19fc406871910021db44048a27100629f4422888b12ba232c4af895912aa1cfc4a9891d126e35c40a58a5917e6318464143df8cfe20043b680c108ba0f7c28786011b25180e4e18ae1132d08463a98b35042118063538df28a3718a4323808b001e00340088b9f09cb1ce43f943df803a065c10a84570cfe200c53e80c1082e13541ef44cf938625c439c8996882f1b64331875287bf0f7c35389c51312287c4ba43df98ba256a10ac0c11825065e060801d0dca304a097c9d5131e29644e585f111ee22dc438897b169e37bc1cb873906ea17cc28a859104b604bc39840c1832e180c3c5866b0cd2007410a80c10a461c92060c01d032e19a410a8bb50c7217fc2f680c108ae19fc4018a970db214cc29a8465002215cc65b800f1022351a189c33f107601fa10ac197003a18e433483130bfe17b406084e90db2143c29a83df0b8e06643508214833306644ad43df8cfe20043b68def0d422544400876d1be108562fc8572832f115c26785c7003a18e420b8197042a13a43a985d909ee09fc1dec44d0ced08562768ade832f007431c841707be133c2e3819709ba14cc29a83bd08c61394006827d0cee112422682150c01137631c86d8832f007431c8197082f0f7c26785c7003a1b9433f88010eda105c26e8db50a1e14bc0ef851b0ba32b844ea451b95c22ef226ec01d09ba0d141de44dd803a0f7c37284f087bf133c2e3801d0c72137437283df0dbe208c3a943df8dca18e419f8341077a19fc400876d07bd137626785c70182007431c84dd0cfe20043b686db0c720cfc1a083bd07bd137631c86ed0cfe200c28d883b0bca08846da85330a6a119400884dd0ae5146e3768341077a118c232881309bb20443c087d9102e00b43b8849c899f030400e8cc310062b1426e84cf0bb21d4a267c01d0182133c6618803158a13742ca846509ca0ef429a83451b69133e0608cc310062b1426e85d1006e007426786e50a36176461e44cf8182330c4018ac509ba007431c84cf02362e3400e866d0bbe119429a8533185a18e431682f90bca08840088cb7140622243e3466d877a0d04142462d803a177c299853508ca1b541778221002215cc65b8a030f8e066c24a460180d236222efc01d0a3f0cf46da44dd803a18e463b84dd0a3e1b9427486d90db614d42ef84c30ea5177e47c8cb70022003439f8a13111a1f1a2c7c00d09c9147e00e84dd0a3d13c623184f089bb007431c88348183115c0604101801a00440804417974625ea1efc34106261b64274850f1baa0034080cb9f18da022a060c01d082e18e406086690c0604041ef86db09d232521efc4f107ce17ac47086da862714bc36c410189ba1e2a060c01d0c720c4c2c785e5018204041ef801303460b343ae4101819a04041efc0671ac208920efc6011341030600e86390bca156c189858f00ce165401b81df01820f7c1de8535192a36d21efc04b0ba2019c47083de8183163c033801d0c72179406085de8c031a844aa45df819a1c2a1efc01d1b6a1b6c5e98c0f0cda0f7a2c7c313003a362420b851f8c7231dc2f183e709e31194272cb5910250c4e00e831309bb0c5408d8a2486270074267821b062627da267c63900da))) (q (q (ReplayFast.packedGroup 6 0x8cc08e84ed0fba07a4126851d064206d409c875a823b08cc1e782770006171422e84390dc6280411486bb0d7e11942318bbf049a0474310422980060b5421c86e30dba0d142e28a0104e2176424382291bcd121e2ec84f904e2193c231853f1096300402f800d090e09246e6479b8f76242a3adc6e314021aec2ed84d28e7724bc4b089490daa0ae439d4277879e10e400186e30dba09dc11985cf186e0cac69946638dba0d14138832b0eb6193c4198bed192a343c00688dd191a205a13bc2330872000c1e78a010dc61b7413885c30cc628bc3c882f910660d145f68c950e36003440b8a9d0f8e1fcc3d582b716dd08ce1e7843900061b8c36e8a010eca08cc2fb842d024613dc34d885b037210e400183cf0dc61d941198a010dba17dc21681230d362a94168827682471b8c36e86bb179a048a34dc4f70bb2216c12586bc879f000c1e785b719e9172e423831f10b5129e2df857505a211942318d850356129c5c58583019a213a1e7c003079e171467a43cf8f46000c1e7895d13a2261c4e1892b128a170c4b982fb0b950f3e22e8003079e170c67a43cf8872000c2e786ef079e1e6c276851d0d750f3e00184390b9e1bbc3d1869b1b420f3c62184d512aa25444ac8adf072e144c4298bae8feb253c4be8d3f12690f3e6d08c4312aa254c4a883cf12b1048e6a281228fe3266c64b89b88f47000c21c8cf50ecb1bbc53985d9166d1d8659a86be8eb71b7436c85f90f451cf64c589c7160e25da313c40f0c4d1cee4c587bb1225050e2df82d10aea050c2c1846508c606ac6c2470d933a233467e429b8b7e15d4168814308ca118c2c1829b035600e452840a38146225236fc37512f91ad633789e48cb30d14285871b14a110e632c843913c51aa61688c95154634346f4818701ce09da0ccc00d0331196621c8e048c5b063c5ab45d3938e1b144ce898b1ad225dc4668a188873000c6098a7b087229ba2e8c923127a172e15c8b6e8b2b12cc57344cb95920b44259846508c6132c13b451f86ea0a7c14e80af031e2bb2265c8b9091b061c01d44398006304c53d8d5287d7273c34f89d4879f144c50c431f8c320c7a114c1cb1c0e08a459740c98bb213143068df88007032400189e085cb11bc11fc0bd00c90896353892c843f25644a989370d5e240a108c42d07d5080e0d88da6836b1b9c2768d750c5a11943ee86dd088206d42fb40c9800603240cf41b5885a134a0cfc96102a71a9c4ec41499376262c4a486af122504a61a186e08193080c001801d01921734302812909da07a2094c203000603242e68605003a15d42c1865f10f617a41f185e50ca2281c30085d307fa115c22e84d1098a0ecc66286bb0ba2092436981b500da003c09f8b42824f32dc593873e8193080c06485750c0a147c2c18595031e06c40d2867f10062b142328795164e1f62064c203000600742e580c90dce13b41e78d750c9e19440a984d30bb607a2064c01d019219443278203024e08cc369845d059a08440944127803a080c064864f0ca21174093846508c60476327811d0a7e176c26981190272360c36986be823b194432786bb0d821b4c5df8c1d0e3600e4716811c824f115c33f8803158a119423184d50bb213e4262860d0bd237e404a823f0f2a01f43b88c9b196e2c9c33f880314fa004421c87c70f0200b424640c9803a080c22b80030b96118c23286d90dc21b7c093812d0a7e0e9c0d180c8825b132c0c941278dbe0cac3558343068a087c2f6853f0c1a1ad46db867f10062b0c232845d08c607742eb86c50d52049c15b812900920af44a187d90ade072c6b541278cfe200c5628841024e203438c873b14fa2b0c2328463025a05244a1894112761f6458f8c2f030208bc3938761033d052617d835314a605a40578149022a134432c82e4843f1b042f28601043e08fc11246df8bb21314440419f9286067c2b7448d891a205a36ac2fb12911aa65628a7d1586256c42288cb12b2254c49b86a9057a30bc55a8c6f0e1919b616780f08c5b0214041865a8c07004470646018c9e2ffa2fac6a10e7d177e2fb8b9c8ba312ec598451f835e31a224ec3e511010ef61f2889c84bf2fb41a28e0c8423384c0738c1c8407000c717410180d2103c0914003803a000c08082110ba2279c12f8a6d093a080a12fc01d0a3e084608080030b72007410885330a4629b4323825f0c1e1b943a987910bb213dc12283bc89bb03fc36d42118202007412f8a2f0421097e08089bc842308446da83450bdd08461a18db48203000c00e84dd0bbe143c29985350a5e19fc400876d0202097c10841018b7217f424e891b0201097e00e85d10cd2097a2e8c60f0ba1177e2ef84dc8ba31b943ad44dd800616e400e84dd0a1e14cc29a852f0a4617d430786e50ea61e442ec84f7048a113433f867710021db42e845f5803a137429785350a66143c33f88010eda077c24080d909ea0d0c5f68c950b1d17463238b9f001a022c007801118d913d615a805f03a6358226ec0030aea007426e860f0ea61e442ec84e58492160a26ec01d09ba36d20a9c153026a34a226ec01d0006137422e85b90cfe20245138345068613a436c8b9f001a022c00780110c52139226ec0030aea19a43328c1305ff35442f280950b05000e00e82ff025e000a239c5d90c2e2832001c003003a0bfc2398a6d0506) (ReplayFast.packedGroup 6 0xc3a000c6610002148c112844d12b9089633080010a4608944aa8967050e21ac27686f10d761afc1268321027e113c4a889610bda254c21085ff12b6214c3b3444f8de21c444b042258cc2000429185210a1e1a5437884ed0d761afc12682f9050e2efc190813f044a262c39d844f0ace12cc4ce86a512fa23e42e8473b8de212bc2f686a51af618144e68add126a172434842258de213b41124711895e347a34ac6610002148c28d45d19612246228dc6a1192513c6584890c8893086446e82790ae50006330800112ba1124226c6a513ad112629a8533011627441cac34302a50bfe58d8918849f0034008839482a71ba412740018002054c4b041f585aa07d20a9c00102ee1984000898b115a143c299853502a6267422482d7013611343718c350aea27cc5d786290d4e1b6c4ec860505fd11362b98343199213c2224c9e30dc630dc1194263801a004400787f28467271c4bb837515c2286413187c082a71984456800113c611243718233050e1cec26a86bb0c0a054a224c6e304660a1c4e3892f0e761f8456e4395801e205a119c2d5032e12e434a41978b922b02000c661115a143c000895512ca254c377842112b6065c1198903186e37cc4a887c106ea2864131cac3186108ce4ac89530dde1c4426a822595be35ea0cbc9650a6614d4335873e8003198446488ad050e000462185c5032e324c3778c34832f0a1c0cb81e198861bbc5654197846626fa000c661119222b429985350dd200042db84210d260b5c47a40018cc222b437485350a66232428782870002235413187bb032e265c4b582fb0ba1065e28788ad119214cc29a86e904c60bec11288a3136a065c4b8885d11c624a432c87c10f8a1f241cb82b914fa2b143a88a270e320a340958b7d0b2231d4590825303c20e5439742258dd2089426a84f709f2176450c844d0d5a247c3c8888d048a1dec33b8a270a35098e4d08573139625ec323837515c21b6c3e0826304d2304c5618b790891000637485350a66143c47a86e905f61e0c3cd84b9172a1a542e282b700021df40cb890d0f822b14584477d921e1df447ccbb30ee91e0e4ca8b9f120e0c3c19587828f371ba42e18693056e00041da88f90efa26d4486871109aa1a9c56f89c48efb0bec48787750efa1db454387d708fe387c1cd822509aa1e6c61780b4844b1aec56f85ed15ba0892487c2fb1612223447f48f98dd22b2a47ac9bf122e15cc17d87830c8e2e0a464c8ad131e232437782871596310a464c8c9084316dc21048c992fe143c4c288c911aa25a41cb87bb124223c64468ae30ee91eee37785c50f7523562e184b51729232637782fb1306241415d8175159624843da888d0bda1df435d87d717bd22b64568e049173328404448ad8d42229645885330a6a1ba469c873e906b12c42258bf88cc3048c4b186a10246279c4f0812312c619846dd401f803e20d218ec6ab06390db60b2836c91131bcc5398857166d128615d84a082db30e40b648359872295a18ec46906391ff66338e1a8f070aec563472580ce1c921b6c08306d91d6e0358a7e8cb3136c456450984e21962245c0170a1104365ec810c8627194418944898a4635d2055c48b01550d861b084888083093402046b9865e05bc6c84673811e02441ac46638c0a15fa059c51502de1532032c0b7185e2ad40ca8065016518ce19986330d9d198609180ff8dca03fc43746218bfa156a1a7c6e1055e191c322834e827318142be87fd0afd048e091813919e91856302865f0afd17de2318038871711942318229091a06943c1422988c62902100c1b30afd04e6091862100061bbc3b2813915be1354276838b16da2b2c61a8228827318843b286ef040213b43ee86bb177e1ab409f81390ac6110c3df42018c42000c210845d0401108637788888403048c31086ef000630d410084f90bb21ab435e82450ce62ff43308465010609c413780f105690e2e27b84f90bb21ab435e8245042319ec5fe844c84031bbc35d86bf0d5a185423181390d261a441c584d30f7e12e45538429084208041ea41238c42000c371869305a2188450086e30dba09c40018c35068a048c331864f09da1f7400684410eb5048e31086e30dba28041a28a3900061a4c5b18c350d2220d422e81b50bee12e421383d50246211c18f82110d7213ea091ca01085a23d409148358c42280437186dd04e2105c27488349047208c39f489d86ea2542444c31f0c1e13ea442c4030af906e60d881b8910306ac524487d81761edc3bc89ed18960a4a439c4b319b521862b188c909a5217e2fe857d0afe21066e08cd4906b0d1464a8bed0e7e0034411c6a70ff1203e5ca86e9100f30d425c47fd9b821f9e70880950bd11eee16f86928f5712d405646638cc61b623d1c2df11090afe4a2892b121e25cc004c2bf00111d760c78cec8c431d7431089e28873117421c475d9c0a18862438a7b182514761a28b9e89cb09240364487916236c221cc46508c622e4246875c826f029409b80d4879f288c14f42779aa6259a119c9eb179636b2114cc431b421f9c4aa895312b2240c289871083d3103c203867a823b32946f7400388ae10e400183cf023a16dc0f482118dc60c7c42386dd14021aec2318605109e08442fb8139190907a6001811d079e10e437188470aea176435c84e4823b000c21c83cf0dc6)) (q (ReplayFast.packedGroup 6 0x18842c980b10ae6036421d438b83ea1a741c54399800a209401f867d02a60dde21089e5119a1a8c367837713b10e2e04d897a83eb026c4be414b8732162a08ec91303e61ba427482e111b9001601f814b000a25244a784210d3a2532002c1f50fd6018c01f80051376249c2db8421057226fc185811d013629a208ec87d12150016031814b0f4e00fc002838b07f61e9c08e438b8f6e1aac6e483691932236406dc5b719ad001603187a719ee1edc556814b03ea1fac3a7803f0ad20e2c1e08421122634940a488cd125e2c6c06d8ae110ce318426b800487831edc4f18e090b6e0da466b8d48829719f40a9831f0cfa054c01f829303ea1fac031814b08920f044dd85b70dd230d2224c9e311aa38da1e0c7a70f6e37241b483c1067a026c16b82af13e6286a1e0c5b70dd213a42c0857d18a221ec3098d5902360bda0a5c67d02a600fc14981f50f6e018c556814b1376242c4df85b70781052e149874f0296278c48b81f30dd21abc27480d90ae60cf421dc11f03b5052e3f587b709b22acc6e48ca1122622fc47f83690b6e07cc3748c6119ae13a448888dd17e6052c40d41f583ea00fa1fdc421119a2b8404d8976823b026c08e43c186160aec43e438b95661a7448c431f929207cc37484e9196e0b8629a82df86821b72031c03f0cfa018c0a941f58b7e07d416f87a307150a4e3718233908e0c7c5814063931610844c780630d3a26420f6c46504ed018e0f986e909d20b8412785350db900fe01f8949007e271c01f80631339065e0b7855081631abc39b848080c708cc0588063007e19f40a989d1119a065c497819b03da2b845998a4683db0ae44dd88cd0cb223bc43489e513a21aac149878d0faa209435189d906ee1b3c0f687a918ae0fd41fd835483db066c15c8b810f6a1f6c3f187e5060e1db4543876f0efe11fc6178b730b121c1c59f81ec86ef0cac1a584630c162bdc6c34293857223bc43487b70ed21de43d38c2f00c2325c05d80d914d6244c38f82d7008a0ac40de81ec832f00fc05882331376233432c89d111de21a44f281dd032e1e343ea88250d46276414989f312ee11fc1ba843b0f821f145618a7d0ea215b452389ed077208dc63f4293807e02c446689d113ca18cc45788691376018c33e8153076a0a4c3678631015a244c0ba8c07199a0c1c0b642938b920cac16a869716be0d2c15784b50bb20f8c6aa846501e1065e0ee88ef10d21e9c5708977032e17243d58912846700fc4c540b1807e271c01f894900c619f40a986e307c204cc2f6803f137602c44ce41978f6e1d3c3bc84a08163262c05887d5032d00ce01a803100662eb20cbc6e313a227641bb84d50d7e0be41198197125e0ae40cd8b810fca1dfc1498c370176244a119c6e3046625dc28787670c5228021bbcb07089224bc5c087db0fc61f94525876d150e1dfc651892f11de22bc43483c106ee29645f98a6b13e21ebc0b78515087a152a224c1970e7902c637187b719461de43ef8b81125e11cc26a86bf05f22e0449788ef115e15b40448375016211244bb447396361cf4224c69912250f861f086ba80c700fc4a4803f11b200fc4f1803f00c6271a189c3130242285a0aac11f050a1a3a031c03f131619f40a9806313a102b625a85c90159018e4ce89bb1ad20c2c03188190d3e1ac44ec85ed07e6055422486030ca2358a224c11f08ca0a146be4155867e0d04301406391de22bc43487df0f6e1da43d387eb1b922acc6178ca319420dc41ba891312ee0b5c25a833d055e1a5c06c85c90902055449785150572018a189c65104420c4c1f385ea87e70f94327844885c30cfc1f9413d8a1a189a01fc67d02a600fc081c6ef08e6281201fc10305c204f4081867d02a600fc4f58be307ca18ec51f88fc889328fc6bf41db855e076c15a413d820604f4170c94d0d3a253a09ec1030cfa054c01f89eb17c6118c232813d102500fe081869d007d04f611187d105ee20ec08f8bc2807f275c4c889a31382273426c827912320b5c170897d072e0dd450f8b610fea1ecc3dc818f0b8a292c3a8813d077206f401f8208847f08fc14642e1896a3392081c67d02a607cc37484e90206143c29a82e1196e15cc006808b049e003c5cf87c71022286422488d504c5040e37481f30dba0d04081857284ef0f9c111807c82071ba40f986dd14f635641a0800d0022040a0f0c1e1126e048c29184dd04ed078626181e089bb1bc4265c2d10b2a10e2261c4c30d4a048c29189e489871bd456584ca83c3048c2918c9c82a7054c4b181e11b7510fe302865f0ac218520f0c153087e252c0f089e7082a2782226c4c30bb21acc70744158dca29cc2ec87610ea507860a98dce82ef105400f4153887e054c4ae844d128a048c299853501160b441a18cc916c9054e091843f02a624dc4b08765114a25920a9c43f0ace07840a9817683c3054c09185330a6a078426e86e3127a2e7c28d83430e05137628786e31292172c26e851b8b960b44552843889bb065c119439585b62f920f0c1230a6a14cc350894d09ba15ca0a9c1530a361d940f04153824614d42998153072a1c6c02f8a5082a732dc41981528acf10fc49d85670ba21d944c545d19162263a2b3c1230a6a14cc12784dd85a20d0c6648d60889f0b4c5f4443f8002258c3308dbb0d42279c4f08a6d0c8e1b9426e4225887e) (ReplayFast.packedGroup 6 0xa6417b42078106021c135850b05ee0bbc37c82068533119410e827788c601fa055c0390b6e001437a85950532128c42f80ab000a00e437a82990b2a16dc50781db04ee021c2218679085a218427785790c2619ec121856a84ef001401c8a0f03b616dc37a82990946217c2ca81f706721f44008800d0ff21a8c56b41f788ca078607884f48073001433e8039000300040f040398072352401c81f7000a1bc42ca82768703311c15fc2bf138509de00280ab8a4a14842318465015613d43e88380807300140fb85250a42119423184cd007107de00283771a9200141bb82771316278c23184650032088c1ca81f707ca22f42f585ed0c521a741ccc9d7134625f43b389cc872b119400c8005050a2f5c08d84d1117a04cc68682d1039610e42e7887284ef09dc002838b86ee35221c0c7f90d461ffa13bc00504ee13bc2bc86090a9d09de232846304ee046c2688609117909de231846504ee134c1f2803980721f4400c4039850a00e47184277800a0ddc0edc11f01060cec0ed82f71a32119417880e70af2118c6a7807d04ee062c1828d0d00d20ca21bbc6f109da1f741f0831b1606102451b85630aba319c259817c86d70cf436e435d90ca22ac475873084fb217445188e30e61073e13e81cf04150c7e33d867104ca0a02181c98f122e25344e58933001225ea14dc3d907ae1014228429985aa2bba145c6c108222c0a126c57d0d820e04581422d89f217644278bf483ef0ce419d860283eb09240dd41b7849606ea099c24d065103a6074885080c704cc1f0400588ba0012015c03900760ac2002c67d02a600ac00281f71339001601589a3000a00fe351899a800b00ac002899d0cfa054c1818062805700ac33e8153007e07cc37484e901470b840c2403f800a00ac3b281b71a9100ae002867d02a600ac0db803f014602b60fa89e281470c5c37186bd0d7e2f342ec869b04823054375402b836e352401580050cfa054c18b81b709820b4414e81a70312061c2ec883715520bd45288af308060cac3e884cd01b2102421a838f09061f143d38a27104a27946e8822d0b162662015c03f000a19f40a980a30df602b41688a9d112a2a94610802b14420a6417a40ad8df60a2a051c465000a06dc01f80ad014508b66e886ce81470b4454e8463014502b633e8153062e0b6c65a829f035a176414d849915e6100c09b84090cfa054c08f84631ac2133405683ca836f19f40a98005036e08b4181c223063e309431d800f023e0bd41818a5e863f18f41108c24836f19f40a981b705e70c4c149c3f305261a3c0c242938626003c6ac815485170e544f285d313a106de01f867d02a6001411688d90446004c18b8aa916720bd408d853f0dd637640db422d800a018e232846306b900fe0028063007e16dc37484a2842b1844508409b80d2026a0a1c57f0b02103425e809b80ce188a01fc0050cfa054c031833d1546036416881e5037a050c01f821508ca08b423184390d52026c2998a1d0c520fac2c687ef0e6a1f2a0a1c2d102860a2a031c0050526018a14dca5f00da046c24c42938b6e0b44145c881045909e622383d4845b0b4410a84650bee2a72031c0630cfa054c002803f0df6128c2de870c80c719f40a98005007e018a10ac5bf05b6298a0f6ca5f15160a7c0d980cd00d9018e168846508c610e403185b70bfa220468a8d8480c71bec14d87c2807f00dc18b82d1094e220414e872d109e046c68b40378c0a1cb42c180370afd001633e8153007e00140f6806283ef07cc37484e905c22e7a0f6c29313420cf40f6869f133507b61898db902aa2e7a031c0051346018c34e89a0823b13241794063800a00fc210899c800b00fc33e8153000a018c14989d5023a1a7c4e7411d862604741a0808b0c9e0f9451f8b64823b0c4c6dc81550115018e4eb8d4108422742002c03f0cfa054c002862900c604744e089bb03e61ba451884e90a6a086208ec6290c5626ec4dc85fd0c42164c2f185e503da086206dc4e90ae5018e33e8153007e001408e862900c6036c50e85330a6a06140f9831303eb1a7c4ec418580be1c6c23a40db8c52278c0f986e9146213a429a857280c7018c33e8153007e001408e81850d3a253c4f288fb117613641c58819103a1edc3d387d71b922acc65084a501660da448c80db03ea277c1cb862f0e02120a0c2c67d02a600fc002811d0c52278c4f58d790bfa18842c985e30bca07b42b9411d8c52108414989e51ba2181408e85e30bca370410d82230ab1047630282930b7a198c2be838307922c0c3034005800a19f450581528163346411340058cfa054c058831f0cfa054c01f80b10526001440c87d500c604741cb81f709b2351c0598033188e1ce413c85110fd21fbc53e8a610e6a2ab465187a51b92328423783bb09060dac070828b0e8a1d2438387050e5208b40e1818483ef0ed410a89e2823b00fc05880630cfa054c0fb8279023a026c4bb82158b6e203a0fbc293067a278c37484e9042a1b72058c005104a00fc33e81530162253c289869d0d461b3c4a6894706561814232834b08c62bdc3ec40b1807e018c0028825103219f40a980b106ee07dc1c5c9eb09b2351c34f85ed13be23f452183e509a21f4414240b180c6001401f867d02a60e64412838b016227ac13c89188163144c34e86cf17c6278c48b832b0bfa)))) (q (q (q (ReplayFast.packedGroup 6 0x13a055c42f0866166204dc47f1339013e02780470002118c22e84cd013602ac041816505ee0a140c5865d1a7502ae007821d05ee044c13885b1075e306204dc45d08ca118c02780471ac220b4292838717e1017605882f6809f011c000813301ad011e000804f008e01741c5406385fe264202ec0ab1afd011e0278001008e16ac37a805d002e117434884af075e2a1202ec0010332011e22e810b002e000402385b1075e018c04d805d01061974558409b88ba042c00b8001008e16c41d780630026061c2d0810303ed011e08580630002011c04d805d0106047c32e82f50316166a04dc1870312166c08182ee808f0004027845d0216005c031826f075e12bc34b801306ee026c0238a5f062a0a5450a84eb088a01743fe877707b5011e00b826f075e004c07181f500ba020c02340e3839a231432e82651836040c0fe82068137013c257801700260ddc0008143013615fc2be81a901c60efc2bc813f0abd042e031810b0001018e0008d810fa205540f0404f8002018c2d581b70552013a0ddcc050f7e01a460141b78002018c0ccc5ab02fd013e031804f000216ac19d811281570f940dd4063836e06640318001015635240ddc64b147d06de02781990002018c0eb81230b6616942d880ab036e0bb417484c7031a1afc360868b049606ec4c589c70a3e25da0dbc4d309ee1764581821705e906666bf8063809e1f4400080630217118c232810a80c7118c232845d00fa018a0bfc46308ca00ea089c19900ee28e42cd410384e21972027c04f08ca00042d581030c82048c2cc83a903ae0202081c103000216ac0bf8afb0226003c31b811f1a320bc417b818b036e01a40a387be836f3434194417f88ca00042d58463007700ec01e859c815710b42148ab080c7118c0008d61007a1f340ea8dc5036d013e22e817f010e02140318001009e16c41d2807b084e02ac6bf8017147a2b6452a40ab82fe000402783a508ca118c145404f82fe02ac027413d83163432055c063095600040568bfb165204f2027c17f00c60004232822908c602041c4824d0c3a013c11d84230852104452f80aa809f018c000817f04521874231838908ca020411d842308521044269811b00da085c17780e303ae013a11dc23b00010936000817f08ca018c04082990852134c126831701572ce4055424d855216cc2cb824d0d7e1a2c15642a983ae048a14cc17f08ca0004145c23b0101093618c82eb104d08ee0eb8ab1179e0ab4216838c845311943258463107602020bfc17f08ca018c000823b027a08a42d8824d04de0e840858113098e363432e424d88ca05541b78011001e00f40ea422980c605fc11d813d08ca0934648800108c6042c11484c7146a1972126c465000205541b78011036d08ee0bf84650df6000411d824d0b621a4c13783a10216044c32e8e25072a0a6408d82ef052a038a137c59d0b3209bc32e424d9922114c0bf80630476187423284630002042c1c482290cba0e5414c8e2502361344177841109c908ee232800102aa118c0db85b103aa00f40f0c83b0c9a003a0eacbc91c3906de1d78e1d0c9a382a0bfc4ab03c2018c000846502fe06dc2d884630216044c32e82991c4a0bbc18c8aa90375044e2cd81d50316044c54d41b7800205fc23281e100c6114c23183af0712042c114865d072a0a6471284d105162aa40db42298b4238740c5811283ef075c5588bcf055a197416b8db283c3072400041db8d2e0f14105417f8696182c1f186c102fe134a0e4c2d517a106662ce850b0b31018e22e80010b4a018c091813383ae35fa031c00100c61bec0998c7b0331050e2d281430356042a0ccc4650b4a07dc3fb808302aa1972099c0010b4a201c5324063800216940318085010e048c09983a51622109c0cc8a55070635fc5818be0833307346bf413388ca118c24682288247166c218859c80c700042d28123033204cc01b806282671694255811d8392046c427857d02661b02031c0630c0a198c0ed86b710f604742f44199845a076c0e4811f0332370a0edc605198a15f4099c3831605048e00085a5024612ac0ed80370265076e23281c90236213c2bf857d049a0d7c246859c8393134c3df83ff110904ce3028663108215f2091c0010b4a122c2328463075e00ec2ce403985ba2912000c0050002148c091833d013d000622e80050cfa00040028039095e04cc37a8aba8333020c0438d61034a0722099c0050072066409988d8833300142ca86f111b105f6041808709e904ce25786f109da1afc18d8b03088a344a04dc09b026500e6002867d00720002055c2f105de046c0908a210dd500e605583390072001423280ab0106021c37a859503c102ae01c80050dea02ac26580048157001401c8a0f01560eec1e0839902fa199c37a859503b60c0c0cc842d10c2135434e89910fea27320bec0050072283c05583bb07820e640028a0f0dea16540ed819908860aa433b8281048a019c11d817c8553110c50781db0dea16541e48625055204cc0bec17d05ea131c6a142a997d6175400b800f07620aa21e4c7250f150f062908525159d0e6601c80050dea128c01c8005141e02ac1dd83c106061bd40ed8199088619e4314863b0d3a0e644c8419991ba1c8c0cc8263049e002465b43c18072001437a8594877700e400286f515950e666048398872b) (ReplayFast.packedGroup 6 0x6ec18a83b30312062c094856b03ca12ec17082b7059a1a0c02588031012159453e8a271c720c745cc846d06ea133a03bc11f06820bc202ec05d004e03fc4f0405d805a009c03b805d133a21bc517851c80ef27644378a2f068a32545f6800d0ff1017602e8027026228bc0cf802700ba04c45178085025e115c0168a1d067a18a4218842700ee252452788091016289c55e833d08ae1ce42c68977037a079415a80d902920b4c082810707b20f4c2ba85cc8263009c016813102ca21bc1a286a70e7d059612f83cc8263287419e886f0cb504be4e7812f05d501de18b8aa9155e046c09080771a0a062c11e8226825f04bc4e841138736044a02ec027176201740cf412d817211ba094c0e703c1047601a80310906225a089c51108fd042e01a803116ee225a078c00d0022003c411405d804e2ec422b802d143a0cf43298185023e2abc17b805d03162f3c073898b13c2252448980bb03c503761ba88591092063c06bc0af1acd01861ba8848805b115c030802d00010186013806108ba09944ce4061804e09940138217004e018401680870bbe04a204ec67f100629f45568131164208e411a8b2a813715ac0d7806c80c3009c04d8027042e01840cf4077855a19b415a406193c2018419f802719fe09ac5548629013a0c4c171802d04a2021c33f8803101220044068a7d144e1db45568cf701ae27440a588ef1376252428a85110b1a1ce465187290b1625dc3ac847d00ee045c050841d125d035e33f88010eda0cfc24080d902f9018604e833f062611ec016845704a2020c043867f100620244008ac314fa289c3b68aad19ee0374314850b04d62aa4578806101ae162c1c781e5056a0bdc0788d83020e04142e6829b13e5035e47389cf138617c406b40dd804e04a206bc9cf136e270c4a285150a22137c651873080c311ec14c83b500c10276013817b0137191c51640778b8208b408e402d968a009e22b85330a6a009c0b2800d001e00b400080d7003100b629a8533004e00b42b981850be900b601385330a6a01dc0458a6d001e059400687810ee200b410c852f173e115c127850f030a1cfc00c8415196e196452782bd05f6200c400880b101a1ae46bb8a7d158a1db43eb8719051e120423f80b707361c04070832d0e8a366c14a4077804e14d4299871b039a1b4436b8a66804f09fc03b84570002026c013865103b2166c3458b888137115c00086510a6a14cc297826d04d2044c06e85eb0b621e1a03bc52f013609fc18981df08ae14bc03b827f06260aa40a9409b84fe0894085807703a609fc09684570a1e0c4c29781530136267401a83430cfe202c3eb8e1f101a1c64400876d04a2120406c823b137627441cd809d04ee252436a8c751aee1c0213bc2b717d230b204ec09d04ed026e33f88010eda026a126c6050ac2198a0e9c27f08ae14bc03b850f0626054c33f88010eda255424080d90476118c4bc410b84fe0c4c297845700ee054c4c1898708ae143c128852f12fe0c4c4a9812d0cfe200c400880d02162b143b68719049904b62fc844d06861944297812d1bd6119423181d3074d09361cb896911a6213449d82bd05f62c9c1478c75031e32b424981950322261449085c10cc5042e400897f0a1e2b8a03bc52f04fe194429a8533021609340ec80770b35089632886e50449042e176852f133e09fc18989630ca214cc28781d906861684145838f1392042c4988deb11e2252a085c27f03b219442cd852f0a6a14cc2da810a85db19fc13f852f0ca2143c400876d01360e3c665428b9086324213fc28b04fe304a145c66b05150bae353895c85c3262434f898e858726344a989851276310449042a98a6a14cc287867f10021db424080d9068613d214cc67f10021db467c429598b61c1c0b6cd730a9101960328a5280c319fc40587d71c3e20043b68809144e200c5628a7d1586094419f898b115e21a44dd899d13b225244e389d10136328c617848114b20af426f89ef02da03640308913089e24ba030c19b00c211ac60b428b84fe067a085c10b1ac109fe19f84cd072909be0e88aa084cb191c094424d83b2121211dc3431c5108a61698049039d08764638cfb1185085e3288128840f012457c41fd86862fba0f1c9bb1292244c58a82c302ea202c55e81e301ed07de1fb83f10a9107d64a8873912a907ce0d98c6883c30b3c15741a9835215fa0edc84f00da1b04124857e813f09fc106824b0ce901de324809f07ce0ebc06e807704ce009c33485e4813f027c45a8269004d0736299853500f106de0b9835283331ba461f41878c7e28c20b2c5330a6a00420aac53315a9035e2d580d68287192c1de413d83a20b54099c52717a1027e32685ea80770004023803b010a14d41a0811f05c22f6c04f86e301560bc417b813d037502ae08f8341015500ee0238001007616ac37481f309d2035e31f8a9a8077011c00080d708ca00ea06bc33d179e075c5c381e5122a166a01dc047067a000401d80d70a6606145c4868b164900ee0238001007614cc0c286550f11042e00b800f075e195460c410385ba2242071c2db03b5035e2328001008e035c6bf80110031035e19f88768077011c000803b0162044c43b80108163194c1d485988157020c02e404f94420bd2023c0470002013c2d580ab01622bec007816502c62f3a058c0010332)) (q (ReplayFast.packedGroup 6 0x7618b801c80f335b42f1405f862e0b743778d2b007b00ec4d6402b862e0a7414f88991442034c00ecb131551006618b82db1672380414f80b10196034c3058d17024a020c0ae82271551004616880b0801f0c5c35e86bf14b6213c30d813b114206ac24c400d82ca00f400e808b0022003c006802b0c6e0062015c01d00f2022a00ec011001a003c3c9801d08ba2e7a00ec1530bde00ac39182c702aa2b5c34388010eda2024513801d15c21b1c39c401d801e0044006847b10c6205c015872302a617bc0aa8ad7058e1a1c4048a27107a1a943ca87930d3a204c35180a310161f5c4018a7d0f021dc438d805f04c6007410c80f10a26180c15a85ff149a1b0426a816d016900762c3815502a60034007801115ae1e4c00e86a50f2a1a74409802b0d46028c27686030bfe1bcc22586c306320c7a015c02b02c9041e08c81068057372c007800d0022006401582190022003c00686a5141e1e5201ec6a3014500ae0a985ef0cfe1a8c051800d001e00443c981690d92054c36281491b96203438c880b0fae18a401e805f0b42007430185ff00560adc16988dd02ea0d5c144855082d305240b4817a82fb0c5c0dc417b8e36017c5a386ce82930044007800d0a2605220b4c1530ed617ba08cc4e30231059e22b800082a7003c006801102a600620b2c15515ad054e431800f0022003401e81530b5607520aac0030f31054e0008798829332a45cf414385b604d209fc8db000623ea09ec2d1026b2d7409a8199027a27ac3528965007626c209ec13503321a74055896e82732aac38d413583322d7422b88ec809f1bbc50283170d7a1ab4450813b009d04c609885ab05a22202098c5ab09461bbc37488fc825f1a8c4d541279c0201b208cc6bf0c1a215a08ac1d1118104361ad8378820f1af435d831910ad04162d9813c820318b423840ff82c603c629e80030a8103ae207850681b7000c00e40c98e2e26c2061c1a303960822058c29f1516034c125806c815700ec4d9402d8c12160c0d981ab11ca1004036402793221b7c4e64003805a000c29180ab0cae00b405580030a4617e401386d90c72180a056c275018502ae00186e70dda00b41798e2e80bb16a468a402d80ba1aac609802d0006148c1b540a38022003400787f880bb017405580a3004e036c4f140a3815a01740018523014602c40da8d5701e102c6056805d030a000c29186dd09da12242168c8505d21f72051c0ad000613b402e852302aa028c00687dd0882134c51b87be815b000c29186dd09da05746a28a370609028e0aa805d014502ae00186e70dda278a02ec0030a4600b41a186dc805b000c37386ed0159009e29a88048007115c013802d00060004064864900ba3114055845700020e94058405d8006009c22b80010192061c02e803b005a2f6c055834507ca2fec08081428163115c00085a50162048c520846509190326001805d08ae00ec609409791421baa02ec02700061b8c36e834508ae000c00080270dc62b545d8802d0c05000e22e8002802f168c2cc4003804e115c00b805d0006054c32486d90192025c4f040c9802e017401384570006054c01680aa80cb29f4562823f08d9000e02e80170bae115c01680270006032432786d90dfe188404b860101d617b40ef80650d4236bc40a874080cb263c47b8871116e26fc4ea8965139601944a640eb87ca193c04285eb07be025423288a101d5019633f88010eda20245138803158a29f4561880b057a0bec032409787ca28ec24e88b5012e166a064c027005a005c001805d0096118c64a83450b1d012e3708d990db9000e00b804b000618143004003804e00b400b805d0096041432786e1082e115c07f8003019226740858027082e258433f880314fa2ab4400876d1012289c5628ac31016009c0168105082e175c4dd89d111de271c4a486d5057a01966518065164d03fe013802d002e017402581050c9e0f9437086d906562fec07f85eb0d66255449e820f190a0af434282fb022a37fa082c3e50c9e021424e85eb08ca176404a80eb85423212064c9530cfe203438c8803158a0cac49d82c3019203ac15e82fb18be063c169828f06a609d4102820d015e05a41558049096e043207fc457002e012c327802700ba0f9437086d90656021420b802d17f612742f5853f0d66238404a8465190a2ac41508ae5026a0e3c1d284b70cfe20043b6848301b2043469940eb930624ec66889048097012c00b8027082e2672025c017004e017422b802d0156000c07f804b0c0a04e42be838309f61b4c22b80ab087e000c331818f0192181409c857d070611941bf848d06d219fc5d0880309aa2b1466281db024e046409f83ab02ce0ab40d283ac8193254c2bb893a8097005c013802d082e097c00b8027005a02ac33f880310162af44048a27158a017407f8003020e118c1d9812f0c52105c22b87390b1a06f407582b5055a01f406c80e70976012c06483fd07c617842ed8325031a0f440c78b27020a24e2064c0c91aa9012e0fa821f0aca0b34025412f805a1c6c27a4107804e00b4055841713a10416262819281ff009c016841704be1b82055cbdb0c920d1403c405d802e00b4149401780ba005c1414077868a2fb4006802a802f0174609845700ba00b40138a1d067a18a436e86ff0cca18fc32281850156047c03b801705ee) (ReplayFast.packedGroup 6 0x33a44f2800513d61a84055803c81f705d416280fa826b04d44d141818bca17a421683e882870bbc19d83390019006e37a801a826b11744d9406780ce072202fc2d700bd04065618a7d020215c2074c5b515f9038e07480e2824b1b6c36c833f026504662c8825b0b1502d629b80b481530cec0a140158a6214b40064013802a056c00940158152056c00a40bd92c200f6002803c813b14640cb405f895a1a5a005c03d0016062a01ec965090e000c454400b8016017c4b3400b985613b40058119013a258a005c60512b6017c4b38c2b017a258c378813508ae00f405f890312a6000417c89370576002c44e8d22817b017c4b3809d824a254c05e8937057a027205ec88912c1027635589650d06200c53e8ac5017a2b0c42288cb0a8a255c00184ed1af6067c4ad8b93013a363c0ce8d5d182d027634188031586000c6bd8ac509da067c4ad8b9314fa2114465888b08de32045d0806506e20274504818100fd067e1268bd5198902f605e8b3c824b115c615402380461e5c21e40d3816e0a4202fc6e700be067a062cb5b01a501f6062807c818f031c03e4121824201f2053c0a700f9005600a81248027004c092405f8bf20d1402f419f8dba1b6c3288132830b116c22c807c82ff0a145db8a3e82f70f943e8416389aa32ba045c08b11b105560aa831909c61ef435d41558d7e140c425414781162794647803b1359050e051859e81ab050c2d986fb16a1025e04b8003007635ea058c9470d46253a01dc4570075025e004803880c7169461a4039981a26c2015c12f1365007629b881e801326b4002c0050012035422a8980800b002406a801d01aa255c00480d51302061406a80050b5617140bd8039135224fc4c9802b0eea1db461980b115c2143c53d404f9aae011c0a340398dde2d2200ec0971301002600480050dde34e400e8db5145e011a00ec0090dde34e40278039030a2a3c23480d5000a170c2d585c502f6143c09984b915920074031404f807206140048a8f08d200142e185ab0b8a05ec377804f00c60dac19e850f0db618a41c0403980121bbc0b1846901aa1bbc01c859502fe035437786bd177e055203bcc9500ed00e600484690071061606a80050b8625b201cc6ef14e62cdc16e8039151e035400285c51a722dac1408155080e19dc32281850a1204a20b1c36b05ae0cf4157816316e9002606a80050b8625b406a80090022063661589b2801303540bd89a70dde063462c80d5000a1714492893f001224220c6c0d5000a16ac2e2817b0dde269c4c98925135224fc1ba8009033624242b885950fb630a45d9401d857e11a457087c1158a06344a1895b121a0aec00e41998bfe17920c6ca1909aa2b7c05840d5800a16ac0b340978dde03543a64063812e24f2002c6ef00c6001450285ff031735ec00180b0830f355c0a38d39008d051e187813310dd018e377869305aa00140a38062830b003407886471461051e30b85ff0d5a04ec2ec8041144a02c2031c0050bfe05ec0a386ef0c2e1ef42ec84d50bda30d4097894f126a2734193806282ff17fc05841478dde128a058cb531355001637786bb0d7a051c34880b100da091433d8557042212a41e18155000a2a140bf40b18dde051c03584fd0a02101c18f80b117560c820bdc6ef0b6e183c0bd86930d761af40a3824500da102c203858503f20c7a0bdc60f0b6e1bbc33d86910d761af42ab81e9028e084403683c7049216120b4c5b9042903ae35f80eb0d79059649e893f0a26000c4a74161929e000c49f405d85b606c402e820d048e06c46a541558d76312435e402d819a09ca003c00f0c0a234452d8007028e00b20a9c61b040104ce2948132829310cc07841338a560032077c5af03a204cc15b82d502920ad406c89e90b3a166c1c780a301de362c4d14149814a07442d7859d0b360e746bd413383a216bc09941458c7618f400641358de2165208cc6f10d75038e230845f00f9035658186ef0a022812069c135020617245688ba503a230840b081ad068e36dc13880e30b3d02c601d84bf19b202c2065cac314fa22e205ac539001902c601d8acb1359020611182f480ff1194231807d80fa020403f800c814b07442d78d008147190c320800c812f241c491896b12fe00244cb408b800626b2041c2cf0601019e1a1834504de003202fc00d0a52195a023c345001900f635f84ff1095007614382fb051a00744878260805733cc492401d89e2261200cc31705ea1264033806b0482141c5794011862e004416880a7053d004602f86ef007a011c579805f062e0044427861901a602c46b3868d0af611e2008c011008e2bcc041801d00be2bcc22b801900561a2c57a401d80be1bbc415801d062e1a3434484a9053a02c402681891442182c11382670415020e18b8aa905ea0574168829f08ae27d2008c04715e60c5c0358010808f017c371801d062e1acc02383ef01061ef411e87128107025c0c4823d0106028c0a2808b053e1a2c1b1857c81470354036829f0746102c345857c80bf0c5c35f80a300be000c023c4f3008d028e18b86bd0d7e103c00780130116212c0368d17014a1d6a045c067028a0e8a02fc3170d7a1afc207800f07de09043de806d012e05140c483a2803b0c5c16e8d2b053a0a7c01d80cd018e007411e806d00be1af420786be8107020403f807d02a5))) (q (q (ReplayFast.packedGroup 6 0x260459b803109aa269c5b38909059e2dac33880330b8e2e5c5d0413b808e0cac00289af0dca255c15e82fb149e203438c835104ea04ec2ff86a7135503fe4378a2f008d03ae19e8143067a151409f833d0c8a052407f815f01d5050e36d86e5007104fe437803880130024454413d89c20af402d868307f20eda02fc05f066d04ee0fd8a2e82632bfc574412586820cfc00686450bfe28bc21585e705ce1af2075c36d0a860ad200ec01d176a003405a82de8063183c36d8c4f0b7600ca00cc31701d600c4450813b03120062007cb370006003c18b879101d62dac01888a105b22882004c6ab11da303437686390011048e3d4822f165504460bc80e7022100ee0028003007a00ec35280bc823b0b040cd8a8c821f0824121820a81e3308c07f80f102b2044204bc00518a5002609288ec800b26b404b80051362002437486390db61a8419e80bc821720ec0c2410586ce178a004c00911d9040e31c89ac808f0d0c02340fd905e253a07dc35701f308c406040f5828e2782079c9e90f0a275a071c1a7035a0b3c0728a9c81b726a4570896c81ab0c240db401180ce00d2000c01100020602065c0110002032a068c00117510196000801100c9031e0008c56818b00046c740898002004404440c380021282060c00102e1024e000801105c9024600080f4811f000462d408d80220004641407580220004659407380221c22038c011000227c2037c01100021cca033c00100221cba031c0110002071a02fc011000201d202ec0010e550166000805880ab0004393404d80021c1a01ac001164100ce33b8bc5050100c618b8d1b01d500be4b18c4d12a9006e05f812e8023004445980730215004603980110eda0472008c035111e006c3a58033114e00d444785b1005e00c444f804d110e040c168887f01f6220c03380d500220312026c04d11261d2c01a888f0066229c01886af19ba21fa026c74b0066229c01a888f0b6200bc0188b5b00be220c43f804d01f6227a026c035111e006e00d88ae806b01540398897005e00d4449804d00e2228a026c04d10fe00cc4538063115e001437488b70d3a22ea026c3b500e600cc45380f3009a01bc15b808d0b4a338c24b84b90dea0b1415d888300ba221a046c08d114501be0398897112600cc453808d114601bc4438131115d01be0178031017603e4037874a811b01cc44b8893005e00d4038c37500e20ee2043c2d301c500ce0198cbe80e7117444d40718f4201be3b68cf680ab115c44d405182ca2502000c8db08ae0154028800111e5015604388c300a20414479405381b22a52028c8ef00a2231c0298683101a1c6433982fb1196034447b8a0f11be01444638053010e230c048808d011e1a0c02a880b101a01cc55e871911ae0d5c1958a81117e03f405d845511a5014604388c3059a01bc02888df00a601c4048808f0126202c40687d70e3215441ab832b0106235c039c513027d01c6029868280df22fc04388c3059a014c046808f0d0a202c55e80fd015e0a7c0d88053827e014c46f808f012601bc09e88d680df021c46182c9117e0adc0714055811e024c091405380a60b2445f4053856e014415e88c680a3021c46180e30cfa01540288053096201bc2da80db11b501be02480c3018e0d8c1b283d680a7021c461814311c6014c53140558622068c0c24053810e230c2d480c10cfd014604388c301c6235c039807100de01540288053040609f40a1810f0e15050e46988cf0cfe0dd40cb410f835a068c258804904f6043c03680d901ca11141bd83d3071e2dda09ec51302472b342a84087810e23cc163813f11de048c04388f314ba021c479813d118e06c4046808711e6321c0c7808f053a0a8c16780af028504f60ee808f01260a1c09e88091016203454f87d70e32087430781530de61e7a0a9c13f0d4a232c11988da827b32ac043c08702ce236a068c30b0ce5000600088da810f04f44798087031e0342091c69d11ed034633f8809153e0b1c643408781a2021c47b805300e60154038805100de1a7c1ae40878246231c09e88f311de0b04029807300aa01c4028806f19a609f40cd8086827b034404b4123827a048c47941438d062afc45f413d858e04f4057808d011e19fc405880d157a1c6407e88bf16fe0be4339413d827a22fc16581b1054504f61638683101a1c6433982f9059e0a92068c8ef03560344091c13d11dd0346477812301a231ac47140d1918e06bc47b80d11a0206f40a1830b153e1e3c15c86728287066c048808d03d5048e0ee887b031e06bc47b88c701a20244046808f06160ae41ac878d0ed21a840f388cb037a166c091859d02860e7437b40878d0220a464340378cc600dc0a986050afa1f9c04383ff1b821ef40c94037806e197a0d7c8ef000a06ae47982c701a20244046868110122a7c0f781bd1a01034606881af0355034606888f3035f16ac47740d180a60154037807100e601440d7827d03ba1a044048a9f043a321c0c781b101a20a8a0d8c2f90d022adc33940d1815e023404786851006202c53e8abd01fa22fc06888d31912233c2d688ee835f168c47741ab858e23ca0cfcd9f0a99030641880c0832f20243a88ca6830319fc4018a7d19422e846518d30819f11ac1474095819e1aea043c6630c0a1f9c2be836107060dfc0438095030102ae19d800c807b) (ReplayFast.packedGroup 6 0x2b0c15e828d170a15ba00dc005135e003c49f813f10062b140238a7d0012269400d8c2f0249011e15e8d648037006c4b68009134a00144d7800f127e0af400f813f10062b1440587d7101a1c6400989b3003a1a8c55e88010eda29f442a80c7006a017402c8d5b0ee61ec43e789250096020c4848077008e0cd41a48067010e2f044c9408382ea030c273819e808f00244d28005135e003c49f82bd027e200c562880b0fae203438c80131366007442a803512da01dc0238023013a019a023c0131366003c49f813f10021db453b8009134a145c36784a50c62011c4c94077802600ac4d9800f127e04fc4008a770012029404389a9185218ca025c9250b8e003c49f813f101a1c644018ac5000a26bc15e8009134a0a3412a818f02ea2424024804b015a0d42025c009134a05d4484816f002600ac4d9800f127e04fc4048a27066602940438067135220f44c9401d8612035414786cb19d5006e00989b30d46007c007893f027e200c53e8ac3000a26bc00489a510aa049400ccca3185e2c6442c8237018d004e00489a50066255c4d6801f13621b9400e80ed01d5003e4d6800f0026007c4d880090dca02fc59b80190315003e00289af001226940098981003e26c40c6802b1366006c37e85ff15e613540078317053e0adc341880314fa11b4406871910161f5c5858c33050e215416682cf124a24240ba80b916ce154c36583f119de03e41a9400f800a00240098981003e26c4057800f13660634015801b0dfa17fc57984d5028611ba007c0af0096135400289af00122694009801f136203140078909059205d43a3880b157a03dc06c807701060ac424d8a9c80ef0b34544807703960d9c0534083852e042a007c01f1362004c0074077951207f4157833d00ee062c3278b68809700144d780131042260200fc6ab11da303408180831152026449f86ab11da303400289af0012269400f83410096143c5b3813a81071aac00480c8803f007c0924023809a2f9a00fc023003e0032011c8a90d5623b46068221067e187a00fc005135e00244d280830d06200c53e846d10161f5c400876d152e2c2c05a89a90d5623b4454841301b6264c50e850f0a922b840fb8867003e0c3401140db8d5623b44548537143902d635580c511d9026600486ab019204bc00289af01061a0c4018a971a8e17b409380b512da20043b686ab11da22a434e809901b62872097c6ab11da040c60640b58d5623b4454833d000a26bc00480830d06200c54b8d470bda049c35588ed181a04bc4c980b5009504be6068005135e00244d280830d06200c54b8d47076a0c2c5488237158a0a3c40587d710021db435588ed0096143c2a4847f07ea05da093cc0d1ac622a2014c2bd005206540c18ab519d6305c1fc80c6824b004c4c0402d90b600b409340c980260322007c00f135900c60b7809306a5003e00486e5001e03fc28780308217042c35f4115943e067c022834d03e1004e0098184820f31c404440ed8c721b9409286da81b7161c1da850f016a036c4c94099813226ca04bc4d50f7a00044c04013802600e400989ab012e1a8c4d94097812e26b204cc0c51351025e372874d02620452009c097002600cc19e8956812f23b40c6822300260024002815506761bf40a28198802703b400981030dc1004e4768097025e041c4d980991352202451389ad0bfe1794352862912ae16340098daa825f041c111818c820f041c085c6e51359041e0aa812e81db041c4d680090c7203b2083c83b025d03b622a853a81330314076832b000a26bc00489b301321a0c4008a770eda2c74663847f0d9e0e3c3148ab0813300144d78009056e075c1588b1d198e0262076cbcf03ae036415682b7000a26bc0048b1d198e20e2062c0c50a1e03b44c98005135e051c4d880830d0620043b68b8f018a143c0768993028e042c49f813d020e255c19e8132827b001400489b1135e020c341880b0fae20043b68803152e29f44d28855130203246518ab3027a12046408d47092a02cc07082370e8600d2085c10712ae0cf400289af0012031407681471362020c34188010eda264c28789a5021603242408b6701b20784484410b820e255c19e814f13561924085414f828e1a7c4d84107820e051e0a389ad0dca2a620a3c0c50a1e0cf401889ac818b03144ab89ad1762041e35089b0818b287431f89ac8127053c0a8848080cb2b146378a7d15862e4c08380c508de024c0328b2b060e031a062c46b02d60312083cba10ae2067406240098012041c4d9803312ae26b4376836a820f1a7435289571362283c4d64009935a00240834133979e0612083c9b1020e26cc4d686a5028d041e4d686ed0266041c69b4149859e2abc09b8d66828f283c4ab4107820e26cc0998647135904be0198956820f30ac4748147020e04ba0a3c6d111da1bcc4d641438e1e025a041c005135e1aac0a182b70cfe20043b682c90d4224244ab89ad11da0cf41a78083055e143c5c78992828700144d782bd127d04ee094890880270bbc17b831b002500ce171818d135a0b8c09d850f006504ee09d89ac827f001452789ae82771a8407f89b0822b255c35089b10066143c07f818c808f04544d4403392ae1a844d886a5136600c637280310db618e40c54031800a26bc3728187134a03fc02386d7084a04ec49f848f14e6)) (q (ReplayFast.packedGroup 6 0x62c07780d1126a07fc0218051129d010e4018a7d185e202c3eb8809153e328c08e819b00b2015405d8c1715221ec4390804280a326444e6809501ba0cec19c897d014616b403d404388d6045201fc8090ea2200c53e8375143e38842a38042803305d407d8466801b19fc3e9802b0016200453b803f001a006c05580190d46273c319886510161f5c638876d10062b1453e8ac30d56266c3f88113185e01444a38047018e0d7406f810680a3006c005803f001a200c4008a7710161f5c00c80ab03161a8c4e786330eda1fc44cd8a7d185e036463886a5101a1c644048a2700a21b3c2c6832b037a026c16782b280a30a1c4e7804b0d561b2405482b7058e01445b8809d02ad02a6089886502460d74060803080331a8c4dc400d8fa619fc04180b5005600fc005880b0fae31c4400876d10062b1453e8ac300961aac55686a31336062c3f8847f01b230bc1c7800d128e00640238975018e16b46ad892d03a202a4591400d900629f401f86a3185e20043b6800b00361fc406c818b10161f5c638880d0e322b0c02586ab15a2025418b892d06560ce419d82c70192003458c856f12ea063c55582a7053902d600d80ab8d46262204ac31701cd00fe015803e812717c405a403f8106144c01f408380162dea032cd5b0389007653a8ac514fa2b0c28b8b930032007455a804d018e1e74086856c8097002c4f286b500961a944b08095000201f4581884a80bf024c02f825d0105002e0058065015502d626f80348157002c507818a80ef006c2d340658de601dc56f400b93ca019400540859776014a032c065016a19ba032c9e500ca002a035c53f017a01ac0c9406581ea1ad42eb854500361aac434898b138e02144a482bd0d06019440140858d6a0c5c03b80ab01720e7c2ee8084817302ac30680b881d3021c48c40e795522e9451081490539002e352800a817b14fc05e40b981ce017458180b900d9039e51f8052816b181405a80c500ba2c0a06bc1b301ad039660f82b48107096401d401f803e020c0a240db93820cc44ac4085810a0bd2068c2c71269032643287a9018d007e0428105107e007a062ca4300a502f62f1805d00d902e604280818102014a05ac0770d8101060208004815f1a94004402582b60ad200bc5a30146009400b878900f60d7c1d48b90815b0b3c0f640ab80ee2bca053c15d0071027e000806c80831a8c020409d80fa00b204dc31715522abc09b829f05460b34510409989b604b204bc353002305cc0b780108117094c5dc400189f20002042c11b0001020e08f800080ff1314000407d89ee000203bc4ed000101761f1800080a701fc000402180420342016c2cf005901465aa8040809f29c402e4033857a00ca01cc4d3000100ce61682b705922404029893d009e00e40288939009200cc2da8a9500ee073c09c405180a6014449e4053859224040438c2c802b0054000405188f601441ee894513f630b415b876d00a61202027c47b00a230b40e88393009e0f7449c404f985a07441648901006700cc4a44039857a0b2448080e7056e21e415982bd067603f2019cc2d0b8e08a402482b70072020c0198111089620d43798cb7086210bc3388c4f013e15742ff871480670adc61680390106013c19180490b8e25040438165127a03f403e867f1002202c3b687d70d46251c2ff808b1276025c01983db010a18ec1be8cdf0722039204bc437088e0d545818490811711a423f8001071e118c2b2407d80fa022a027c5c704520124027808701e203fa041c1610106022e35189468107127c49e84b100a230b42e38229056e20bc33f880100021db424080d90bfe156c006833b055d01f62ff80490b8e198c66b8169034a0dfc581809b01ca1b0403e8141021100e600983230d3a00e203bc1d101d2043c6db8bd08073253415e8038807700ec079402f807600ba02ec03b10d9012e01d86fc808300ec4ed40398076279a019c5c7040d000e01980390006352201ec63500c61fea019c0010006121c01984630242088c01e85eb02f6187a01ec003090e00cc08f8145011500ce0198003090e01fc51f817b050900ce001848700660f942f085db05ee354405540338006121c01984d300fe088c2f48041010100ce001848702fe01fa015c45d0001004e0018012803f0484000401b88ae0002007c3690821002605e8962800b00f44f44001802600ac00f89b1001e24fc09f8803158a00144d780090066255c15e8001134e181400d86fd195e296c17c8b03051a102c0c78cc08037004c0158005135e003c49f803312ae00044d3801b0446007c4d8813f10062b1415e804b05f22c0c1468169030a063c3318cc10816370445a8b008097004c015800f127e00cc4ab8001134e006c10d801f1362181409f880314fa296c66284d50f7a260423b846d10f60da42dd857c8037007c4d8801300561814007893f027e200c5628005135e0af400485e90bca10b41b08cc10afa063c14682f914b6199437e40018012269400289af001e24fc00f89b1027e200c5628013005600cc4ab8855008e006c37e804b032a01740008155130100060ca816300010176002801300121bf4015801f136200cc4ab860d09c61afc00289af001e24fc00f89b1027e200c56280470012269442a8096809700144d7801300121bf4007893f003e26c409f8803158a) (q (ReplayFast.packedGroup 6 0x162ff8007006e16e445a805d1b82064c0f9809e80030004002804b001a007c05740018096003400f85d70016006c355800f10ea26444e089cd12ce19fc4018ac314fa2b140008033129e011c63782fb051e02dc0448c2f018d0006005800f1382006c4c8800d139a19fc40587d71012289c025801f12ce01044eb801d002e0cac197832d000231c400a84d50072010c2a484190b15005601080230c5218f401d80151bd9008e2ff80448003007c4b3832d065e273433f880b0fae202451388031586275c2eb86ab0a1e008426a800100fa01b411580230b16106c048806700861d7c3d6805702e617ec58c819e8047107c01e40218bfe01140118629037a00ea00ec00f0096003433f80d10592015448c850f00a200b200bc0bf1322273433f880d0e32202c3eb880314fa2b0c00f8967007e048c00b801d09aa1adc59d8919059e0f3a00ec9cd10ea17fc2eb86ab03260fb402e80c70ada0da42828026802f273433f880d0e32275c091801f12ce00fc1438809144e200c53e88750bfe175c355850f003a00ec2c581bd0836008c00b80430382070c01040238bfe064c012804500ba029c0a2401d817e19fc40687190c520414022800100fa1adc036801d04ae0d5c0ba8919059e038c14e401d883e00d400bc5150269003e025800d003e175c005801b0d56005c19880db1bc20ccc4228953001e00cc49b8683005e200c405880d12ba2b0c53e8ac50fae1c64651801d0d922e4c0238785009a031c0148022803b144c366801c801f007c19889530bfe012433f880310021db402782b7058e0b2448e8903005a00ac03e805d070a37cc0808447001d013e198801f0092257433f8809144e0cd4199832b0bfe016436487850b1606f401c8025008a18f400a8dea807319fc40587d718e2135438e8042804b17fc0c9804500ba051401280388087000403e814d0069005e025800d003e17fc2eb800b0086020c02780330d4a19fc406871910062b1456186ab12b624dc422812301aa2e4c00b404f80a6010c041804b001a002c02782c705921a9400f85ff123a240c33f802d100201740288a770a1e01e2027c01f0d561a0c352805a806b019c34188031586013c5c9803480b7203438c880b0fae200453b880315860a1c4ad884502462e4c02c86330d9e31c431880c1012d0166015838480a7012c006801f001601640198b0d005f007c31b80410056014c1c2802f071e2ac202cc04b001a007c0248b0c80a3017403e85ff008a00e40a2815d025101262ff86370bc601fc022c19300d201aa021c04b001a007c03b40418bfe18dc05285e31886017403f8192803f17fc00f804100ba0312020cb03010100866178020807f05cc17e8352804300840638b2a80471d8c0324017818e15b40658cf1019d003600680408023135c0b6400d831600ac171800b002226e400d898913be2194025800d0c1e266c00b8513139e00fc01989470d06313432c88031002202c406839b158a29dc3b687d70e3218cc018802300e224b43aa812b04261554046403f95e6135403e8b67015a244200bc60f002e334a008c02b03161a8c008803f13ae268c00589c110ea012c006860f008600cc4a7868310062024400880b101a29f45628a270eda1f5c38c8ca302260114011893517e600c4038812b011e01340fb805a806302cc6788030808b1a0c400876d0226200c5628a7d1946202451388750a2a008c49a8bf300e201bc390812b011e0134046805b161e0dcc0df8191008a2a4a021c04b0c1e05f457980d109aa000403e8b0b01ae01b201fc04b001a183c669818b002f2e6c2d1805303ae06a40c48a850b36005c1ce80e48047183c00cc5bb0109004600d8d9c801b010433f88031586006c0068991001627044e689df10ea012c01f80190066253c02c89d709be0044021893501d2202c55e8803158a29f405d8061018500464c88803158621d440587d718e2024c3a185f109be20043b68ac5134620e4570811312fa008c2a8816f02ea004402189190c5e24d407080490f0a171c169875d01a5006601f801b001a264400589c113be012c02a818b0d4e014409a89cd13ae200c53e8c2f050e202c3eb8c71101a1c64400876d1012289c56188750d56044c00c8919012a24d40ff8bf3006a03040188066803320043b689d7022627344018a7d185e202c3eb8c71101a1c6443a805f0031014600d800d03160144025405590021db4401801b1322273402582b701a20b2448c802d0056268c080847f06d2009c1c785c7009209e201fc80b157a200c5628a7d1586006c0068991001627044e689df10ea01644eb85f103161a9c03a80330162328c26f804d00861c7c49a803f0186246402a8087134501564018ac314fa328c049875709be17c402a8809144e203428a8063022e18bc08c8785029611f40e180a100e501d600589c10096006c03a80d10592025448c40759322273406e86a710062b0c4eb85f11012289c43a80751232025449a81ff17e604d4031c80b0fae20043b685150226018c03880110f62023c0cf4075850e200c5618991139a275c2f8880d0e3220245138a7d10ea1aac0ba8099005601ec060804d1346022c03a8466812b0c5c16c8b0516e20a74066807d034101ee406871910062b0c2f98b410add01664018ac3001a27344ef800b1382006c4c888750096) (ReplayFast.packedGroup 2 0x6004c006804b0016006c000801f000a003c62180070011003e2ff8018800f006c025800d0002007c002800b006600ac341880d0e32202c3eb88010eda29dc4018ac514fa17fc4b38959126e0e144aa802f0062257431989531946257442289551be6004408985b900e2198c026818f0fd9)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h45 h52 h56 h58 h59 h61 h64 h91 h105 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,Z994,(R u70 Z1940 70),Z2782⟩,⟨⟨(R u71 Z310 71),Z3944,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1210 u96 96),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z557,Z4016,Z557,Z557⟩,Z1486,Z2372,Z3317⟩,⟨⟨Z792,(R Z4114 u45 45),Z792,Z792⟩,Z1725,(R (R Z2591 u113 113) u122 122),Z3591⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3880,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1045,(R u71 Z1988 71),Z2802⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3964,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1319 u89 89) u122 122),Z2259,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z625,Z4037,Z625,Z625⟩,(R Z1528 u96 96),Z2410,Z3353⟩,⟨⟨Z872,Z4130,Z872,Z872⟩,Z1775,(R (R Z2646 u113 113) u123 123),Z3652⟩⟩,⟨⟨⟨Z161,Z3907,Z161,Z161⟩,(R u70 Z1093 70),Z2043,Z2838⟩,⟨⟨Z443,Z3980,Z443,Z443⟩,Z1390,(R u105 Z2303 105),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z674 70),Z4055,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1576,Z2433,Z3417⟩,⟨⟨Z905,Z4146,Z905,Z905⟩,Z1828,Z2689,Z3718⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3927,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1142 71),(R u121 (R u105 Z2106 105) 121),Z2858⟩,⟨⟨(R Z495 u27 27),Z4000,(R Z495 u27 27),(R Z495 u27 27)⟩,(R Z1427 u96 96),Z2346,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z729 71),(R Z4086 u56 56),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u65 Z1673 65),Z2484,Z3491⟩,⟨⟨Z954,(R Z4162 u56 56),Z954,Z954⟩,Z1883,Z2742,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1001,(R u70 Z1947 70),Z2786⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3948,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1283,Z2203,Z3095⟩,⟨⟨Z574,(R Z4023 u45 45),Z574,Z574⟩,(R u32 Z1493 32),Z2378,Z3321⟩,⟨⟨(R u65 Z824 65),Z4118,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1743,Z2613,Z3614⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3895,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1054 u69 69),(R u71 Z1997 71),Z2806⟩,⟨⟨(R u65 Z405 65),Z3968,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u91 Z1354 91),Z2263,(R u61 (R Z3129 u45 45) 61)⟩,⟨⟨(R u6 Z644 6),Z4041,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1533 u96 96),Z2416,Z3376⟩,⟨⟨Z878,(R Z4134 u45 45),Z878,Z878⟩,Z1784,Z2677,Z3661⟩⟩,⟨⟨⟨Z187,Z3915,Z187,Z187⟩,(R u70 Z1100 70),Z2051,Z2843⟩,⟨⟨Z453,Z3984,Z453,Z453⟩,(R u32 Z1394 32),Z2311,(R u61 Z3226 61)⟩,⟨⟨Z682,(R Z4059 u56 56),Z682,Z682⟩,(R u32 Z1590 32),(R (R Z2456 u44 44) u64 64),Z3427⟩,⟨⟨Z925,Z4150,Z925,Z925⟩,Z1837,Z2693,Z3724⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3931 u56 56),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),Z2117,Z2896⟩,⟨⟨(R u91 Z510 91),Z4004,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1457,Z2356,Z3295⟩,⟨⟨Z739,Z4102,Z739,Z739⟩,Z1693,Z2541,Z3510⟩,⟨⟨(R Z973 u52 52),Z4166,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1900 u69 69),(R (R Z2751 u113 113) u125 125),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1005,Z1952,Z2791⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3956,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1293 u25 25) u58 58),Z2250,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z578,Z4027,Z578,Z578⟩,Z1506,Z2387,Z3331⟩,⟨⟨Z847,Z4122,Z847,Z847⟩,Z1748,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3899,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1071 6),(R u71 Z2003 71),Z2823⟩,⟨⟨Z424,(R Z3972 u56 56),Z424,Z424⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2267,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z653 6),Z4045,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1538 32),Z2421,Z3384⟩,⟨⟨Z886,(R Z4138 u45 45),Z886,Z886⟩,Z1796,Z2681,Z3696⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3919,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1110,Z2061,Z2847⟩,⟨⟨Z463,Z3992,Z463,Z463⟩,(R u91 Z1405 91),(R u105 Z2320 105),Z3245⟩,⟨⟨(R u7 Z706 7),Z4078,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R u32 Z1609 32) u64 64),(R (R Z2460 u44 44) u64 64),Z3436⟩,⟨⟨(R u91 Z933 91),(R Z4154 u56 56),(R u91 Z933 91),(R u91 Z933 91)⟩,Z1846,Z2697,Z3756⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3935,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1156 71),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2906⟩,⟨⟨Z522,(R Z4008 u56 56),Z522,Z522⟩,(R (R Z1477 u89 89) u125 125),Z2360,Z3302⟩,⟨⟨(R u32 Z751 32),Z4106,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1701,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3519⟩,⟨(R Z977 u52 52),(R u6 Z1918 6),Z2759,Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3876,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1037,(R u7 Z1968 7),Z2796⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3960,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1312,Z2255,(R Z3103 u123 123)⟩,⟨⟨Z610,Z4031,Z610,Z610⟩,Z1516,Z2392,Z3339⟩,⟨⟨Z858,Z4126,Z858,Z858⟩,Z1760,(R (R Z2641 u113 113) u123 123),Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3903,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1077 6),Z2016,Z2834⟩,⟨⟨Z434,Z3976,Z434,Z434⟩,(R u32 Z1386 32),Z2271,Z3204⟩,⟨⟨(R u70 Z667 70),Z4051,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1571 91),Z2427,Z3390⟩,⟨⟨Z896,Z4142,Z896,Z896⟩,(R (R Z1823 u44 44) u52 52),Z2685,Z3712⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3923,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1127 7),(R u121 (R u105 Z2098 105) 121),Z2854⟩,⟨⟨Z474,Z3996,Z474,Z474⟩,Z1415,Z2341,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4082,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R u32 Z1613 32) u64 64),Z2477,Z3446⟩,⟨⟨(R u91 Z942 91),(R Z4158 u56 56),(R u91 Z942 91),(R u91 Z942 91)⟩,Z1850,Z2703,Z3763⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3940,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1174 32),(R Z2169 u122 122),Z2910⟩,⟨⟨(R Z551 u44 44),Z4012,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1481,Z2365,(R Z3313 u96 96)⟩,⟨⟨Z772,Z4110,Z772,Z772⟩,Z1716,Z2583,Z3566⟩,⟨Z988,(R u6 Z1924 6),(R Z2776 u56 56),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R u1 Z17 1),(R u1 Z17 1)⟩,Z998,(R u70 Z1941 70),Z2783⟩,⟨⟨(R u71 Z311 71),Z3945,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1213 u96 96),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z560,Z4018,Z560,Z560⟩,Z1487,Z2374,Z3318⟩,⟨⟨(R u1 Z795 1),Z4115,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1731,(R (R Z2592 u113 113) u122 122),Z3602⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3881,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1048,(R u71 Z1991 71),Z2803⟩,⟨⟨(R u65 Z396 65),Z3965,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1320 u89 89) u122 122),Z2260,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R Z627 u69 69),Z4038,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1529 u96 96),Z2411,Z3372⟩,⟨⟨Z873,Z4131,Z873,Z873⟩,Z1777,Z2674,Z3653⟩⟩,⟨⟨⟨Z162,Z3908,Z162,Z162⟩,(R u70 Z1095 70),Z2045,Z2839⟩,⟨⟨Z446,Z3981,Z446,Z446⟩,Z1391,Z2304,(R Z3210 u122 122)⟩,⟨⟨(R u70 Z676 70),Z4056,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1578 91),Z2434,Z3422⟩,⟨⟨Z911,Z4147,Z911,Z911⟩,Z1830,Z2690,Z3719⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3928,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1144 71),(R u121 (R u105 Z2107 105) 121),Z2886⟩,⟨⟨(R Z500 u27 27),Z4001,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1428,Z2348,Z3291⟩,⟨⟨(R u71 Z730 71),Z4087,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u105 (R u65 Z1675 65) 105),Z2485,Z3500⟩,⟨⟨Z957,(R Z4163 u56 56),Z957,Z957⟩,Z1886,(R (R Z2747 u113 113) u125 125),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1002,(R u70 Z1949 70),Z2787⟩,⟨⟨Z315,Z3951,Z315,Z315⟩,Z1286,(R u105 Z2209 105),Z3096⟩,⟨⟨Z575,Z4024,Z575,Z575⟩,(R u32 Z1494 32),Z2379,Z3322⟩,⟨⟨(R u65 Z830 65),(R Z4119 u56 56),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1744,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3615⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3896,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1057,(R u71 Z1999 71),Z2817⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3969,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u91 Z1365 91),Z2264,Z3158⟩,⟨⟨(R u6 Z648 6),Z4042,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1534,Z2418,Z3378⟩,⟨⟨Z880,(R Z4135 u45 45),Z880,Z880⟩,Z1786,Z2678,Z3663⟩⟩,⟨⟨⟨Z188,Z3916,Z188,Z188⟩,(R u70 Z1102 70),Z2054,Z2844⟩,⟨⟨Z457,Z3987,Z457,Z457⟩,Z1395,(R u105 Z2313 105),(R u61 Z3227 61)⟩,⟨⟨Z686,Z4060,Z686,Z686⟩,(R u32 Z1595 32),(R Z2457 u44 44),Z3432⟩,⟨⟨(R u91 Z926 91),Z4151,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1839,Z2694,Z3743⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3932 u56 56),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),Z2135,Z2897⟩,⟨⟨(R u91 Z512 91),Z4005,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1462,Z2357,Z3296⟩,⟨⟨(R u32 Z745 32),Z4103,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1695,Z2560,Z3512⟩,⟨⟨(R Z974 u52 52),Z4167,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1901 u69 69),(R (R Z2752 u113 113) u125 125),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3870,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1028 u5 5),Z1958,Z2792⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3957,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1295 u58 58),Z2251,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z579,(R Z4028 u56 56),Z579,Z579⟩,Z1512,Z2388,Z3333⟩,⟨⟨Z849,(R Z4123 u45 45),Z849,Z849⟩,Z1749,(R (R Z2619 u52 52) u59 59),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3900,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1073 6),(R u71 Z2004 71),Z2824⟩,⟨⟨Z425,Z3973,Z425,Z425⟩,(R (R u91 Z1373 91) u123 123),Z2268,Z3198⟩,⟨⟨Z656,Z4046,Z656,Z656⟩,(R u32 Z1543 32),Z2422,Z3385⟩,⟨⟨Z889,(R Z4139 u45 45),Z889,Z889⟩,Z1798,Z2682,Z3707⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3920,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1116 7),Z2062,Z2849⟩,⟨⟨Z466,Z3993,Z466,Z466⟩,(R u91 Z1409 91),(R Z2326 u125 125),Z3246⟩,⟨⟨(R u71 Z714 71),Z4079,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R u32 Z1610 32) u64 64),(R (R Z2461 u44 44) u64 64),Z3437⟩,⟨⟨(R u91 Z935 91),Z4155,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1847,Z2698,Z3759⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3936,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1158,(R (R Z2143 u44 44) u58 58),Z2907⟩,⟨⟨Z527,Z4009,Z527,Z527⟩,(R Z1478 u125 125),Z2361,Z3304⟩,⟨⟨(R u32 Z755 32),Z4107,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1704,(R (R Z2567 u52 52) u58 58),Z3550⟩,⟨Z981,(R u6 Z1920 6),Z2760,Z3811⟩⟩⟩,⟨⟨⟨⟨Z35,Z3877,Z35,Z35⟩,Z1039,(R u7 Z1976 7),Z2797⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3961 u45 45),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1316 u89 89),Z2256,(R Z3104 u122 122)⟩,⟨⟨Z616,Z4032,Z616,Z616⟩,Z1517,Z2399,Z3341⟩,⟨⟨Z860,Z4127,Z860,Z860⟩,Z1763,(R (R Z2642 u113 113) u123 123),Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3904,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1086 70),Z2022,Z2835⟩,⟨⟨Z437,Z3977,Z437,Z437⟩,(R u32 Z1387 32),Z2272,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u70 Z668 70),Z4052,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1572 91),Z2429,Z3410⟩,⟨⟨Z897,(R Z4143 u56 56),Z897,Z897⟩,(R (R Z1824 u44 44) u52 52),Z2686,Z3713⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3924,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1129 7),(R u121 (R u105 Z2100 105) 121),Z2855⟩,⟨⟨Z478,(R Z3997 u45 45),Z478,Z478⟩,Z1416,Z2342,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4083,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u1 Z1644 1),Z2480,Z3456⟩,⟨⟨Z947,Z4159,Z947,Z947⟩,Z1851,Z2729,Z3775⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3941,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1186 u56 56),Z2170,Z2911⟩,⟨⟨(R Z552 u44 44),Z4013,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u32 Z1482 32),Z2367,(R Z3314 u96 96)⟩,⟨⟨Z778,Z4111,Z778,Z778⟩,Z1720,Z2586,Z3568⟩,⟨Z990,(R u6 Z1925 6),(R Z2777 u56 56),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3860,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z999,(R u70 Z1944 70),Z2784⟩,⟨⟨(R u71 Z312 71),Z3946,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1215 u96 96),(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z561,Z4021,Z561,Z561⟩,Z1488,Z2376,Z3319⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4116,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1733,(R Z2593 u122 122),Z3611⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3883,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1051 u69 69),(R u71 Z1993 71),Z2804⟩,⟨⟨(R u65 Z399 65),Z3966,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1321 u122 122),Z2261,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R Z628 u69 69),(R Z4039 u45 45),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1530 u96 96),Z2412,Z3373⟩,⟨⟨Z875,(R Z4132 u45 45),Z875,Z875⟩,Z1778,Z2675,Z3656⟩⟩,⟨⟨⟨Z163,Z3911,Z163,Z163⟩,(R u70 Z1097 70),Z2048,Z2840⟩,⟨⟨Z448,Z3982,Z448,Z448⟩,(R u32 Z1392 32),(R u105 Z2307 105),Z3211⟩,⟨⟨(R u70 Z677 70),Z4057,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1579 91),Z2435,Z3424⟩,⟨⟨(R Z919 u27 27),Z4148,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1834,Z2691,Z3721⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3929,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1146 71),(R u121 (R u105 Z2109 105) 121),Z2890⟩,⟨⟨(R u91 Z503 91),Z4002,(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1449 u25 25),(R Z2353 u45 45),Z3292⟩,⟨⟨(R u71 Z732 71),Z4088,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u105 (R u65 Z1681 65) 105),Z2486,Z3501⟩,⟨⟨Z963,(R Z4164 u56 56),Z963,Z963⟩,Z1892,(R (R Z2748 u113 113) u125 125),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1003,(R u70 Z1950 70),Z2788⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3952,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1291 u25 25) u58 58),(R u105 Z2211 105),Z3097⟩,⟨⟨Z576,Z4025,Z576,Z576⟩,(R u32 Z1496 32),Z2381,Z3327⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4120,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1745,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3616⟩⟩,⟨⟨⟨Z88,Z3897,Z88,Z88⟩,(R u6 Z1067 6),(R u71 Z2000 71),Z2818⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3970,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2265,(R u61 Z3166 61)⟩,⟨⟨(R u6 Z650 6),Z4043,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1536 32),Z2419,Z3380⟩,⟨⟨Z882,(R (R Z4136 u45 45) u56 56),Z882,Z882⟩,Z1789,Z2679,Z3689⟩⟩,⟨⟨⟨Z189,Z3917,Z189,Z189⟩,(R u70 Z1103 70),Z2059,Z2845⟩,⟨⟨Z459,Z3988,Z459,Z459⟩,(R u91 Z1403 91),(R u105 Z2315 105),Z3231⟩,⟨⟨(R u7 Z691 7),Z4061,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1601 32),(R (R Z2458 u44 44) u64 64),Z3433⟩,⟨⟨Z928,Z4152,Z928,Z928⟩,Z1841,Z2695,Z3746⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3933,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1153 71),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2902⟩,⟨⟨(R u91 Z516 91),Z4006,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1468,Z2358,Z3298⟩,⟨⟨Z746,(R Z4104 u45 45),Z746,Z746⟩,Z1698,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3514⟩,⟨(R Z975 u52 52),Z1905,Z2753,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1034,(R u7 Z1965 7),Z2793⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3958,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1306,Z2253,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z580,Z4029,Z580,Z580⟩,Z1513,Z2389,Z3335⟩,⟨⟨Z854,Z4124,Z854,Z854⟩,Z1752,Z2627,Z3629⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3901,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1074 6),Z2005,(R Z2830 u56 56)⟩,⟨⟨Z428,Z3974,Z428,Z428⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2269,Z3199⟩,⟨⟨(R u70 Z661 70),Z4047,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1544 32),Z2424,Z3386⟩,⟨⟨Z892,Z4140,Z892,Z892⟩,Z1799,Z2683,Z3708⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3921 u45 45),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1118 7),(R u121 (R u105 Z2093 105) 121),Z2850⟩,⟨⟨Z469,Z3994,Z469,Z469⟩,(R u91 Z1410 91),Z2329,Z3247⟩,⟨⟨(R u71 Z717 71),Z4080,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R u32 Z1611 32) u64 64),Z2467,Z3439⟩,⟨⟨Z937,Z4156,Z937,Z937⟩,Z1848,Z2699,Z3760⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3937,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1163,(R u105 Z2144 105),Z2908⟩,⟨⟨Z529,Z4010,Z529,Z529⟩,(R (R Z1479 u89 89) u125 125),Z2362,Z3307⟩,⟨⟨(R u32 Z758 32),Z4108,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1707,Z2579,Z3563⟩,⟨Z986,(R u6 Z1921 6),Z2770,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3878,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1041,(R u7 Z1977 7),Z2800⟩,⟨⟨Z368,(R Z3962 u45 45),Z368,Z368⟩,(R (R Z1317 u89 89) u122 122),Z2257,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z619,Z4034,Z619,Z619⟩,Z1525,Z2401,Z3351⟩,⟨⟨Z863,(R Z4128 u56 56),Z863,Z863⟩,Z1768,(R (R Z2644 u113 113) u123 123),Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3905,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1089 70),(R Z2034 u56 56),Z2836⟩,⟨⟨Z440,Z3978,Z440,Z440⟩,(R u32 Z1388 32),Z2273,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4053,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1573 91),Z2430,Z3412⟩,⟨⟨Z898,Z4144,Z898,Z898⟩,(R (R Z1825 u44 44) u52 52),Z2687,Z3715⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3925,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1130 7),(R u121 (R u105 Z2102 105) 121),Z2856⟩,⟨⟨Z481,(R Z3998 u45 45),Z481,Z481⟩,Z1417,Z2343,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4084,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1661 u41 41) u49 49),Z2482,Z3477⟩,⟨⟨Z951,Z4160,Z951,Z951⟩,(R (R Z1876 u5 5) u45 45),Z2730,Z3776⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3942,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1196,Z2188,Z3052⟩,⟨⟨(R Z553 u44 44),Z4014,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u32 Z1484 32),Z2369,(R Z3315 u96 96)⟩,⟨⟨(R Z786 u96 96),Z4112,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1721,(R (R Z2588 u113 113) u122 122),Z3569⟩,⟨Z991,(R u70 Z1935 70),Z2780,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1000,(R u70 Z1946 70),Z2785⟩,⟨⟨(R u71 Z313 71),Z3947,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1269,(R u105 Z2200 105),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z563,Z4022,Z563,Z563⟩,(R u32 Z1492 32),Z2377,Z3320⟩,⟨⟨(R u65 Z821 65),Z4117,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1741,Z2594,Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3885,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1053 u69 69),(R u71 Z1994 71),Z2805⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3967,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u91 Z1353 91),Z2262,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z633,Z4040,Z633,Z633⟩,(R Z1531 u96 96),Z2414,Z3375⟩,⟨⟨Z876,(R Z4133 u45 45),Z876,Z876⟩,Z1780,Z2676,Z3658⟩⟩,⟨⟨⟨Z164,Z3912,Z164,Z164⟩,(R u70 Z1099 70),Z2049,Z2841⟩,⟨⟨Z450,Z3983,Z450,Z450⟩,(R u32 Z1393 32),(R u105 Z2309 105),(R u61 Z3225 61)⟩,⟨⟨(R u70 Z679 70),Z4058,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1584 u96 96),Z2437,Z3425⟩,⟨⟨(R Z924 u27 27),(R Z4149 u56 56),(R Z924 u27 27),(R Z924 u27 27)⟩,Z1836,Z2692,Z3722⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3930,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),(R u105 Z2112 105),Z2891⟩,⟨⟨(R u91 Z506 91),Z4003,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1456,(R Z2354 u45 45),Z3293⟩,⟨⟨Z735,Z4089,Z735,Z735⟩,(R u105 (R u65 Z1684 65) 105),Z2487,Z3509⟩,⟨⟨Z972,Z4165,Z972,Z972⟩,Z1895,(R Z2750 u125 125),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1004,(R u70 Z1951 70),Z2790⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3955,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1292 u25 25) u58 58),Z2214,Z3098⟩,⟨⟨Z577,Z4026,Z577,Z577⟩,Z1499,Z2382,Z3328⟩,⟨⟨Z845,Z4121,Z845,Z845⟩,Z1746,(R (R Z2617 u49 49) u52 52),Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3898,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1069 6),(R u71 Z2002 71),Z2819⟩,⟨⟨Z421,(R Z3971 u56 56),Z421,Z421⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2266,(R u61 Z3168 61)⟩,⟨⟨(R u6 Z651 6),(R Z4044 u56 56),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1537 32),Z2420,Z3382⟩,⟨⟨Z884,(R Z4137 u45 45),Z884,Z884⟩,Z1794,Z2680,Z3690⟩⟩,⟨⟨⟨Z190,Z3918,Z190,Z190⟩,Z1105,Z2060,Z2846⟩,⟨⟨Z460,Z3991,Z460,Z460⟩,(R u91 Z1404 91),Z2317,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4062,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1608 32),(R Z2459 u64 64),Z3434⟩,⟨⟨(R u91 Z929 91),Z4153,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1842,Z2696,Z3749⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3934,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1155 71),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2903⟩,⟨⟨(R u91 Z519 91),(R Z4007 u56 56),(R u91 Z519 91),(R u91 Z519 91)⟩,(R (R Z1476 u89 89) u125 125),Z2359,Z3301⟩,⟨⟨(R u32 Z749 32),Z4105,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1699,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3515⟩,⟨(R Z976 u52 52),(R u6 Z1915 6),Z2758,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1035,(R u7 Z1967 7),Z2794⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3959,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1307,Z2254,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z4030,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,Z1514,Z2390,Z3337⟩,⟨⟨Z856,Z4125,Z856,Z856⟩,Z1754,Z2630,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3902,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1076 6),Z2011,Z2833⟩,⟨⟨Z431,Z3975,Z431,Z431⟩,Z1375,Z2270,Z3200⟩,⟨⟨(R u70 Z664 70),Z4049,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1560 u27 27),Z2425,Z3388⟩,⟨⟨Z894,Z4141,Z894,Z894⟩,(R (R Z1820 u44 44) u52 52),Z2684,Z3710⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3922 u45 45),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1120 7),(R u121 (R u105 Z2096 105) 121),Z2853⟩,⟨⟨Z472,Z3995,Z472,Z472⟩,(R u91 Z1411 91),Z2340,Z3257⟩,⟨⟨(R u71 Z720 71),(R Z4081 u45 45),(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R u32 Z1612 32) u64 64),Z2472,Z3441⟩,⟨⟨(R u91 Z939 91),Z4157,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1849,Z2700,Z3762⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3938,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u32 Z1168 32),(R u105 Z2147 105),Z2909⟩,⟨⟨(R Z550 u44 44),Z4011,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1480 u89 89) u125 125),Z2363,(R Z3312 u96 96)⟩,⟨⟨Z766,(R Z4109 u56 56),Z766,Z766⟩,Z1710,Z2580,Z3564⟩,⟨Z987,(R u6 Z1923 6),Z2771,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3879,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1043,(R u7 Z1978 7),Z2801⟩,⟨⟨(R u1 Z370 1),Z3963,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1318 u89 89) u122 122),Z2258,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z622,Z4036,Z622,Z622⟩,Z1526,Z2409,Z3352⟩,⟨⟨Z866,Z4129,Z866,Z866⟩,Z1769,(R Z2645 u123 123),Z3645⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,(R u70 Z1091 70),Z2040,Z2837⟩,⟨⟨Z442,Z3979,Z442,Z442⟩,Z1389,Z2274,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z673 70),(R Z4054 u45 45),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1575,Z2431,Z3413⟩,⟨⟨Z902,Z4145,Z902,Z902⟩,Z1826,Z2688,Z3716⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3926,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1139 71),(R u121 (R u105 Z2104 105) 121),Z2857⟩,⟨⟨Z487,Z3999,Z487,Z487⟩,Z1421,Z2345,(R Z3261 u125 125)⟩,⟨⟨(R u71 Z727 71),Z4085,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u65 Z1670 65),Z2483,Z3479⟩,⟨⟨Z952,Z4161,Z952,Z952⟩,Z1880,Z2736,Z3778⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3943,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1202,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z554,Z4015,Z554,Z554⟩,(R u32 Z1485 32),Z2371,(R Z3316 u96 96)⟩,⟨⟨(R Z789 u96 96),Z4113,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1722,(R (R Z2589 u113 113) u122 122),Z3570⟩,⟨Z992,(R u70 Z1938 70),Z2781,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
