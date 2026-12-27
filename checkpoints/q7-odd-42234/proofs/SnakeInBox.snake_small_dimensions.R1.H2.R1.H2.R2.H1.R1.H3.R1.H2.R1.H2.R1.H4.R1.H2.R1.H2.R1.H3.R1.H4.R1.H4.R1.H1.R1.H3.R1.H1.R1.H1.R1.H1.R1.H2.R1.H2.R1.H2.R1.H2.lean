import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2434507 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 128658162139236) (lf 286739) (lf 286739)) (lf 7315234859) (lf 8560226109437932765320) (lf 486447590205374506)) (node (lf 117108525703317) (lf 33538661720085) (lf 1712209) (lf 1153052362061512880)) (node (lf 14832345237) (lf 35738222026805) (lf 122060489179290) (lf 3211553)) (node (lf 10773348923201055662114) (lf 106115557105825) (lf 123709890896033) (lf 128653061865496))) (node (node (lf 630813) (lf 8707709976289488486564) (lf 120410416439491) (lf 68726792429613)) (node (lf 252219172996677640) (lf 12819161239) (lf 5704933395) (lf 140754468831420)) (node (lf 14966579355) (lf 95509714830349899919622172) (lf 68725718556749) (lf 3162419)) (node (lf 3154452519) (lf 111063963566275) (lf 7181459491) (lf 116560312827956))) (node (node (lf 1543675923) (lf 12819226795) (lf 3984911095072614334532) (lf 16980484301)) (node (lf 10404224882845128286226) (lf 12953526453) (lf 990910679573102740) (lf 3187075)) (node (lf 123708011454623) (lf 139100905971869) (lf 139103322218701) (lf 3342663)) (node (lf 92919941079177) (lf 125907571876035) (lf 129757741613220) (lf 109964048269376))) (node (node (lf 46731190509587) (lf 11879686313) (lf 6375989323) (lf 17248936173)) (node (lf 1946378261) (lf 34638576115755) (lf 51133398278219) (lf 3211535)) (node (lf 3422871587) (lf 106115691405471) (lf 123160269373598) (lf 3309933)) (node (lf 102816082665643) (lf 1468216364308684866) (lf 7047258153) (lf 123159530176596)))) (node (node (node (lf 1335443) (lf 4094009381) (lf 1663051) (lf 130857723322570)) (node (lf 954848893111279762) (lf 270245118056103956) (lf 1513262256791076940) (lf 679987)) (node (lf 2214846491) (lf 33539064504349) (lf 68725987057755) (lf 3227941)) (node (lf 99517413499043) (lf 9445602264933595545760) (lf 9445746397716005191840) (lf 105564391079976))) (node (node (lf 1679517) (lf 7449485359) (lf 981897982156300482) (lf 15906726117)) (node (lf 119307280490633) (lf 1515577) (lf 1744981) (lf 1153060608667254972)) (node (lf 8191210140627843104918) (lf 139101174472891) (lf 123709890978005) (lf 3309881)) (node (lf 11745435815) (lf 46734412128323) (lf 59930162274341) (lf 125356405981236))) (node (node (lf 1812127763) (lf 16040583343) (lf 15906480331) (lf 9298226494919463764140)) (node (lf 120407194837147) (lf 12953526425) (lf 990910679573102740) (lf 3260675)) (node (lf 123708011454617) (lf 9298023808194401632412) (lf 8265136760400524181660) (lf 3342667)) (node (lf 128105521160357) (lf 117111747322053) (lf 60480119652390) (lf 123158187999296))) (node (node (lf 46732801155093) (lf 3959857203) (lf 7449862223) (lf 16040927409)) (node (lf 6241394717) (lf 270248416591036442) (lf 423388948615282714) (lf 3326223)) (node (lf 11476967587) (lf 12819325087) (lf 53332690051105) (lf 3187075)) (node (lf 129205167038635) (lf 13826056386) (lf 128108474212521) (lf 1785946)))) (node (node (node (lf 40134926082057) (lf 11611234469) (lf 12175328513094859710530) (lf 130857655943338)) (node (lf 10268893331) (lf 103366442524836) (lf 15101206735) (lf 8389492828)) (node (lf 6375596059) (lf 35738221977645) (lf 51133398294557) (lf 3162411)) (node (lf 125905692598437) (lf 4765294659) (lf 827491) (lf 119858042454056))) (node (node (lf 647199) (lf 4228243495) (lf 6241755211) (lf 139104127639781)) (node (lf 7969822190145161576596) (lf 31339638497305) (lf 51132995510293) (lf 770110)) (node (lf 53330676293661) (lf 139100906021037) (lf 121510733455565) (lf 3350935)) (node (lf 26940786663461) (lf 55531042054213) (lf 486445941139210276) (lf 109963645616186))) (node (node (lf 5570256915) (lf 35737416605737) (lf 14832738501) (lf 7449960495)) (node (lf 102815008776339) (lf 101716973658265) (lf 123709622395033) (lf 3227913)) (node (lf 1008911880453079192) (lf 4362592315) (lf 6510338127) (lf 3195229)) (node (lf 8560081976655523119240) (lf 954875284611965122) (lf 1908841) (lf 116561655005256))) (node (node (lf 10182981059645553156114) (lf 3959840787) (lf 16040730831) (lf 17248919729)) (node (lf 10805813403) (lf 103916399583387) (lf 122610379350219) (lf 3277077)) (node (lf 29139809902627) (lf 35738356162593) (lf 53332622835744) (lf 102264782405656)) (node (lf 129205167022243) (lf 468418346611163144) (lf 61030211084387) (lf 2064508)))) (node (node (node (lf 11275534473) (lf 12685025453) (lf 129206509478091) (lf 59930565189677)) (node (lf 1253401) (lf 846777897163456660) (lf 15101206729) (lf 141304224653533)) (node (lf 12819112095) (lf 68723839311901) (lf 68725987057749) (lf 3178801)) (node (lf 1026915284316102818) (lf 5033746499) (lf 876643) (lf 138549740404776))) (node (node (lf 1695903) (lf 11879702695) (lf 7315529805) (lf 139104127639725)) (node (lf 1269787) (lf 4362543145) (lf 50583239688212) (lf 141304224555201)) (node (lf 10625756967207516225564) (lf 139101174472885) (lf 139103053766813) (lf 3342661)) (node (lf 3837174991453258285064) (lf 11953940565910847266882) (lf 130307497435301) (lf 123157785346106))) (node (node (lf 84672462880915) (lf 106114751783081) (lf 1695823) (lf 909359)) (node (lf 837756402579759250) (lf 34638710399027) (lf 123159866572952) (lf 3260685)) (node (lf 2885984291) (lf 4228341791) (lf 12913153249393756454942) (lf 3342687)) (node (lf 1400875) (lf 1026937276964864197) (lf 860233) (lf 128656283091016))) (node (node (lf 99516339626131) (lf 33538661834773) (lf 14966972615) (lf 1153052362330144976)) (node (lf 10805813397) (lf 855787295844155546) (lf 122060556427466) (lf 3195163)) (node (lf 55528357437477) (lf 292768064398032928) (lf 141302345490649) (lf 1245208)) (node (lf 1053944579064422562) (lf 119311039013061) (lf 59930565173291) (lf 138553095848026))))) (node (node (node (node (node (lf 548883) (lf 138553766936676) (lf 548883) (lf 548883)) (lf 3288703013) (lf 8560262138234951729288) (lf 495454789460115498)) (node (lf 117110136316053) (lf 270246767524986916) (lf 53331750412361) (lf 1153051262549885104)) (node (lf 14832607389) (lf 35738222026781) (lf 1810525) (lf 3277089)) (node (lf 95119098552483) (lf 141300197728417) (lf 123709622460577) (lf 138548666662936))) (node (node (lf 630829) (lf 3288719403) (lf 129206509461699) (lf 13429788191944845590572)) (node (lf 88520954929301) (lf 1564839) (lf 6107586627) (lf 140754468700348)) (node (lf 12819095703) (lf 106115557187765) (lf 68725718556701) (lf 3195187)) (node (lf 1324083581899038754) (lf 1613893) (lf 1876069) (lf 1474612))) (node (node (lf 1812111379) (lf 16040452267) (lf 14027432139) (lf 16980484269)) (node (lf 10404368998033204142098) (lf 12416622761) (lf 120960776315028) (lf 3195139)) (node (lf 106113677893785) (lf 7084401006900703232156) (lf 139103322218653) (lf 3162443)) (node (lf 128104447402149) (lf 117111747289283) (lf 1062977070777794724) (lf 116561118134336))) (node (node (lf 46732801122323) (lf 12953460909) (lf 7449731147) (lf 16040960209)) (node (lf 4093878299) (lf 279256166205636650) (lf 51133398278171) (lf 3244303)) (node (lf 6644129827) (lf 12953575599) (lf 123160269275294) (lf 3342701)) (node (lf 129204361732267) (lf 113812943986883) (lf 7047028777) (lf 125358553464916)))) (node (node (node (lf 1597587) (lf 7315234853) (lf 58829979623499) (lf 130857723322538)) (node (lf 954862087519248530) (lf 270246767524872212) (lf 1513262256791076936) (lf 6577340466)) (node (lf 4228128799) (lf 68723570860085) (lf 53332555816989) (lf 3309861)) (node (lf 125905692565667) (lf 9445602264933595480224) (lf 9445746397716005126304) (lf 109962437656616))) (node (node (lf 1679533) (lf 3154468903) (lf 1053955576194228418) (lf 16980484331)) (node (lf 119309428007061) (lf 35737953542185) (lf 51132995625029) (lf 7449862207)) (node (lf 1318945) (lf 103916399665325) (lf 123709890977997) (lf 3277117)) (node (lf 11745419427) (lf 55531042021443) (lf 486445941139456068) (lf 128654940913716))) (node (node (lf 3422740499) (lf 8781505959783715651750) (lf 14027432133) (lf 1957999)) (node (lf 102814874558611) (lf 12416524441) (lf 123709622493385) (lf 3293443)) (node (lf 864779649745649816) (lf 9298010295745849426076) (lf 9298167940976408625308) (lf 3178833)) (node (lf 128105521225897) (lf 125907840344261) (lf 57181181886502) (lf 125357211287616))) (node (node (lf 46732801187861) (lf 3557187619) (lf 14027448523) (lf 16040730801)) (node (lf 4093878293) (lf 279255615845777434) (lf 423388948615217178) (lf 3178773)) (node (lf 11476983971) (lf 864796144299262110) (lf 53332622934096) (lf 3219847)) (node (lf 102816082649251) (lf 1646665) (lf 15638012073) (lf 1835104)))) (node (node (node (lf 145138219417609) (lf 12684992683) (lf 12175328519692063694914) (lf 1941613)) (node (lf 10671562903) (lf 103366442524820) (lf 123709085556937) (lf 8389492796)) (node (lf 6375858207) (lf 35738221977629) (lf 68725718605901) (lf 3195179)) (node (lf 125906229469349) (lf 5033730115) (lf 7181475939) (lf 123156577386536))) (node (node (lf 647215) (lf 7449468967) (lf 7315497035) (lf 130307900350669)) (node (lf 7969822186296669536392) (lf 3825639465) (lf 50583239802948) (lf 7382745150)) (node (lf 53330676293657) (lf 139100906021021) (lf 139103053766869) (lf 3178821)) (node (lf 57727649128487) (lf 55531042086981) (lf 130307766132933) (lf 116560715481146))) (node (node (lf 10134659219) (lf 1369121227842879528) (lf 15906480325) (lf 7449960527)) (node (lf 120407194820755) (lf 106115288604825) (lf 123159866671304) (lf 3178765)) (node (lf 1008911880453062808) (lf 4362592303) (lf 6510338079) (lf 3277149)) (node (lf 8560118005452542083208) (lf 1026932878649893058) (lf 860261) (lf 1638472))) (node (node (lf 86321931657363) (lf 11289668610479358230546) (lf 13893198023) (lf 15906513073)) (node (lf 10537361557) (lf 105015911211163) (lf 122610379350171) (lf 3211543)) (node (lf 55528088969251) (lf 35738221944865) (lf 53332488618016) (lf 105563317338136)) (node (lf 837765199746654370) (lf 468418346611146760) (lf 61030211084363) (lf 123159932829786)))) (node (node (node (lf 13423018121) (lf 15906250925) (lf 120410282221763) (lf 68726792478797)) (node (lf 18143619751945) (lf 1564857) (lf 1008921229322191048) (lf 141304224653501)) (node (lf 14966595743) (lf 68723570810925) (lf 53332555767837) (lf 3211569)) (node (lf 1026919682362613922) (lf 5570617411) (lf 811075) (lf 102266661453876))) (node (node (lf 1695919) (lf 12819243183) (lf 6241755205) (lf 16980484325)) (node (lf 50031738724379) (lf 4362543129) (lf 119311307415701) (lf 17248821441)) (node (lf 123705863954589) (lf 139101174472877) (lf 123709890928845) (lf 3162439)) (node (lf 3837174995301750325256) (lf 11953940565911115702338) (lf 129757943210180) (lf 125356808634426))) (node (node (lf 1220629) (lf 11879702697) (lf 5436465223) (lf 16040943823)) (node (lf 981886983952629915) (lf 34638710399019) (lf 1794139) (lf 3293453)) (node (lf 3422855203) (lf 11732417495893935505438) (lf 123710025195727) (lf 3178861)) (node (lf 58827831861283) (lf 1630279) (lf 860201) (lf 138551887888456))) (node (node (lf 117108525670547) (lf 29140480991253) (lf 16040714439) (lf 1153052362330144944)) (node (lf 12684894365) (lf 103366643761306) (lf 122060556427418) (lf 3244315)) (node (lf 55528894308389) (lf 292766964886405152) (lf 123710025113761) (lf 119856968712216)) (node (lf 1417261) (lf 128107132035269) (lf 61030076801099) (lf 125359358771296))))) (node (node (node (node (node (lf 548899) (lf 138554169589866) (lf 548899) (lf 548899)) (lf 4094042157) (lf 8560262142083443769480) (lf 130307900137643)) (node (lf 117110136348821) (lf 270246767524986900) (lf 53331750395977) (lf 811091)) (node (lf 8117414157133615939732) (lf 68723839311931) (lf 53332555817045) (lf 3293473)) (node (lf 99517145063587) (lf 7121298999747529801888) (lf 9445746397716005191888) (lf 98967321215016))) (node (node (lf 147339658756124) (lf 3288719399) (lf 129207314800843) (lf 13429720636300764741676)) (node (lf 119307280507029) (lf 1368215) (lf 6107586579) (lf 1153060608667254972)) (node (lf 14966579351) (lf 106115557187757) (lf 105180088500219139439820828) (lf 3309875)) (node (lf 96218610196643) (lf 46734143692867) (lf 59930162520133) (lf 119858847760436))) (node (node (lf 3422724115) (lf 12819226791) (lf 13758980293) (lf 139104127590605)) (node (lf 87421711769747) (lf 12416622745) (lf 118761551593620) (lf 3219847)) (node (lf 123705863938201) (lf 9298023808194401697964) (lf 139103053717709) (lf 3195211)) (node (lf 128104984289447) (lf 125907840311491) (lf 7449665575) (lf 1572928))) (node (node (lf 29139004497941) (lf 12953460905) (lf 6375989319) (lf 17248936169)) (node (lf 6241361947) (lf 279256166205636634) (lf 52232909905947) (lf 3260687)) (node (lf 3615787041520735256611) (lf 12953575583) (lf 122610177917086) (lf 3285391)) (node (lf 102815948431523) (lf 13423403202) (lf 15638241481) (lf 128657088397396)))) (node (node (node (lf 1597603) (lf 7315365933) (lf 58829979607107) (lf 1071986469458493610)) (node (lf 152834129715218) (lf 103916265447573) (lf 114912858317001) (lf 2072701)) (node (lf 6375612447) (lf 68723570860077) (lf 51133398294605) (lf 3227943)) (node (lf 125906229436579) (lf 9445602264933327044768) (lf 9445746397715736690848) (lf 116559507521576))) (node (node (lf 13691617436) (lf 4228243499) (lf 1679437) (lf 15906726093)) (node (lf 6789122479188201341064) (lf 35737953542169) (lf 51132995624981) (lf 901214)) (node (lf 35736342749209) (lf 103916399665309) (lf 139103322218715) (lf 3277119)) (node (lf 95668787273890) (lf 46734412161093) (lf 486445941139456036) (lf 138550545711156))) (node (node (lf 5570224147) (lf 1450033) (lf 14832771277) (lf 909419)) (node (lf 120407060603027) (lf 106115288703145) (lf 123709622493337) (lf 3350935)) (node (lf 1008894837821505688) (lf 9298023808193998979228) (lf 1826911) (lf 3342673)) (node (lf 6789194545579406164104) (lf 125908377215173) (lf 60480119423014) (lf 128655746220096))) (node (node (lf 10182836931263069331474) (lf 3557187603) (lf 14027448519) (lf 17248919785)) (node (lf 6241361941) (lf 105016045559979) (lf 414381199000682522) (lf 3195157)) (node (lf 93469629776035) (lf 1581121) (lf 53332622934048) (lf 92369177608216)) (node (lf 129204361715875) (lf 468418346611163204) (lf 128108407095464) (lf 1867876)))) (node (node (node (lf 145140366901257) (lf 15906218155) (lf 113813212455107) (lf 68726792478821)) (node (lf 10671546515) (lf 101167217803412) (lf 14027432137) (lf 8389361724)) (node (lf 10805829787) (lf 68723839311925) (lf 68725718605853) (lf 3260715)) (node (lf 125906229502117) (lf 5570601027) (lf 6778806339) (lf 125355600674856))) (node (node (lf 148439304618014) (lf 7449600047) (lf 5436448837) (lf 130307900350637)) (node (lf 7969822190145161576584) (lf 3825639449) (lf 50583239802900) (lf 17249050849)) (node (lf 10625612834976808796184) (lf 106115557138605) (lf 121510733455517) (lf 3195205)) (node (lf 2066251531580122365960) (lf 11953868503918762827842) (lf 130307766132901) (lf 1523770))) (node (node (lf 10403094675) (lf 1369129474381430828) (lf 15906611405) (lf 7449960495)) (node (lf 120409073901723) (lf 864792845361676440) (lf 123159866671256) (lf 3195149)) (node (lf 1335331) (lf 4362592287) (lf 6376087631) (lf 3342685)) (node (lf 8560118009301034123400) (lf 1026937276696404162) (lf 7047258185) (lf 123158724870216))) (node (node (lf 99516071190675) (lf 1482805) (lf 14966972619) (lf 17248886993)) (node (lf 12684861595) (lf 104466222637226) (lf 121510733373595) (lf 3277079)) (node (lf 55528894275619) (lf 292768064666533936) (lf 141302345490653) (lf 109961363914776)) (node (lf 1053937981860438178) (lf 128106595147973) (lf 61030211084331) (lf 125358956118106)))) (node (node (node (lf 13423149193) (lf 12684992677) (lf 129206375243971) (lf 68726792478765)) (node (lf 252219172996694036) (lf 1515687) (lf 6107603027) (lf 141304224522429)) (node (lf 10671579287) (lf 68723570810909) (lf 68725987057741) (lf 3244337)) (node (lf 1368103) (lf 13356277955) (lf 811043) (lf 105565196386356))) (node (node (lf 13825851550) (lf 16040468655) (lf 7315497029) (lf 15906676941)) (node (lf 50031738740763) (lf 3825541145) (lf 121510330671253) (lf 141304157438144)) (node (lf 106113677910169) (lf 139101174472861) (lf 139103322218709) (lf 3211591)) (node (lf 3837174995301750308872) (lf 112713432342723) (lf 129757943210148) (lf 128655343566906))) (node (node (lf 29138736029715) (lf 12953460911) (lf 6376005711) (lf 16040943791)) (node (lf 1286173) (lf 34638710399003) (lf 52233044189259) (lf 3326221)) (node (lf 6644080675) (lf 12953575611) (lf 123710025195679) (lf 3195245)) (node (lf 10994520702001000833058) (lf 4899528771) (lf 7047028777) (lf 1736788))) (node (node (lf 117110136283283) (lf 33538930286629) (lf 16040845519) (lf 1071986469257216176)) (node (lf 14832378013) (lf 104466155389082) (lf 999920078253801626) (lf 3277083)) (node (lf 55528894341157) (lf 141300197744829) (lf 141302345490593) (lf 123155503644696)) (node (lf 3020251173) (lf 128107668906181) (lf 495455339820105802) (lf 128657893703776))))) (node (node (node (node (lf 141841429446674) (lf 7315267629) (lf 8560262142083443753096) (lf 131407411765419)) (node (lf 810733705035423890) (lf 252230719546621972) (lf 1513254010252525640) (lf 811059)) (node (lf 1302559) (lf 33539064504365) (lf 53332555817037) (lf 3178789)) (node (lf 125905424130211) (lf 9445602264933595545776) (lf 8302034753247350751392) (lf 102265856147496))) (node (node (lf 1417373) (lf 4228259887) (lf 129207314768067) (lf 13429788191944845393964)) (node (lf 119307817394325) (lf 104465954029718) (lf 12470404363979179180050) (lf 139104060407996)) (node (lf 14966841503) (lf 106115557187741) (lf 105181121531399715726983196) (lf 3178809)) (node (lf 11342766243) (lf 55530236715075) (lf 59930162520101) (lf 123157382692916))) (node (node (lf 5570207763) (lf 16040452263) (lf 14832738507) (lf 139104127590573)) (node (lf 102815008792731) (lf 12953526441) (lf 120960574849172) (lf 3227907)) (node (lf 123708011454621) (lf 9298023808194401697948) (lf 139103053717661) (lf 3293515)) (node (lf 128104984289445) (lf 125908377182403) (lf 60480119652422) (lf 119859653066816))) (node (node (lf 46731190542357) (lf 864788446912544936) (lf 7449731143) (lf 16040927441)) (node (lf 4093911069) (lf 279256166205571098) (lf 423388948615282762) (lf 3293455)) (node (lf 11208532131) (lf 12819325103) (lf 1843297) (lf 3252619)) (node (lf 129204227498147) (lf 13826064583) (lf 15638241449) (lf 138552693194836)))) (node (node (node (lf 13020446866) (lf 11879686315) (lf 12175256455500821782594) (lf 129758144315562)) (node (lf 87421443301523) (lf 103915996881045) (lf 14027448521) (lf 68726792364093)) (node (lf 4228112411) (lf 68723570860061) (lf 68725718605909) (lf 3309863)) (node (lf 99517413531813) (lf 9445602263833815416992) (lf 9445746396616225063072) (lf 1376296))) (node (node (lf 385055) (lf 7449468971) (lf 5167996997) (lf 15906726061)) (node (lf 7969714099905612644488) (lf 4362543157) (lf 46734814781461) (lf 901182)) (node (lf 53330676293663) (lf 139100906021045) (lf 123709890977949) (lf 3309887)) (node (lf 1384489) (lf 55530505183301) (lf 468429893160960036) (lf 105565599039546))) (node (node (lf 3422773267) (lf 35737416622121) (lf 15906513101) (lf 7449960527)) (node (lf 120409073885339) (lf 106115288703129) (lf 119311307448473) (lf 3178761)) (node (lf 1008911880453079196) (lf 1564735) (lf 6510338139) (lf 3277139)) (node (lf 8560118009301034123428) (lf 125908377247941) (lf 60479716769830) (lf 138551351017536))) (node (node (lf 10182981046451145187346) (lf 3959840803) (lf 14966989007) (lf 15906709713)) (node (lf 6241624093) (lf 105016045559963) (lf 423388398255423514) (lf 3227925)) (node (lf 1351717) (lf 35738356260897) (lf 436900847076114464) (lf 98966247473176)) (node (lf 129205167055019) (lf 468414498119122952) (lf 1925227) (lf 1917034)))) (node (node (node (lf 110512261243017) (lf 11879686309) (lf 120410416455883) (lf 59930565189709)) (node (lf 86871620378770) (lf 103366241058964) (lf 15101206733) (lf 68726725247036)) (node (lf 10805829783) (lf 68723839311917) (lf 53332555767885) (lf 3309867)) (node (lf 810742502202319010) (lf 6644342851) (lf 6778806307) (lf 128654135607336))) (node (node (lf 1433759) (lf 11879702699) (lf 6241787981) (lf 139104127639757)) (node (lf 7969822190145161560200) (lf 35737953443865) (lf 46734747664404) (lf 17249050817)) (node (lf 10625756950164884652056) (lf 106115557138589) (lf 139103053766861) (lf 3227973)) (node (lf 3837174995301750325284) (lf 11953940561512800755778) (lf 128108474179749) (lf 119859250413626))) (node (node (lf 10403111059) (lf 106114751783085) (lf 8707854109071898132676) (lf 909391)) (node (lf 120409073868947) (lf 1531963) (lf 119311240331416) (lf 3244301)) (node (lf 2617548835) (lf 4228341807) (lf 6376087583) (lf 3318163)) (node (lf 8560118009301034107016) (lf 1026937276964839618) (lf 7047258153) (lf 125357748158536))) (node (node (lf 117108257235091) (lf 33538661834789) (lf 16040714443) (lf 17248886961)) (node (lf 14832345243) (lf 104466222637210) (lf 122610245001371) (lf 3162395)) (node (lf 29140078370853) (lf 292768064666533920) (lf 123710025179345) (lf 116558433779736)) (node (lf 1053944579064430763) (lf 128107668906183) (lf 59930565173323) (lf 128657491050586)))) (node (node (node (lf 368669) (lf 15906349229) (lf 129207314784459) (lf 68726792429645)) (node (lf 252219172996694024) (lf 1515671) (lf 5704933443) (lf 140754468831452)) (node (lf 12819095707) (lf 95507501207548606221221916) (lf 68725987057693) (lf 3309873)) (node (lf 2751782947) (lf 13624713411) (lf 7181459523) (lf 109963242962996))) (node (node (lf 1204243) (lf 11745452199) (lf 7315628109) (lf 15906676909)) (node (lf 50031738707987) (lf 11511056563710483300376) (lf 120960776315076) (lf 3162371)) (node (lf 123705863954585) (lf 139100905971885) (lf 123709890928797) (lf 3227975)) (node (lf 97318121824421) (lf 117111478853827) (lf 127558718357668) (lf 138550948364346))) (node (node (lf 46730922074131) (lf 106114751766697) (lf 7449747535) (lf 131407344681134)) (node (lf 2214830107) (lf 33539064487979) (lf 52233044189211) (lf 3162383)) (node (lf 2886000675) (lf 106115691405487) (lf 123160269373646) (lf 3244397)) (node (lf 10994736874783114616866) (lf 5302198343) (lf 7047258185) (lf 119860995244116))) (node (node (lf 99516339658901) (lf 33538930286613) (lf 8781650092566125297862) (lf 1153052362329948336)) (node (lf 12684861589) (lf 1548349) (lf 120960977551514) (lf 3178785)) (node (lf 10773132750418941878306) (lf 106115691323553) (lf 123709890961569) (lf 125354526933016)) (node (lf 4094009387) (lf 128107668971721) (lf 495455339820105770) (lf 138553498501216))))))
set_option maxRecDepth 524288 in
private def p2434507 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c0f9497588f211d41d048dd8b32237245cc12101b122c62c886150b5520f62c985aa8ac300dc2b1455f8ac200e42af47a58cca19b430447478e8e1e9434847b7898a040425f47a58d260c2c3d385090f491dae107860a8ecb00243b247698b821d3e0b4874e8ecf05ec41e476580fa1d7614a8293043a06623a3c7470d211d5e30482150c211d4609982b706f51d3e10881968e8f1ee428487b68e8b05e441b47318d7222c2012c731004900d63ab8034800f1d5c00347258eae1d1a382c7570e091b663b286d88d971d9436546c98eca1b22363c7670d8d1c263b387088ddf1d9c37746d18ece1b42139c76b04e51c8e3b5875c8e431dac3a847138ed61d12388c76b0e251bb63b586ec8dcb1da437246e78ed21c42253c74f094d09ce39182728dcb1c8413946dd8e4a09ca01ac6e700691b663728034804b1b7401246d78dae0092365c6d90049001e36580068d931b2400346c78d8e001a2eac5d5117122ae35b88aa9237164448d45cf8b32173a479c5d711e522ce35c88b292231114488497382660ab41bb4971802e02d24b7c42509f125b6212860e92d7162c2c2814909ad25a631586a088df11f4237868092cf19ec238868292cb005c2024963884a11fa4b0c017016d25360c881d68dc31d0c20746058c0a13fa36ac9510ca600d4370876b0daa253430e861b0049257e1e585c292bb18cc30484450b75256e02e809c92b318b4317802c92af07a417a495581da1a5236fc6df0069254e22885c087770fc41f983910775254628f894f863a1a524a6c6930d220c7418d851d0049252e2a986b080cb019418e8284929303b414246db804a1d5c36d49478d0a16aa4a2c5090fbd113e33d844f0d01250e0a3838a928316443f146c38d86001a39bc7670e6d1cd63b58734927f005c056493d8a121a4249dc21105e924e632686ac902b121c40a8034926f07c417a4935878216ea499c11501e20532498c2ff0d2524be35d84990d01212e1638323109524b61e585ba92570bf417a80f51041221631f88848e771da439d492989f613e410f882781ea209c01649098a3e242434a482f86d220ba493c24303e924962a385450059248e2a08543005924862a788ec923f00a40158342923b049c1b5491b8ba6172a48cc295052203fc04449178f7a0c143e648b98b2222e248ac1870b79244e10c83428dbf1da436f4911873e10aa487c0ff10dd2436134828292171854348490981ce15b2483c2c7071d2416325860a92070b4c1c2487f8bca21fa480c54f0d5923fe1a886ae91fb179434148fb8b2616b2371c6e3006923e617f869491ef0c2c34a48f5869e1ac2473c3db11cd23ce0bd883691e3184c2d548ef80d20a1a476c1330ad923ae325867c91d30bfc14148e78c96171a472c64b0d59238e2ef883891c314b435148df8c9a171a46ec64d0b91236e1d785aa91b3153427c48d78d6a1a7a46ac2c50529234e138868a91a3185434948cf8b26185c1d985aa919b016c14a46c38ed61b0a465c131103f207c01a48c98c0617fc219840e918f019414248c5855e09a418082828da71b4c01248c38a9a162a460c069096922fe2ef88b88d8309b435fc6c10d7d22f618a8694917701a414248b9876216aa3a1c7690e850d1e1cf844507ad0d161a380270689216635b88b7109e190442c48b78d461a842a3886e90f7125c43d484f867a213a458c8b1116b1504322869e9163216c45848b3828e150c2c448b18d3e1a842a1884e915f209c214464988aa00b42a18648915b11441e848a988a20f5a452c8a50c8a191c45448ab914a190c32088a9904600b4453c33d0d45229634f86a10676208a451c2b100220282411c53910452286268858c913f09941c3489d879a1322396c03506b61b943b2872c9137064c2f385bc9133190c19f86a0912f064c2f386290b79117e22e845e90ab0b3442a489586460a42449c2cd04ca0e12374c7590d9b00d436686e891230c2c172488f81ae1402446c689096d222e32b86ac911315343584887865e1a9a442c63d0059220e19c86a291031704309869290ff0f342dd487d8c821a0a43dc63d0d0521e61ae82f690df190443748778b22171a43ac5910b9521ce122803c90e315442b8845f88be1ab2437c6430059173e32685ce90db0f2425f46f78ed21bda435c6b108d21aba434c2ff0d45219e01a80c30dc21be63b586f890cb09941c64863865e0bda430c5990b91217e1e7802c90bb0c1434a485b8c8e00b242cc5450d3d215e2a786b090ab09941c748538a5213ea428c3330d4d213e19d802c909b1ad431d86a09097064c14848498a121a52423c3df0b8d1c363b3870c908b17941e68406908718c4350473f8ece1cfa420c5990d1520fe37e87158eca1c5241ec26906160a0a41dc451005920e61d885ae906f16442d64835866a00b2419c49d0d15209e2238826906316fc2de84530c7e00b2417c47b105520b62c986150bf920ae124803c9053164c301482788921a7a407c80f000d209606b84fa902f001c0be8816904714dc01648218c16184410f84490059207e37086c5804a1b1436a46bf8d7e001a40ec4270c1d206e0358819800e205e01286bf0ed21b4a40ac6df0ed21d2a31cc6390c6e00b2409c32305ed204618a8692901f00d4361876b0dc12036370803490170e7c3044809859602d2403c0830989) (ReplayFast.packedGroup 6 0x1ac41ab83590d2a1a442b589fd061a10e440f44438886126a38ac7530e2a28ac1598a1e928b14644a24a1f8ea61c5450f8a2b8f26288e5158790943f1d4c38a8a230e8f1d1c3f9830b04d223dc4d9c2e509be1ac23a3c30b121a05c413482851362279c3f982d70e8e23dc21f85150db61c5c3b089b3143e26e43124a238e2a286e5118a2b1435288e5158a22945b03f405b4a2b8a1223da501c5910bae16ba4d9c043008e0ba4345822d12b51d4e50184db0e2a26cc3c982b31449149629286cb0ea52896185826911ee1a4c4a48755887e14943aa89b1004926ce38a89b3144a1e3a507c269121a0b8c357820b141d268e4d1806e944b136c1598a1b84d20c2c47b895105ca1ac428e8553143526ce512878e933314744d9404986a20d5c1ac82690616266447b89510d262434142851d0416017402486cb0da61b6c35686fd0dce1d8436a80c30c4a0ba40ba81de93330c2c47b89510d26243428e820b0d8a26644064a258e2a0acc5124a29890615c24ccc55113fa117c28e89990ae1256e2fc81de80930d5c1ac82690aa215a436c880d0dfa1bd4362820105d2030c024895a944f0f342e14a2589b6288e47b851d12a20d5c1ac8269061624344d88a1b02e21b1436d82e9101a1c5c2a881df0daa1ab2510c3cd097d287e48689b102e2206250ec3c7097d286e13489b1050a1b2c0218a178dfa030a501c715142e280c50cc26906161a4c17186af0c2617d40ec864b0c161ff250bc715142e280c3c94a1786ae0d6426d8a15856609a418588f70d26274448689f7050a10fc0b88063095a1b4c36b86c70d161bdc373859f0186077c1744a038a3223da4fec55114051c5638a87a293cb1a8c35086471045018636f880d13a6281425a84b307660eac36980610d850ea636f880d13a60ea450284b48753019c02f86d307521b0a4c7c71310191c564c787150ffe27f44f287e0942719343fe4a07887612da4fec79311561f241a882ab0602279c3fd86af0d6218ec234830113fa04341bb47158e2a1fc2502c49f09421b0a024c049011905ae0b581f293d728344624989936227dc0b88a0d140e0d641ab86ab045d1c564f5898f0e2a22ac4c3471591561c52117ca05026a26220dac269050e01a403189b113ee1abc35885530aa208bc50086df101a1b3c37f87190da61be44e98135018615cc175848502be005412a81b4845f08a41178233036a0bac0db80c30bc61bec3688014942308a411981b6941f08bc40f4a0d8d6215442a986af13ee05c41348a0d02ee274c32c880c93fb136c4fe4a0d90d2283424f84b3072f0e5c3454a0d8d921b1c37e86e30186282e11782ea8d4b1a9427d82ff01720b92504c6df101a1b4c4e983b30971281e4fb86ad0d5e154c2a8835714031b7c371880d0da6274c1d488690d8d1c5638a87c493fb27dc13486a10d3e0bfc28182e505c625cc434c4a100c612d21d4c49f075212ca38ac301121a2804434855306a21abc0bb817106020d4413484db13ee0a1403182e505c6030c11786fd0e2a19340ef49fb87461702434c2690d620d641ab835113ee26c44c48a05026a01a44fe828513f621a2502c6ff0e021b7c4e98a0388be15aa500c26909b61e241a883010d5e1ac42a9855113ee0a1417282e300c625ca4ffc3b10b6120fe061883f03bd27f635082ff117527ee29c886e93f3079c30549f784d20c244fac06b050927ae4c789eb0fe127ce08d838a93e300440dd44338bfe10cc30149ef8c6a17024f6c01107e527ae4f287dc93d3164c30b85fe938b05ec2c888f30cb2271206fc26906a20c0406f49e585ae22ac4f249e782f624324f2c5330d461a7c10f8343125203d407f84ff098e11d4315891093c705ec2d84973845e219a06fc28505ca0dd44b983770086037c127806f0dde1b8a494c6a312521a7a4f0c9c70f85277e45587c293bb18e435049db88ea24424d3c5570aaa26e42d086c313b6203205ec49d096613a427386b10d5a02f42178463134d276e1ab89d98caa1aba4ebc2b3093a09a40bd868b13a20a1c2ca859700d6018c35f86d313ab14344c949d38a36145c36249d1856626c613489b0939f0a1c257c685095e16ba4e6c49f09421afa4e5c5171365272625286c6938f0d4435849c58b5e270e406843d0d8927063e686a10d46151c31c49bf887a26f631380250ec526ee2f187d69373167c251868a83b709a42cc868b094a128c4db85c90ca21b8c36381db02e205924dbc1a1033e203a4dac507136712142b549b1860e26860bb8282931f26844c287dd0fd21e8c3f5849d0a0a12d427486b100d202f44c749af8a0a12d24d0c9a10fe126b632689009343261435886ad06a21f144d089ab8c9a1fba4d4c359134f0d5c40f49a58b261a2a05fc0bf1031268e37786d69343266c2a385450c72267e42786a0933b09a4345498d931a03024cdc69f0d460cf431c498f86ae0d444c74999826a1b2c38149978a061a7a4cac51713270ecc25949918b221a2a4c7c49d0a0a15ac2b6845f0db21c0c09a80df09d1263637c880c93171e3c15987a2931315b44388517103d261e4c382b9055e1e124c3c78905661e724c2c7eb0a9e1fa2495c1f112550fe61fc83fd0cf9260e04283370525260615e8011037925fe442802d079e17024bec243048e05b24bdc1f112b2182a4bcc9590c1125de01d84750c22)) (q (ReplayFast.packedGroup 6 0xb241c682190696040c07f858f016e126400e413984d20acc17f88bb13ce0d4409c86b50f961dfc19d884f0292248c0b8c4970b1d04e635a826906a20b5c31d81390a8214b4081884f0f8e0d0c24e8213043a21043e689ef0c1e182c23b839f115d04e631d88d6811b0acc1a8834f04d202344f388bb08621ad442687cb146e1dfa046c2b306a20d641a782690ace0c2418381db0272200c2188069050e05c416e850301190b760348869096a2814379408d869e0d44218806904d20a1c0b887cf0d76023416e86ad0a9a16142c484990256228c3ed42dd84d2195c4d48a2b140a281c4eb408d8d760234442413983b604e2046c1470119076e159826902f6178414384af132104e635a82dd060e0c241a881390a9a21343e58a39115622cc43787f50d5212742aa85031352102c27641398d6a0b741a8834f0d46140c29681650fea18ec09c4165893a13a209cc1390f8d02c60298086809b0d444fd82b3009a153405887e70f8622cc437816513ce1cc43f141658fce0bfc184830705b605943f186b506a21f0c35588ab13361f7c3f2855513d226a20b2c6b506a21f0c1ac834f144a22943f287df0d52155449182630716160434185d103b502c615983510162279c22087f081630bfc0b2404d85660d441a789fb009a279c05887e70f861f8c31d833d02731ad4354892304c60e2c2c088e50cfd02c615989e706a20d3c4fd82d702ca11043e786bb02721e0c0a482c9071a08641a5853f0102163c2c488e101621244049856482730acc4f3880306a20d5c1ac8567013200641dc87db0bc6004446386ad08be1b6437a870302721c52220c6b50a7a1a7c42c863b0f9510c63e787830d7628da0b2c1650fe1104e131867e8773126442241658d6a28ca046c38b0ce6163a026c04d0d5a0b741838309056609a40468657145626a43768431094a128c0378a3f0d850236356864d05fe0d443ee87010fe1013616d82dd060e0c241ac8269009a222c51589a908621a1425284a30d8605c44db8164809b1ab4183830905fe0d441ab83590ace1f7432b8a2b13521b3436c87350e261c84391874d0dea1c0c29381390fee1ab418382b306b209a42b3828702f6228c04e848b011a000c02683b90d16104c2f885fb0881104e311841308811fde02d8a448e031ad43fb89c08de71bcc380808d02720272522ca4511c21fe4523c6b50d45291629e85290ff1290e17181fd82b207f40ef415d82ba06022fac2e30bea1aba520c8f706161a4c21f82b3045e0d641ab89a90aaa28543aa4a3d8a2614544d443f587ea0e741e948e18a52130a374c6e90ab11fde4cd88e10fed28e64cd8800946b150c351499b9336150c51a485b8c8a216a51bc14905920e2251ac99b13ba0cec4914a338a7a1a8a518c1bd0372089412a4a2590860cf619e87309447147c50dc30f0d2906ee11482330375286630e8692941f04cc1bc4a0d8b3a067c2e44a0b873e11141e949fb80921e8a4b9c3a9098d254e4a9897293af0a1c25c816f13f525ce2e085bd0cca179440583d092b7127425949498a66130a3a3c7370769058e0b1895a89bf137c27c40df8c5216ea024c0df00921e4c159874709b625243f08a1906b20d5c50a494989520acc26d8a24809301243c8c2b30f1d012606f87911446136c02486b110d6154c4a8830b11ee1a4c28e8a0e8f23286c06fc0df0fd51c5600888a3013e0174046450d879a1362218c4e9086213ba06fc0df0fe1137e09084fe886f04d436c8702849f15c421b856c81bf037c358824f0e290ea60798055010d0ac635b87c0849f0d4451841b58c721a9a06fc1b50fe21c5406f878e845f09a44a440df856615442a984a901be28c20dac715036a1ffc117824f0d6108be3f0879304d21c5411787f30aaa155c4eb87fb13ee2744158850d09be1b14515880d14161aba158c49d0f260acc13488690d1612cc4d383a30ffa18c42e0816f0e9e2434307860b0812192c27682dd0d5d08be3c982b30fc2136c4fb824f0d5e21ac1588301045d0ac6134828505ca0b8c031811112e5093e1a8822f8d6e1f220dac715045e06d4358835114721ac41a883a9146906d62a787910ff21f7c50681b506a21adc3e3422f8e2a093c15886b106a228e43588351045e0ea61d48a36931318c435343a98d620d5c1ac888b075108be3588351045e28da4a4c309129108be28d86b106a20d5c1ac89d1045d0ac63c785510aa60ac44c449eb887e1b124c4c5510aa628cc2a884db13a2274c51581b5856627ac0da424f8e2a093c4c486b106a228f451cca390f3128f63588351146e1ac41ab8359147928fe0b88286947b27f41d4498984d226243cc878d056a01a41428301147128ee31885c0931315442a982b1856228ec4c487e6918f09a418488c69477136c506ca3b00d20ac41348a0d050d28ee1ab85510aa60ea603482b104d2274414381710751093e127878e94731adc3c4424f8e2a093c51ac6b106a228d451bc8670fcd28d6358835106ae0d644e889f7045d093e38a85530aa2093c519c7e70566262606f88678d6e1f0a127c715146627dc2a8855304d2262418082ab06ea0b9412784db10d2219a4c4c4db036b0acc4c481b493ef0acc4fb4a3386a21fc4518c6b70f8928be186869304020b8a515c35906ae203222fc45f08ce0fc250fc6210e891c5638a87a28ea7) (q (ReplayFast.packedGroup 6 0x15fe0c9857f0b7e114c5494663843a040c1a446398c72182a330c6610cc52cde26184c709960f4a59ac53b0a7e00b2599c53109fd2cc63078609048607ca542ca850d3d2cbe08082928847003421181f4965b107c016852f1657032427d48158a0a127440a4b07823a2c1a594c12716492c9e2878690964b047c27d4b23819e0bea590c1e90c152c7e32687aa960317ac580472b89da139c088872a963b01ec02c4b1b8bd61a0a58cc1d904412c5e0ce8ada962b098c1c74b13909e1aa2588c12300b1110e2358442811f023c0074b0f828200f2586c57b028e256433f404f809e030223cc47910e52c2e3dd817b0f0d2c26013854a960f015c06c4945928a1f8428787f2960b0d1c28084f901ee11442a54b03802e075a580c01703a9013613a804c91770ad445d404984ea012238ac6190e292a8e079802c809b06bc02649538c52254a4d0c41515450aae15589a08e8b175c3a2497788fa25da4c0c5e31301237e2cc88de943f175c50f48a5858e2292293c3930a4d058e100816282d708fc0b54a7182d229c2236c40308da101a534c05714d12bfe19486a2923300240c6891891971c8c406412f825e232a4fbc33913ed2bf6141828b04da01ba57dc91109f12be600882b703792bde3a782f4810f0024043450d898e14342614af581062bce168829495e30b0c1484aef859a0a42576c16903312bae04184c686f707c4305422786ee0dec1138252928f251c2594ae98b2e055c2d64ae78aa2222a572c6590d5e08c456d445f861a117a571c3a30b552b86005808695bf081c106837a95bb10fc21c8572840b08141294a298aa228a256dc5910b912b6630a859311a22b5e2d682ff02de0a4256ac62b0d4d2b4e315869e95a303a41bb4acf8a9a1ab2566c64b15970d3c3574ac986322b1e2918694958b0c5c349820706f52b0e29083ad09650ede2d283b69583063414b4abf86a619643574abd860a1a4a55dc089052d2ae618b8374956f109c27c4ab58b3217fa446c2b5117601a444648838d6e220a559c20706e92ac631588d6955f035c17d4aad8c2a16b24aac31d12aa0a2a555c5190d212aa617f828a954f035c27f4a3f84d628fa552c08309850fa620283e9080d2a8e31983c50c1211ec1d04aa186ba2a7c0798812953f0b041494a9d84ca19ea54dc1f10c1d2a4e14a829101fe2a4a54cc291152f0cac196802c952b0a5414885bd0b7e03fc2298a93843e00b2548c2f705fa040c109802c951f1154081802c9393128c4e44a8d84de1a2a40ac54f120212cc1d983b102ca1ac44fe856b021e08d440a4a8b950e150c491886f15130cc4350498d89de139c08780e513192a1e351869f066621ba542c63906821a8a541c4c70b720a5a4ccc4990996161246dc61f11b5120e4cc856b0ada120c073881e95031adc132868284531abc435810d0452203253fc4990d76163a53ec0250ec61892390c72109f529ee098851b0ad929e607f808694ef040c07b82f894eb11142144a738a7a235a538c21103e529b607e814c895f0ecc1d584ae836f16445378a6d142206da536c8370e8a29b20dbc9b7101a06dc10386c49423068450885c893371ae44cd4a6f82f229b60b9881894d705d4135828694d3047404b46638cc6162a533c31102fa0a2a532c31914c7145434a4a618aae1ac252fc3890cee0e1252ec64d0d5d16561d385950b5d296e1aa881e94b313e423e8608821b042c08686b094af09b43454a5585860a52528c23114a1294e0b0815705052946112837488b7116c244445d8ae6117424347f787621fdc45f4a4f865e0a5a526c50f0d29292e24e850f0969268618889a08407080c1ba4a49862604c41bb4a458a3222f2520c1ef05f928f623285c694730c541ba4a3783ea0bea4fac31313e928ce358886b0dd12896502880c942b140c34a4a078ca61b7a4fbc6b70d41278e30f89e313cf10ec348472b80860302190c3210d961caa44fc6b7113d275e1c9840e863f1b2c395831e93830c8c17a49b186b2252a4d3c49d096923ee1bc80e706e922ce0ba8a04915f0c2c34948a583520d8c15348a382fa0c44141484d83de182a2d2c6910d16169425948458bc205ec2d6483b824e048417c4707939a1c1c0bf48178b2a165c35f47f78d0a12da3fac0b70166045c0a747c78c5618223aac3b307562062390c47509fd1c560be88fa8e0318d4319802c8deb020c14946f3867e0d0401646878d421a7c19f83411075188e1988333124a00b4229869e8bf7033c27f43e9873a0fa22f8c2f704260bf2115c22b02be07722bfc1930b79155634382828a83046c0a54527885e0ed2257c175102d122e18d845f8c421a4a220c59704d61a2a218c6c506790ee61678894867b1194089880c80bb017413682848613260c41a43078aaa222a026c307009a0d5c1ac8a150a1e23da183c04d061627ec2b382b311ee1a4c4d8822f0eaa28f4520888a85bb0504046c25d007901364fd804d011a1fc417f82b313ce1fb41a8833d0f89076e31d869e817b1554356408d8fe2076c1a889d113ee09a435a834f148e140c2bf852d0a8621a404687c7093a02f44ee868b134e1f32046c6b50119076e35a835103b622dc3e141db8d6a0d3c523857f011b0e2c1318922809b27ec046804c827305ec143408d86a20d3c13482d70566023417f88bb02721f3c3c186bb0292) (ReplayFast.packedGroup 6 0x258a605c2fb1813035c0074beb83ee2f964bb88a88247048c01e4bbb90460cc44f2424d83ee2f8c5e2824d001a2f945f5424d83ee2eec294824c980b11f42b1424d849a16dc0fb8977097a3014603c5e71801301614d829497d7002c2138bea97df14bc0164bed91f21fc24b6c10112d92f8e1a78bde977709340fb89778bca22b24b6c103052d0a8e23e803c849b2eec0fb82a309e209340938be3167214a4093896d12ee158a5f1c8a9001a2f8a151cbbb03ee11441fa8bed07f62fbc25e83bf0545300e109860e92db079c4b1c96d00790a8e59c85330a5217ac4b1865d0cb60a8c5fbc36500790a8e5fb8bff03ce0a8c0c48c0193f61ed24b1c96313f22ffc5fb836300792ffe091811f17fb01640074bfb86160c143ce4bf98f7621743e54bf1906a0a4a5ddcbbb17e12fde1b586bd0477092411d4bf197e22fdc1fd81f70ba214cc2948b39097a17ac5fc8bf308a220d454f4bf9869e1af45fa4bf783ee2fb62288a0b17da0f4a5facbe70cfe085c10c8261052e2fce4fd87bd0f761efc5858aac97e30d3c44481f717df0d1c4548bed80162fae28080f7023e03625f4ca97052d2f9e32586ae83ef2ca40fb8bbb178a25ba5f2c12717c725dc01e496f92de00f25eecbdb17ba0f425f0c4f909f6282c5e38bb497bb00ac598424d849218220fbc1f7049a2eec1be4b83807a11d45534afb954e003a1bec82517ae13e2126c34f11120932184c2c106120a42126c1f715f60d8c0fc824d17ba0f3c2db84f91706244423b846b17ae0334016841304c60df41104bdf94ba1fba5eec24d069e222427c85e517b711141cf83d0976320d414b4afb97762ec457d836a976300e44888bb097b309a418082e4979329743e640af815e0b52126c24d03ee2e0c06b8bc917af0e7c0074b0b96161e6a5e5c2c10eb909365e5834f111209325eac5770af219fa57dc03b15f52f4e326880497a32e845e7c3fb0896126a126cb83023e2f1c27c8445073e09320cdc19b04412f3635b867e97970d1c5e4cbbb09f12f1e02a8bbc97770d3c444434987f6112c1ec4245805200ac1a441f7848a07dc5948b54964b0624110424583ee2ca401e824110e609142db816c848b2f1401b8245001a00245c180d9177a00a4126cbb507a509160fb800d049a2c942db8245007a035409384fd1222107c5dd4245848a2f0e0f5816c964b09340fb8347164a049c5aa4b2589fa03545aa424d83ee2f0c2db824d12222f1401e8127178a2c9401e4bc584920904305424d849a2f1c0938bc4978f13f40648bc5807a21cc120816c978700341eb8347005209325d9c6bb0cfd09361268bb1824e047c27e424d80122ec20fbc24d176607dc1fe803900121c845de84c297832ee4042818900592ef607980d883ef00e4126803b00122ef42db8bc108ea11f430481f6978325bc01c803b001207de39080d9004e07dc1514bbf93f61efa5dec039049a003400483d3005203643904bb587fa130a448c26911212ece0068bb51766105c5ddc5e507a12ee641a8bb785820a425d9c039049a2ed400680090bca2ecc1e84b97972e1f8a5dac24d00720d1c004800d07ae2ece0148bb181b213fa126c72105e609342db82a2975716bc3f64ba597362d8e2d788b10f5605ec3cb424d869e22241264a0f859e1bd2126cba50e420bbc06782f3001a0d3c1d185d109f2105c212847708d60f4c1fe85eb049a16145b1816f1755093601683a30d4e0d3c261835d0d7a19fc1268217141e2eb64c38bad175f29744024bad8d5e2ea445887cd04521eaa507c08315320aa452e87cd0ffa283c3c04bab97361abc2d78ba98c9a20025d2c34f11122e9400685e507a2111454d85b70ba213f4179816d174f06745ce4ba5801a0f5c1a383d50056112c2f584ff09f20bbc2ad847d00761a9c1ae8ba384ce2e8635e867e973f0a4414b82c501112e7646e87ee973716442cc880085470a8c0b64b99834e05b25cbc5190ff52e562c985ae9727204434887c3172314643e44b8f866600b25c6c02d1717107c4bc4b23952e2c8a5c4c02900560d2a51ac5d315b51cc635c8a350e612e1e0d086518ca217220b8c6bb02e12e161b1838c97071c8448884fe9703131c02d828496ff19fc33c8237041e179c1334b67805a20d45b348a1893222825bec5e70afd02fe0c78298817702ec05f4b7b8e3e089a5bcc4c7014a12fa2bac5790aea12fa5bbc093054d2dd618a8376847708ec33f4b738e121b5a5b8c2ff10912dbe2138b3088b70fbc22d83f296db00b41e784be83730af400881b896d7133459a84c296d3063414a4b2d8aba2cb2503c655140d2d9e03f829296cb143c2764b63805a2d8633b866d044120d619b8834935f12744d74a3989f613e406789eb883e00b2114c31514720ddc40888bd040e08a407489ea96bf0cc44ab45418f020aec3e642e78b1e15042c2426f85d60b9c1378271061e0c3440c4b5d830e16fa5adc18505212d66351869f0c821bca0f6c1ed00792d5e33a858896ab0d9c01e4b53864e0c940164b5186662d3e198802c969b1a8c34f833310b52a2e35a8a8a96971e3c5a4c2b90f892ace1068ab2840708241014b478cb62d1632e803c9687182430782430cb600f25a0c5d30bb61e5259fc20d063d2cf62e9817d106e08341414b3b8b22174c2d54b398a6a14c40164aad8b262ab2549c2ad00b9)))) (q (q (ReplayFast.packedGroup 6 0x15c1be89db15f505b60f2816c92772f843cc41eb8d7625aa0e2c1e5005906ae0f882fc823b015c0fb81ab023a114425e8b39152e24ec5f4411d80ae06ac08e83fd097607145058aa703d5224e1918a0e83d717b40f58185001d07ae52a85ec838b16dc1e78be8823b06ac261807d001e015c0d581f7110e2a94261808500fa2aec4bb8a9b088a13e459989330792006c2f684df089606140f5847d023a0714449829103962e820e2c5ed06460a345d081c5054d25de2db83cf12fe2a5c4bb4abb8356015c0fb84c3157601f45528b43141617b400d8bf509be156c00781eb830a00f40f581a504b60bd414681cc9687130c03e808507922a6a55dc07d010a0f3c54dca97005a25de17a857783ca003a0d5cbe5035508e628c87e4835715dc02b834907aa07dc4bb85d1035617ac11c48d997521ab211cc3a3154e0f5c0078a9b005600a46128abb110e2a6c5a186bd0fda2a9c11c8bc3173d08e601e88d912fa08e433f4bc380762e8c325847d09fa0bc40b6819d14692d0e01c80370cbe2e8a0d5c57700ae07dc4bb83a30ba22f0c5a181ab184b2e6c60fc16f175506ae02b81f712ee2f0c55384f90ab606aa5ebcae5103d2f0e06a855d09f923665e1803c8aef015c0fb89770bca0f44014802b11b22e3432585768357003c01e81eb035605b255dc32307722aea4bbc445068e2a5c2db82f505ee2fa406b8aa303ca2f5a08ec11d012d158601d8560915b00e45e341ed978a1fc202bc05703da22b42998976915b07b422880570b6e17942f388ad097a140c2948c1f0fe22fec47c829697f71a545fd879b117a1eba0f6cc2503da30a64558c26981b30343da4c2580ae07b42f3869f0d4e1ad43d284450de630025e7c8ff0f3907b602b85e703da16dc5e783cf184a307c613c7ef0c9a3052612c5d109b6159c3f78bdf1847193446f88dd0d5a08c423281130dd1306e3d883510f812f3e02b85e503da2f6c46cc8d90af52d162a68c18917315342bdc9ab0d5915de56784f883e71efc3dc85190f650476092811d09f907b602b81ed14b20f3c2db81f7179e07cc5a2860b07f6308c2b184fa83e729642bb86bb168a182c1fd8c2309f607cc209821304c615ec1c541f383e6308412e8bd5098515de52c8b450c160fec61184fb0aee130c45c803c8aef15e42bb8c1a98472f2c611897e983b033427d4bcf80ae07b452c83cf0bce16dc5ee8bcf183a307e5dc8c00983b2f7435e8c1718372dfc3054c178c9630563e288ff0f692f762ae84fb0192045433286670b1507b602b85e517b62f74304860f0cb6137c0f64c1381022daa52cc42514b12fce0f1825784ae0882116c4250ab613e20efc2e905ca08b40ef4bcb819a003a5e2c7eb0a321f72592c38707160b4c4994a7f96e605fa4a4c4b701da12ca48bc053001d22e6454841f07f6182c0f18c2091531824121860e8c73109430446078352092a1e9c18302d90a760c78290849b0a4c0e48296838711dc488405783ee0a745e2824d047617ac014844507aa2fd427f8c1d0d4e216445c80570386247a126c24d0bda0ff414e8bc515a622ac353866507a60f244a486f301fe0d0c1098638853b09340fb83a3053a181c22888a9097a2ce448b823b04c6309c41a8a7f0cca0b041c34a7f984e27e45e54607853a09341d18bf309be107c1a38a0b04760ff460986690c0e29fc6138b25098529fe0a08a7e964b021403e8835005a2c940074c13849a2fcc26f8a0b07fa107c11d83470746032427d8c1f09852fce1268c25047617ac014802b088a305c5fa4bd186160ba21fdc1ed0c150f4e1a38608853b09341d18bd108a222a425e8b39122e0f4c11d83fb18262fcc60a84f50c0e309c14e800f012a016214ec18902da0a7414a4c15982a003c0698501024a016260ac1e70c1d2fce35e8bf298271af45a38bf38ed619fa5e8c24d182608ec2f58029005611141ea8bf509fe307426f88b900122d1c30681f3098600ec12d8bd517a1032606480d317e5304e12685ed07fa306c1e484c3183a3094609864b0c0e199456783c90ba213ec60a8aa300aa003c600818902da06743e288ff15b61eea609c3a31826307e2ae8c1f184f27ec3dd87871616280a612c24d0bda0ff460d84c3183a10941e48b450c1607b46108c2383c600f2610c02d00f701ec0074c1f810a01f45f9cbf30059307627c812109fd306e1eb8347005200ac27c8c1789fe22e40048b30982713ec551805517e727e4007424d849a2f145f98c12824304845e34bf38a9a1ac435688ab182d070e2f682c314aa070c153424d849a15341d185d117e5306635886ad182f19345f14bf38d5a2ea45e982a391621fba126c24d17ea17ac15186bb122e3052151cbf5160a0f242e88bf3106a0b0415184bd052530561fe83fb0b0909361268917182713e4151834698231eec1a887ca849b2fd458283fb0d7a1744151850304992fd650583d308a213e2126c4bd16722fd41268c0f8f7e0d443e74c0d8c9a23fa5f1c7bd06a21f325f0c17b0f592f1629988a8922f14a445442a389f22f8401c8910849b2fe434a890b122d07de0fb824d05462f8a51bc367146d0a8e1cf860f178a202c1798501024e0a8a5f5c1e90c1d258e23f803c8477179c2f583d283ef09341ae81f717d614cc126852916721af411d834f06d2258c5ef423b80762f3c11d496383d2) (q (ReplayFast.packedGroup 6 0x131a1fec503081213e20d2c0d7104a17c417b850116720f5c08184470a9505b61eb858b07fe162208ec74f023a065a04bc16d012e179c00583fd0b8206542a68889069e0694067832d05ed15de1678b6687fb1da44be860a82db025c005816d0b8206541fe80d51472140420f836915210ff61fa837d007905b604b83f506fa179c005816d0b810d1e32589f882db1d3c305860f0c961abc1a7841f0e9e00f406a834709f605b453b854a87eb197442643d78a562fba1bec4250cb618221a3c0d5023a2cb218dc3a905f9042e2818b390d2a15b40fd810a812f22e404b42578a5212fa057c31b1431025e04b80af0bca002c12b828d167206542e0428d897e131c04184d884af17443f8828d09f210243f785990c9a17f430e8256851b140c59c869103f61fbc12bc64d11be237452e861b0fd61ab411887a312a210c20b6c4fb05f2087459c4097815e002c2948853104a13e425f84c701aa10242668097075217443f785990c9a237452e8603033a0d3c0ec82a7051a0bd2057c5e50bce17440b680af04ae0c8c1ae82c11542204c17a88950526297c06b8195031a022405181f5047f08fc15342578fde193446f88dd0fd61ab423281ed0f1e1f743e987a30aa621a41ee89b683ef00ac58440af8bce002c0fb85e702da002c3f885030d2a0bfc12b86bd015e17040c6834701ee152c226837d05ea0d3c1b386af0c962e8a1bec92716fd095e3f881ed04ad0d1e2808447152e079651b82f682db05b42f285e700160d1c0f5849716a607944bb84fa8693104c016434782da179c00581f7904a170427c84fb019e07dc0ca818d005a106c00741f78e9e07dc17a823b869e07e64c38bc90d5e2c7c52e8229100907de10e834c82db14ac297802d0bce002c0b68b5303cb17041ae819515ed05b600585e70a5614bc057802c823b087417c40af8a0617040ca874f043a0bd41a78baf069e29742bb408b906a088202bc03d01aa1402005c11d00ae0d1c0b6845107ae0df40458501001614e405780d9006e14b441181e5103a084c4f641e587b217ac1eb800d074617445cd81f918021a1c3798c1f16c102be08e8057068e05b4228837d0116140406a882306620d241fa81f70d4219940f282f4811705b4228811d00ae0f5c1be8b050a5e0d1c280800b07b20ff41a485030116036408a858d0d762962045c16d08a2047402b834706fa2c14297802d17d60f640fb83a30ba217ac0458b5304c61aec1c382c1169d022e08e816d08a2015c1ec85eb068e0f5c1be8b050a5e00b45f5800b0a0607dc1d185d101162a5c17a8211173d022e3f887c5174a22f43d44057823a05b4334852d0476015c1e084d308a216dc006839f001614e41be850101b200dc4558115160e07dc2f3801d035a0a9c405808b015d202e3798b9e8cd308ec02b839f06fa1404005816d01ee036408a811d08a200b400685b70a0607dc5d38953101620743348213071629625d3c50101ee036401b8451005a140c0fc8a5904c62fb41104a598fe21ed442e87c487a316041c5423b8b6e04741be816d08a217945ed83d100160e7428080f701aa00b452c823b0662279433a866503ca2d8252cc5b7152e2e7a2bbc7ab117a1f3211dc11d0bca2f6c0b6845106fa140407b802d17d6035428181f709b61fc411d82578f4622f43e2423b88a2152c2b3802d0bca0f441ce8bdb0ba21aec1318b5304ae0e2c01e858108fe192c3f78c230d5d07960f08962823b05b429981e51672140c2bb811d17860e7c4058beb182d04760b6853303ca11440fb83a30ba2015c08e823b14b22d3e5cd87ed174a2e9a52ccb3903d229622bbc16d0a6607942948b3906fa140c0fb8577073e0efc28085ed169e2f0e3f88b5795361a425a7c263103a1e941098b248aef05b459c845103ee015c5a982f705ea035c2bb41e582da14cc28181f7078e015c0f287f1157723e417a4a599672183c27a85f083cb0f1c59c845103ca3024548448396a60be2085c10b09050df61be88b893db1e94350437d86fa202c4bec64b159d0df60b684f308a207dc5488056847308e43fe42578b6e0f145a98257005905b60b6839f06fa13e2472c7950fae27b43bf458796ae161a303c25b0c0d232e13282c70709188e3d0817b0f1913de35383c3169d0f5638681a284af078412b437d82da0e7c45c82a389be2964454803c834b23945c6416d834a05b402b81f7054615341be88e50c110df627b82f6854706940b6805703ee0a8c22284f703560a8c27b82fd06fa07a4092800f005a03fc02c437d854613dc17e81ef1706003a151c4ff05e2183a0d2c16d00ae28e40f484fb01aa13e421281f705ea209410e800f125625f401e416d86fa2aec02b81f7074617440b6854d13b613fc26f82a30d1a2f0c2f5823b07aa10b435388590c460bc43328677034a00f422c8b9b0d621fb42d785ab04161ab411a864d0f9a189c1aa88ca834b06941254bc382da2aec08e85d10a9a0e8c5cd86ad11b22c7c2d7817b175b19343cb42a395760e8c2e887f105461fb25a1c69315371fb430a87ee82db015c1be8abb023a07dc1d185d117ea2a6c2f581e505ea0cc410e8325175a2d0c0ce816c975b2e6c46c8b63174f24ec2d74b4397362eb435585c895f7069c1e94abb8b6e0df402b85d111722a6c553cba702d92a6e27c84fb088a25de067802c86fb) (ReplayFast.packedGroup 6 0x1b143a5851f090e1a5407385729163287c39fc5d107d61fac52b85910aa2154c458873f0dc529662a88553101a1b14372c51f06321a52311c0590bda1b042c881f911e2188c13a86e50fe1295e0d0865915b528fe1a78c0f152e0bd449b82f703d206645518296914310fc2d546e5893227b43ee89e70ba22b942b3854d09b625dc357886b0c961ba4086816d169215340b686e50f8905b624c86bb02da18bc209416d805a051c0b6473d83d200b2372ca1f0ba216441f58ac906f20ddc36286d3060a1cf445089cd0d161b94022800307c2172c0d885ad0d1e12d251bc1e913f2286640e800e93db18b420f852b08ad27a618c8ad10d29279e30f89e71675188e3f885d10c46136c2b3897710d60fac3d189e58b22201c50f817b12fa16bc36286d30dae0eac39e88a1139a295c36349778b222b94355811312ee171a311c5d115ca12642c8854d07d61e8431182b3108a1d9c4f185af0c261ecc482864b0d5608a43e186bb0826275e1eb8a3893a3208c51c49c58a5a2ac24dbc41f08ad26261288ab892fb0c74563473f8e7e22824bbc4650dd125d628e861f0d2115c601286c50e9a2034243810d0ae1095e265825691e317441d188f1001515be36284870a3e04c42b7495384222bb2494caab0a3224243a98b3f0d29249e5648a5a83f307e43f748d795661d1245cc2b90aa615443558353141a22c4371874502f2081c10686d1037a1d4400a48b18aa60182450c005033e0f842e548078766187c2d5427388c2275a0fcc1f900b217b42e886c104e61e3a170caad1162242c46888df15ca2974104843b01de10c2139c93904ea2e6c1f584db11ba237c52e811308ca067c0d0864d067a1b8c17087110e7e23fc1cd82730d150b860898465034200d4371872f0e7e0d6c1cd82e10d1509ce139802303ba27a21cdc46507360f82170c27105c226dc1cc882884e71c4c38882728d8301643f642df8d76052445041f980b22e6c2e881f90d1a0b7c40087ab0f2e21140bd82b30c26002c2d78807087a1f941d585c90f9a1adc36081fb13a2208c3de83290d511b0615986270eb61d8436d806b147e1b0414345c982f60acc2d783ab108a10f450885c90cae235c1aa88b891af0acc36f875b0c4e007c59e826d036d22e655986270eb61d8436f86db021a0c4c1bb45c982f60acc2d783ab142228342e385c90d5a1abc2328113067a26dc5028a56900f14cc26386a700b62aa216fc1f9115619340fc80590bda1744356854d05be14cc49484fb0cda002c25f84c7099e0ea216fc8dd14ba08c432686ad11be11944c38b9b09b61fb416f87850f3a1e8419e8a0d06a2233c3888713140a1a2c139c2730006103c2fe86030c3208aa16fc2310226119438a82df0f1a1b7c01a88cf0da61c3c0358a6b03450b7e38a823108ca0134422817b100d07e602c85d103f20db416f8803100a1e645e987ad0d5a28d40d088b911bd0b7e0fc836d00b217b42e882df11ae1fba482c6ad0b8e1abc19e83910e6a0ed246bc4a917360fac32688d716c62ab448588d1105a10ec10480ef0a4e009439c48d78c9a1e543d486ad11be2e1c45cca5d08ca044c026872c85bf0b7c3f7483b8cae271216fc64d17361fb430a8b63155a242c468862305fe17fc25581d90d1609dc16f879b07fb0d7417a41f980b22e6c2e884db03f20ff44018805181e1f3c3cc893917a61eb446e88df12760b5c1a98715108a1194403c33d0b5e185c3888713072208ac207882887fb1fbc02c864d0d5a15343f6890b07fa20b23b4c2b905761db2302c07d098d16ce2d98195104626222d9c21d0c620634379841f16610fc63d988ff0f85025e5e7879a80b301642d9863b012e0fc430285c1032a06344118b311312107c379460580b218ec04b8c2887e301641f8863b012e301a1f8c63b0a5a235a16cc4cf100d0a7e048800e84770c2c45786130c0901662d983f105b218a42e0823b0f6a0654314818d1662107c01684270ed21ac42a68bcb001e13ec03c810300b20a7c149476986a218a4598841f005a109c00780cd00f2016414f8293066e1f121ffc08507fd0fbe366874d07dd181617186af03b224121f8c23b05b218a42f385b30f6a1e3c1f886048eb30c2c13482e28c0b1abc02687a28ab30acc15e876e87e3192c3b4860a87df0fbc1f8843509110b663f8823b0bce1e3c2e887b50fde136c326859911be29745c386ad08ca0b6434a8693087e18741ac86cd13521d6428f855885b311942cc864d05b20b6c420860308660e6c2078713145516ce2d9800a8b6b181417d4215864a085417a423b812e16d431485e70c7e18f444280cf047613ce5a98878847722e4067823b12da13ea11dc23b09e519de59c84fa89e7033c17b8a8f09f510863ed87d10a321f5208ecb831049025e0058097023a170442684210bce19943a7860a88432eec34f411d8bce002c04b85c1109a1d3c545811d0316059c411869f0d4e19d43328677066600b422b841708420bbc27d81270ac5108617e824b01aa00f208ec5e7012e002c2e0884d0e9e065c10e86a7155e1084007883b09e625d401e83670239213644381951045108600580970b82179c2e88197043a1a9c4f286750cca003c0cb821d0e9e1084405884d111313d417d484d86ce015a405c197043a2bda210c42108fe0f6c46f87ee8cd32a5c17b43ff9672))) (q (ReplayFast.packedGroup 6 0x39c025800b01e2052c4fd80e7003e0fac358834f033606dc5828bbe836f039c0b6419b8f7205b65a988b882971744005801f07d620d42f785d114ae222c358834f0e7a052c3ff87bf14560b04184872314be260c0b7812b005a20dc12781b682971ac444589e7143e052c50f89e7111624242b8414b869e1cf43dc89a901ba0b04184802d0eca08440c48a18803f0fac00f87990f261e240a5876d05b2261c35687850cae196411489e706aa2a844a8881e803f12a41f5816d13f6261c35686570cb2007c3e4879d0f9e25444f1848b0ae1007e358834f0b2217bc1aa880d0dbe1bb4391874b03361ffc3df87ad127621145018313087a09b445c862705fe007c1288a6704af1d44037419b93ce287c362856f06321e9c34a817b01da0a2a0b6c3eb05b2222c358834f147e23ec4f38a1f02da1f2457687ae82db271c3dc8771029723b4356851f0a3a195c32c8aa10ae103c6005805904ae17b2025c0590bda07e4011804b01cf18b420f8495079214c422b404b83f2008c2a6804b0c5e2ce433b8aa30b2223c4263404b80961e3a03bc9e715422b9452c404b8016164402c85ed03f2008c2a680770ba2136c52b804b06da03c407386ab0b8e1fc450f89e708ca044c01a872f06b62bb437440e78d5e039c4fd8bbf0f361ee450f89510aa620ea073c6af0c96295c2a684b10a062ce40fd87f110d60fac4f386950fd6154c40686df01ce1b12078cb5301e2192c24386ae81e32d4c2a6816d01e228e413181e913f2066a078cb5301e1012e2e88a5700b217b40fc80230a9a01dc1f5804b0f9e1f2450f89e714ed012e00580590bda07e4011854d00ee17440a5804b0c0b1aac60a404b85721abc46b864b009627ec5df82290f35012e2a684a90bde0fac16c84b10a06012a258c4fb156e181426380c91779012e15c8a5709621ffc3c1809d009512c64f3885d14b21ee2243c34f1171052e2e88a570b2201642f681f90046153403b84a907d6052c1a786ab11722a5c3f88a1f13ce241452c8a0302f61e9a0a5c1f900461534357864b02962c8459c416d8a9a2a5c078814b904a28dc51c40f1967207a4444860c80ef132c29488531332161c1168ab70cda199435d80f1022a002c0a583fb0982018603b800e8047008c02c81f90bda05b4315800b09620184243485196a22b52243c6b111560d3c5848c1080c318ac00584b107d617444e280610f1a1e4c2c886ad111619641d985030a2e146c311857113f607ec3c38851005901864e2862b0016174403043138b22211415c82830556280c18989be80c312c403089df138e1ecc358834f1611018625883eb00c21ab432c848680c31ab432c8060896318ac20f84950a6e115a243c88b0b2218ac56383b30a06145c28d86230ae21d140bc820d140612c424385c98d6e2c4a243c98705161e721d9c56d0ad6043436f874b090e0ecc21c85aa80c31ac41a7888b0b2218ac34685ef07d6271c1aa85c9157201845a4841f092a115a5a4c6230f362c2645c8b5f171d188e37986a680c31b7c36782b90a06208c2b688ed03f60dc400a806102e606f20b6c0590fda1e3c0b6802300b217b41f585d10c461f9c3f08b0593ce242450f8a57111615c257bc88b13521ac2576ca23135127963dc8735861e26a2311c0230d5a192c0fc862300522e2a311c5d100b217b41f5802302da188c39a86ad0cae07e43f886b1069e279c50f89e512521e9c39e8ad18f72286e4d4873f8a46286a39ac6ad0cae1f3c3e489e713ca24a2311c16d004601640fc85ed07d6174452b86230fce1f8455089e711161ac41aa880d0dbe1d2c2b7462386da1af435686230c9600ac316841f092a2e8c33f82370c1905b6011805903f217b424c8aa90e6a0aa415c816d0aba156c3e286bb09321ab4358864b069e204c0a3808d07191cd60fc80590bda1264554802307d6174439f855d0ab61cd4356888b0d622b4432587e70f86279c50f86bb102603744d487b3019e13ca409c95906911cf641a873d10252b46356888b0d62192c1a787c5007a1aec12e8b0d07161fc44f288350f451cd63ee862386da16442f786b10e6a287c311473f80b207e42f680230e7e05b624c8aa90d5a192c0b687c491f72a5c45cc2f70e7b0bd4067873c8e7f17444e38a5709322aa439f87e70f66279c50f86ad11161ac4325834f06aa203436280dd12b200b44fc85f103d2035c50c473f86da17442c88499155217bc39f8a1f0c46235a39fc5d109322aa439ac36d14ae16442f7888b0d6215cc311ca3f0b921eb22b9c9e7124d008e02c81f90bda1b0431180230f1d094e3578659101a1b7c362871904a623ea011c023057222ac3e2402380461f720dbc1fb0c4d06c61a783510f662d7c4e8409d82662b742b984351675012e2a98a570b22154440687230e6a189c3628b3b106e04c41da83910b8e172c35581b106f1008e2e88a570b22271431583eb0e7e007c011874502f2081c50181bd075622e456385510aa606dc36f84a10d9e005402f84b50ad21a2c025809c91731d142c8868d0bde172455988b915732ae43d3473f938a1cfa563c8ab0f912ae61a783510f72221c5af8822955318b400589ec8c47188c3c74aa18c4222c618b86928c47188c3608059116217b2073c74b01ce121c2b948b18fe2287c4f385d114ae0fac45887e114ef15442a9880d0dbe) (q (ReplayFast.packedGroup 6 0x33403b81c70d2222bc0f9407781c601dc3498691061a108408f85d50fc1047e2a885530a3a2f5a066c3d70289022e360808b0016008c2f7854d003e17ac0d785d1023e03343ed87e70f7e164447181c70416038c13a813b84d205d40e5868b139a10fc3ad862681c71f9c3ed859111c6071c10583b10f7e17bc26d813b0ffe15442a980e3132a25244de40e38d121284383815702b22b6c355865905d60b8c36c80e3142d04ee3f387db0b22238c10585ef09b6159c0cd83d3005a10fc06e89bc823f2ce433b84f9083e2a8c26340cd8046022c0db854d003e17ac0d785d10276052c0bf850303e60334007811f020e05542a88a230a3214743d08ae50dbe122c369415589b605541348977047505fe34a8691041a07da0a5c1b7001615340cd83d7005a30742a6817f001d04ee04580230a9a007c09d814b03c6033627d84f9019a27aa0f1c5d10bd609d403b81b7035e05542a8855303da17440d785eb036e09d40aa8a230d2a1a44106861f17ad05fe595811f86fa047c01e41558faa1f84007859113ce0ec40aa88bf107218840bf87070e1607264a486da80ef1ec43d981f30baa01dc34a414b803e008c04581b70a9a140c0a5869505fe078c20f802d020207244b641e38a02015412641c983920a4a0dbc00d16dd052e01185030d2a174400f85eb04ea022c09d869100ee0c3c30f820d029615442a98bd682971f543f0800f07621b4c0aa89cd096501de30f87b10f661ee41d88077097203ac59f413b801615340cd83d7005a30742a683d7156e002c0cd802d0bd6003c09d86650cce05162c2858b028a135a09dc37d030a17ac1fd813b0b0e135c03f8af2823f19741fd40d38d762152045c00b004617bc2a68059003e07ec06988030f76047c3fd85511446022c0a587a911ee22bc28e8a7c82971eec01581fb0296140c28e84b115da2f9a0a5c18f03c5022e02c87bb10062e5c04588f70f51047e3dd81fb0bde052c3f1811f0f5223dc457897d0a4229f208fc7bb04c2047c55b835b036e1f2a08fc50311f22fe435d856f10a9034e06987f081b3109c1d088e712f1034e02c854d0046034c0a5800b003e17ac0f384fb051a036402a84c681b313ec55b8261004e00ac00580d9001e032408f8115030619941a2838d05a629e426341e780b2153401180d3029607ec00f85d10a06079c0fbc6950d22187c0fc85510aa607dc1878bd683f31ee447b87a683ef07e43cd41e7831e140c0f1c8f915e1052e015852910a62adc5ee8bc7166d034e011854d0296007c2f581f7156e0984013802b03ce003c27d84f9160e034c2128b4712de126c4528ba0811707dc55b801f04c200ac2f5818f044213ec27c80d3084a2d1c4b7849b03c6022c5d04221801e079e0f38afa836f160447f8347001d052e0a58023003e06dc2a6822109f608b4069803d168e078c30542218a9a2adc13082210d76003c4fc837d0cce1974587858a84430d1400781838306079c110435b831e00ac41a835b17e625ba0dbc54d156e17442c0800f03ce06da2c0c18f09f6015452a414b83f6008c2f7801f0bd606bc2e88503029616040e5c7db0fce1eb42c883b111c612cc0ba84a1093e1b1c4e689470ebe1b3c25c862700d2072a2c0c50317f609842b782610a062fec35d869505fe241a2b7c1410b022d1c5d9448785a605241c7414b89b6174400f81af0bd6008c0fd856704ea0f4c0c7826111f208840f1837d02950f4e3ed87e70f7e16441d888e309661a24383815702b22b6c35584690cb20bac08886e8829700f4083814a86b71aec0a0885482972b94374897710d5008e2a68059003e17ac0a586130c5e008c1ad81c710050d6e30986910a0628e20e3c7db0baa1f9a0a5c0590fda007c2f5814b038e153401181e915f61534011826103d200ac02b800f01ae06945578501064a109435e849b0cfe0b661b48b4683f325445eb41c78a9a14a4429822d01aa07e20a5c5d1003e15340a581c705b228e2184c34f05f90b662a6805705b207c40f7835b0612152a1adc101019e1404212800f034a2c4401e42d986b60b642a5435b819e040c17d4057884e0df41fa8056862700a45c64309883e223c00742d9883e183a16acb230059071e0fb8ab7104a07a400781b793f20f4c3258b168297002c2a6801f0bd617440a589d70b22066c2a681e904c220740db81c7104a2bec00741f987ea00f20e3c1e9103a140c0e341b796a606da0e3c1c703f606bc3ed87e70f9e1eb447183b1036e0abc0ba84b305fe1a244e6894713ea22ec36786d30397004c21c83f2838f23e40dbc221155e060c007414b8016052c0cdc49713d9052e0a581c703962a62078c32b04c203c20a5ca9713ae03c60f4818f0441039e54b85b480a70d4c4934023967228e200fc6c100b217b40fc802301ce007c29988590c562b4c00586a70c4612fc26386b5099e0ea416a8a7909f61c8400480530ac61584594804b835a0a9a00fc0590bda07e401180e7009603c4317866d0cde256459c814b00b217b40cd89fb0c2617442c882d9036e23c400f42d98f3621143c341b7819e0c9c43c419b96720ffc0428bb48297132c2c780f911c103c62e880590bda07e401180e70096002c078801f02961e643c9819b13f61e1c5a9835d1171066e1f5890913ce2b94445857103f60ffc016414b8ba201642f681f90046) (ReplayFast.packedGroup 6 0x2c2f585d101b1042e2a684f9083e109424d862b0c4613ec05c8ab701ae164402b85ef0d1a192c35584690cb2032408585530296238c45f820b0db21b3440689d30de21d8c010414b89f602e43d987a104d22f6443386a48277164447188bf041604964e9802082171ee43d3803d17b2096c5e687c881b3035c2a6859100ae140c29b853901b2042c35785c715b6044c1188465023e0ec447184b302ae289208fc34f023b06c407487c28217208c13085030b2218ac2f784db0c961aac234865913f2042c2a9882303f6140c2c8868d09b61b64366880d0de21d8c01087b3001e00fc08e87a104d21a2c25383a707ba16ac1f684850c4d047641181fb0a6e140c0d786f3031e22ac14887c305520b44129809d0eed00862c883b111c622fc25984b90c4e12845028021090a2b740ba83f3013601b2085c7b90fc21ba41d888e3022212cc0b7868905ca0bac17f8b1881af15342c880570c5617bc3ea87d10f6215442a980d709f2107c311879f04d21a2c08586ab06ae171c36687410735042e13484fb01721a945ec82b081af1ec429b882301ae1abc1a78c1b01d3213c163889e81af07ec2a985510b221a3432c86cd101a1d043b180d70f3e09a4345839b140a21d40ab8ae90b5e10f431340d78de6022a02bc62b00ae2744198826103d2060c60540238046035c2bd40e781d2089a071c6210b5a082434940d780b21fb406b813b01c617bc011801f0bd6039c085859111e20a343f8888b0d62279c08e81b70f69042e35686b1046a222c08587f0823b1ee40e487a682172ce40fd850313ce042c4f2869481cf035c01186b1069e1ab432580e3003e039c08f8c0e81cf05542b386b1069e1ab432584a90bde06bc26d859111e2039c08f89e711161ab43588235023a072424581e70f5d04763cd89c70f39039e29484bf098e02144ac802d096209845ea40d781ce052c0718023003e17442c888f103361ab4358864b069e24ac00780d7034a17c417b8561167204740bf8125163a0d320cdc42701b2033c29a84fe82ff17ac132817f097e13641698b53070a029c263417f8c5a107c59984570c1a0bc433a8b248297038c00f85eb00b201dc59c814b0519039e0718023003e055407387f10d5a1ac432589e70f46122c1a781550ace12a426d88b905fe1a4c34a86130a4a0374590802c8297002c50585fb12b1039e03b80e68277008c00f85eb0fb604ec0a5879f0f6217bc44581c8829717ac3d8845f11161ac41a78c1b02961f545118aed0a3a1d4a09dc01f0bd61f6c071802302761e7c0bf87d513ce122c4a887d511161ab432c857082ff17ac3cf87db0b2205544f388f1091614a42b3879f0fb612a40d784db11161ab4358864b0cb20d3c25f84cd0eea0ad40bf87c104ca1aec5a9838b0b06051c409417f862a078a09dc5eb00ee2ce4073862d02aa002c14640e7967223ec16a802d05e60ffc073800a823f0b1c13285eb02aa1aec1c68387028e05040a4802d1026006c10e8491039a06a401e40e38046016400f85eb035e174408f80e30fda17bc2c8817f0fb61f9c0e387bf0f5a238c105813a82ff17bc0cd888b02fe1ecc3d081c984d20c2c4f388f708be1ac451589a90e2203b4072828902ea077a0bfc59111160ec447189e7117e1ac4310817f14361e6a0cdc7b10fa21e7c4f3845f12fa2bda0a2c8db0d0a2b0a071c7ed0bde17ac0d785d10b22038c3ed87e7038e1eb41d888e302fa05d40e5843f0c4e1d6c3b089cd0391038e2c885eb0ba20514572888b01c61f74358888b13ce16441d888e3117e082c2b9817f12521e9a071c0e30fa105162f585d102aa2b9444586ad0d620514325819b0fb9079e18a82af03c722f41aa8525006a03a45bd419b869e279c2c883b111c622fc10586130ae605fc3ce826516a61aec5d982f5071612440f78b0e82ff25f40ba86d3139a1a2c0b6c27b096d05163e8879f069e122c2b9816d0f81047e2f7802300b2007c2f5811f028a200c3ed87e7038e1efc2c8888b11c6082c358834f181e28ac0a587230ffe272c3134145823e008c02c801f028a09d42f587d70fc61eec35889c7069e30440a587fb139624a20a5c15502fd051608f8275004617440a5888b028a279c57286b103361f843d981b788be2bb20cdc6b113ce164445f86210ae624a456841458296047c011801f02aa051401680dd11161ab43588659069e05fc0cd89e10f65066e2c889e7117e18844d4819a828b07ec44586ad0d6219641a781450336271c3e189e71435066e3d985730f5d051613081448297164408f82750046007c2f585d10f62052c0aa89c70d621f041a7817f84ca0b3435d8835070d055624b8aa882971f4421087d510ba201c4944145859a0cd435d8386823f007c03b80230d5a1ac4325834f062623ea078c32315dd038e21083b30fa901de31780f08047016400f85eb035e174426d8023173601dc5d487d7019a200203bc02300b22e6c00f85eb035e174426d8077100a1f6c5e980cd91ba237c52e823108ca0cf41ee81130dc61c4c38688c902be068a03bc0230ba201da045c18f15e101de17087ee8047153400f85eb00b2022c309866d0cde18bc4ac802301c6200c3f180cd15561fea011c08b0c5a2564317866f0cda184c011854d00b2007c2f581af0ba201dc071cb390cee13e40798a0b098d01de06e854d07b2))))) (q (q (q (ReplayFast.packedGroup 6 0x79c35f43db8006010c1d98165077b118420841f783ee1f320a7c7790fd623b43e2411581f604540a7438396a20bda14ec29d00590a960ca802c854305bc145425f87ba0f7c4074259928a1fe43ff85050fcd08ee40b859f0c49079e220826b0c4a06fe2d0868a817f08ec25b40a786ca0a9a052c3bd007a0f8c3a0409185a602441ed80a503ce0994580819d12361fb2052c0a501220fdc169801700ea029c12c80bf030a0a3c00783e3007a0e0c0df825e817f09941704091854a01d404882d3002e17ac13281d505c2059c05f409181220b4c03f8143127d097e1b285f084b3024400b82d3015a096439e828f05c102fe16980170c7200b400b849508020ef400740a5812219b405f813d014902fe048801705a602cc03a85eb05a6005c132848f03aa0b84202816707c6003a052c8a50079028e0a18960812317ac04980a505a6005c05180bf04be00f41f180910b19097e16980170a35028e05282d3002e01d403f80a30542245c12f840307c600f428dc2590a350a86006858c84bf245c1de8835005a097c1504741891a1002052c0a5054b17ac15242a183aa0a841c2473d807600dc12c81d510e60e1205fc2d3002e258420284030286112c41a80bf00591636007844f830a069c0e942a585a6005c152838384ca0752152c2d3002e0e0c15280ac87070b4c14a81bf0526072c00b813d070606a401e848d0b1a100423d844e8b1b114c3414277955a05d438a8593121623440f18277063a1a2c36b89c90a4911c6238847d0b19111e38085c1032a06345988447005918be317876b0cf51cc60ca85bc8e5f186c30e86d68e471e2415e87728e4318fc33e470b81860564174470781860ba2108c21103e91b56418819100590d2e1c3838d16a620d410f80fb06951b363d7899d0f391b062ec87d48d4b0b2c00b85708cef17a45ae466d85a625c20abc1570cd910ee0c685c0886b10ec21a856a8ceb08dc538466f832a27ba336c97309f5195612f894c8c7309840c781d6890312044754611831616f22fdc5d30bb21f5a2f8c13d120517562ef85e10f1517265a982f48b6b2fa4195821105f5161e50586108937126c17e458383d218bc3054219955a27fc3ec420f84ce083c10c82f48b0307a4380860e8afb04341bb457380d20a222b8c25b0a3706a40ea405780ae0bea11ec6830cf208f413344f18d2a1a4c0db8615172d1306353845716a112c631e892c895f009c0ca8830894f2a5c54c8293032a01fc016400b8c6221342e0800b0b79126e2f881f4890b1ac4356834f0c9624aa234c959176510be55e8b910d21108e35d825d0c52197433d418390d2060a210c25f03220b821ffc4d1093225921fdc49510f901ae035851b09690fb603584b487b3195436a41b98bc606e21e9c56700910ece24e8b6487371ad444c892316b10df635c8731116a213a1adc57d16190d362e98ae4868f175c52b43458b322e1a19ac26917a109ce2178272862700ec21142f3873e29d2175c21f151d0b861698b0285ab18c42de42b18c520df2151c04303bd09ee31881058b7604142de42538d06259c24d424d83262bc20a8c18d152904165ed80f3915229c43074089820a04640a8405580aa03cc0444241866e2cba11dc16f119908b6148816f1071088e32687d8844319343f241f988ee10aa0fbc7fd02661e020f3c19314a904261ba83770446042441f41e3887622820e5c2cd17e107261598766838f18643a241b7847220120d8c1470b15069621382a283371a244fa41838b2220dc25785aa82ff1e6c15a877082af133c25f415581f203ec149413b921e1a7a092c285008e01ba08ec4a100d903a645e8503098103662678aa481af00b40c78bb8819b273446986be819307a417d4059824e27ca02bc24105ed008e5a9835f071500864e7868a80130024044401f8042174402c801f173606bc011805709b61934066893880af00843f74023803e17ac3e9402181ae008c00f80590042032406c80570f750366315800b01b22144014802b136e199c5c640d9904613c45f540c9819218ac00580d90d4e1a7c26386750cca03fc4db802d0426182a06cc5eb023a1744064862b0016049406c862b01d21ecc4e385c90f8503a631586230d5a192c2f786390d5a1964325888b0d62164434680e90936041c40686ed0e46055409d8c1b04ca2f32092c0c915610476064862b00161ac41a78b0901b3107c22b86750d3d032641184f10d5a192c3ab402181ae008c00f805900421fb202bc9c7024900862e885eb01b2271401086ad0c961ac41a78057156e18ac2f784fb09f2107c212862301920474074c49b0d620d3c35686590c96222c2c8868d02ae271c51586ed0e46055409d80e90f8105563ea87a702160ec40aa41578f6200f445f88e304b6082c5e681568043015c296882303f6140c2f7868d0d5a1ac444586591156306c0ab89c714561f243e186ed0e4600820abc7b90f661ebc4e58a7b14b5055634588b30b5d035e02c8023003e035c3f6414b81722f62092c8ab0f95035e2a680d701b318ac005853309f613e43538ab70d3e131c20f8665154603241988bc681af27142e885eb01b2035a08fc7b504d21e8a085c7b904d21e9a06bc5910a9a18ac2f7868d09f2042c06b841f0d5e171c56d8623023e08c43d187eb11c60cf40be86ed0e46049206cc9c50c56) (q (ReplayFast.packedGroup 6 0xa2631f8885166a06c2100c4e30a49058e1328675071a0d2c0a08825007a006c2b8406f8922259c340846f05d61982003c26902c60c2c34a88af087e0a2400385a301da01bc4208a7c830f22bc134868b009a17e43ac406f84d20c2c34a88af145e01bc2b98519095218740fd8007121a1a3415988c50f1e179c0c3877d0f021db43b982b108460f5c01e4187869e061c3eb87c4830f12a45e2406f84d20c2c14488af04020ba402180b9145e043c1a7861d000e1a54076861300b6243434682b3118a0ad43c7806f0dd61bdc06184db1092061c3bb87c30fae0962151c6bb0c91061e2f382d70b7a16ec0c383c717fa0a7c04a877d0f021dcc5a386bb0c19058e134830b05121a5407688af121a12b40238163040228bc174810f09c6030c37d86ef0545058e02384ad01da10fc36586f10545001e134830b05121a54076890d000e12b4023816305470ad4037416386161a54457843f04d21bac37886f70d96080451782e906b2138c06140078616243415a82690d1622bc54d85ef06160a2434a80ed087e0a8c53e8201145e0ba4021859d0b361b2400386fd0de21c5c0b18a4d00dd0a8e185869501da22bc21f82690916110436586db0dfa1bc438b82a303be143c4be830b0d2a22bc13484ad00c61a2c061810f072d058e1ab835902c61c1a1cbc75911220e5c0b1433586161a5428a88af087e09a419a85a083fb07f43ac45a182ba1a2a05dc30b115e1a5428a872f087e0c2c13480bb066a1a2a05dc5a10c3a02ea1a5c38717120d2a429c5e71539169e2f38265058e075a05dc9b90bf202ea19ac4e31392056419a40bb81760ba20aec20b16e605721cbc02f018505762d3815c872b0e541cb4851804600f2426c27915d520fe2cb8a8c90771b2c36b86fd0d8e0e4c39544318c3610c234cc21d01fe00b22a3c493097b0f2c20342f385aa18c407985bb05e60f2c1e0803b14e212f2268c1410d7d12f6305860f08ee10a2227c2f506d22d52096c355025a2dd205fc0bf0b5d0ece03c8bfc867f0d4c4ec40bd8ff21b7c50380bc854701bc00082a284f3249419f8925032a0a5c49281950a8e216c25e85c084770ecc13c89250a661a640ca823b0b8109e6443827910b50ffe28a86d68247092409140458a1e01121c7c2d1071d0e761aa894a8167005c227849909a20ffc203839d00ea0a7c05945cb88f6197a119c5cb0466171a2bec3550af91bd616286f49057018405948258d76099441244318c3a24e452e843111bd209624c8b1a904714544a7466b82821aec33584970d7d20764c78410902f19ec4b3865e90272a6c3f8467586c62fda30ac8130cea0af43c086150efd204e3cc82bd0f05203e35d883507120e1c0a386cf84c600b2097c56b0ada10e409743f39116195c51e43b78d6a0eda009c3b10bbe1a142d788bf02f605f40ba89cd0d9e1b4c21f843909720fcc03480129013195c42347f98aae0d5435847d782921aec2fb47cf862a2932010c17500421102324c14905920e321edc1e3132500c624e84e909ce0f6c06080310821016613284990bd60f74341862b0c76190c43786490362051c23e805910560e2a2c6cac90b1a1b4c02987bf940e1aba3d8c9e7069a207a3c5c3530d5d1e2609988708eeb154c086856c808b011452540218d0a1a2401040c5812a03145fe442f899a130c50e806080fb1a34217400f80fa003a065c0cb001d0316062800e81a30344007407380e6003a03ac075001d00fe01f800e8edb1ddc3bd8a4d0f051dae040853f1139137e00b8808885f07cc55e842f0f850f5e1eb84de8ecf0544255c0790525086e3428691095616aa07ec45507120e1c07e821b00591d9604188d48e4b1474348438f81061fd208cc38f070e0464536464781fe0874147834287672d344928647151104ee45b853d02760eca01cc039006e197a139c78704d21e1204ac095001d077623081dd0e2e1c9401a855704e51a1e0a486bb071d12c62f284b08ceb1e5c30a8794842b115417582148677248c19d8b148ccf09745c241618b3a1a2c0b085ca8be301fc516444780fe0b14149423b84761a9a081c5f10c622a1442186870206111a03cc079001d02863238730813f0154149407185962dda020c09f01420104038460d8cf219ec24882f30cea183208dc6670cca163c08d858489bf2cb426f47638c1611dc307475f86ce29021b5c03900760daa10ac2f7042a03dc016414d82aa05323adc1f105f5196632c83570d5d06c635d81b08cef0f3433b4757966a2db23a0c5bd0b76065442f473d86c200f239cc2cd130620d414e46bf96a60d841c545898b16162424c84d68cdb176c3c443df89a2005c1ef463982ea0004535828301d6268a312c6ad046a1ac22fbc2d310c9150e351854313b917c619786a10d46210c42d864701ee25b40c681e48b3f153c4e3458d8a42146e30d869086430a1c14180eb041a0c8221ac43509650fbe00883ee880727f421b856c87bf12642f5840487bb09942f5892e876f14f456943b38a7a130a1d2c6b712d109e60428a828477114414b896d097a15220f3c2eb02061704228839f180600b2022c49d149a1a44259820d01d610f436986cb004a1bc439c8763074a0114036827903ce08ec3454045800601141db43a5893a12cc21e83b1074a18940f3806d008a010c34585f70765079e259843d10d2) (ReplayFast.packedGroup 6 0x19c6353866185ea07a4492464984da1b1a1ecc3d90aa220321ecc3d90d5908c6118872c8c8f1824221867c8c3718942cd460d86460a5c14982cd03310e9619c83a48b3b117c3d843bb952e0f3c2e0828f098d026e04d85d907750196032859c87af01941eb45f994a60f521a2c2c510c6015452740bb84ca02ea189c4990bca19e2072c5db068a16641f98a5d1272044c39640c78c1207bc0f480c7007a106418980e48bef0d7c39e45f584ca0b341c345f18806051c4ac414d80aa21e208bc2c10cea0e140a68117006e06b41534171829213340b88835141d01363a6804c8bbb24cc46545d59446117c211c9b1042f16441f987b0812302440d4c4cf042e0362051c4cf0146108c26785eb0351108e09e842284fb16b413e86928b67099434342d381d60c7a0dfc15b037d01b625b894900d901ce1698073015916863f388bd0f85055e2a689851672055a2cec4bf09860f24610459b8eea27f439641df8eea077a119c59110ea08cc1ea457f921215ac34886950ea610e459f4573879e2132209c7690e450fde4ac8b470cf2104c1fb802d083211fa2aac2bd13e1146e0a482c506460d7435d838889bf17941e684cb093213442038191003113462658b35144112b61608497092219d4407448784ca121a246c3850ce20e2223ec5d31566080c41b4479826215b2060c26d0181119e28e851a88bb1fe418386de861307bc18441018202163a22cc13f012602d21cfc54f0d62189457384e9021e1cb2021c04301c2030207cc0f902a5034606882f6871f1fe4312880c859700943a641ad82ce06b2159c39f0b75018e031881a814702040514139856604e2051c2d30145085e00b82d10be20e3a0e9c6db0e3d03a618a828b0aaa016c2d783a301d106a600b82cb042e00f40d481d3005a0f24203844d097d108e04984de842f005c1658423005a11b41df81d3034e0a7c41541d383a6085c0ea44238792123420340b38bd602ca201cbb30922125c268803c87ff04041a0829287ab0f543714127824e11e21f0c18514a90f5e00784c2823321bc354892504c60462179c3cf05e50f4e2ee87d28773179c1cbc2c30afd0a961528bb886af125c22b434b8c8e170219ac5e5144d0c2e26784c8834b064c16181a515310bce31e85c281e3061407842e9952e015a158c0ef0a4907f610e8189058a07f2151c61d0c361b4a144c4ef09d6272428586d684b306341dc422f876220e42d5820b14fd08565a9838680fb01f434842018baa26ec3ca41fd80ea0a4a0efc6251212100a0e4c19315e2179c0c983371061069631e895e818f07c40f480d1018e107401641878bd62a720b8c53b02e1060613c84c7079e1bcc14b416384ca058a02cc82500b21904427416385a62c020aec32915fe085435040e5819600b2061c4cd16d602043ab40bb8bce21ea050c08315ea063c5b54065877e12fa005c2d50016028431885bb01e60bcc2228bdb124a188a005c00b0b650176109892280a328340cf887508ce0f82026c45d0ad900be1678686803f221431f8c1280030004185801f0d2a09d41e98987009201340c340018616007c34a81af000208bc003c2af0f890006457830b0d2a10fc003820b04d21b2c0ae86fd0001007e00f830b04d21a54017851f01ca0134172878f069e099415187ea805f22bc1858695087e001c10582690d961bf402e8049035e0574000c68b056200bc000815905c60ba41ac80c2805f001c457820b06161a5421f86db0e2e1b5c38486cb0dfa09a40c088d103be0144061802f021e07f202ec007115e0c2c34a843f04161b4c00f82690ace1aec0a4804d02ba1a2c3c785f7069e1d64448815909c62734292401f817601240d7801f05620c2c346869504b212a402481af115e10fc003820b04d21dec3f982b500ca017436586d702c61bf438488d10511007e05d804906161a544578613000e05bc26d801f034a168c2e183a304020724513801b0b4d072602481af115e0c2c34a843f000e082c13487e10eee07244a882b500ba1cbc36587090dfa0a260c089b10e15069626d830b01761a544578007153617bc0d28b970b520724100c519111a1df20e4c30b0eee0ad402e8162834b12a405d88af0c260c2c34a8503153606942f78049003e136c132800702de0b1c0e781a7007e1de40b1c8af06161a5421f8007041609a415a80650d961b6c2928a7d0dfa1c5c0ba81df1362030a05dc2890176159c185868d05ae1a540268163030f08bc0c341638d7609d415481630f1d061e134800706161a54457843f02ba1a2c1058567050a12b41588524809b001c457820b06161a5421f8269039201341598891050a08bc53e8187095a0802144c567000e0c2c13488af0d2a10fc105828903920134159822f0bea29f2144c2890562007c3bd42b1800e22bc105830b0d2a10fc19a83fe8513001c457820b06161a5421f8269056a22ec0328525066a1b5a05dc2890ace1164003830b115e1a5421f820b003e0d2c25482b10ef602ec28a8a7d0dae05ec19a42b1800e22bc105830b0d2a10fc13482b500ca0ac4292434b800e22bc105830b0d2a10fc34682690eda0ad445d80650fbe0ac64d489b28513124435d800702de0c2c45786950c26140c4b3867904c6196c23e8a9b03620a242e1802d079625aa144c4910d760a244b385c304c60f3c59a81b10059))) (q (ReplayFast.packedGroup 6 0xa9c0e0801c82b7056c53f40db8f8a036c1cd8181065e17fa06dc39b03021bcc3ac83c90a8a0cbc17f80db098e048420f87c507f20ddc52e81f68eb30e6c0c086f3065e13642f586538f8a17fe1fc86448bd715141b585ff09850fe61a887b486d70fe426141818dea194c56a86f5030214cc281836b0bd61d640a7463f8d5a06162a787ea83030dac2f58759030a06043538613052e0a4c0b782c3098e0e8c5cd8b410c7e16b42a788d8830b0dac2f581810d4e1a8c2638613077e0a5c0b78761019e1b540c28b9b168216b44008c1114b91d8627f89db09f51d6629e84cb098517ae1cd85eb010a1a8a302cc190c0a1912351c86f0d4d0fe609083f9097d0dae37a836b0ca714f42f5c5330a06053e3f5854f029d0dae35386f5073617ac1b5464590ae1faa31fcb3b0ff50c2e041830a8c03131c50580f286971bcc1978645079e0d2c26345ff883e048213cc41f09fd060631d82790c460604353802900560a3c4bf40db81b615ce3e2844585761de21b5c4d90985036e2ff8545073600a41548765010618fc37a8573030a131c22283c3053e2ff408a80ad03820a9c5ff836b01b6158c27c45738bfe1514041830b0eca05bc2b9863f0402190426383a3088a18043e58b9501e61f32300c2b90f1d0c2e1e4830a8bff0aa437986f505260a44042802d031e104a2f5c08510dd135e20d800e87b31f643e683d90ff90a8615085c088d3047c17287b4843f1a7c351821f09f2209c27d403b884a13e2006c00d007626840fa440f935e1ffa080c02d0aee0a4c26b810086ff051c1bf8468839f18042ff8653081d07360e681cf0bd6006a3abcb5b001d1d4e079812105311d3620f860e8e7b033c27a897b0ded13d62138608890707a45f585f709ea120a39ac4250bed1cc6454803d0aba13e2396c4250aca1c8a392c6090b06107c01645b18e2e245434144818d5a12042b545978b5616c42cb820914fd12364428143064e1232391c4050d9f10942e7c55b09f1118620f84f886eb192c30442b7819e13fa0d9c2b50ef1068e2fb82f682bf140c4d3852c806700cc2cc846508c2237c2e786030456057c182835103460adc0d9837484b7179c12d867a8d071bdc27d46558c2629ca23dc2c5094d033654680cc880b14ac297802c87d3101423d83e888ef006c32a802c86931aec248847703620d2205dc6bb0175091e12e82470cfd090e12e82430cfd0f46295852f0d9e1aec4b386830bee0f42390c0d50aba13ea35fc4910ab6162a257c49911f911ae2f386bb04ca050443d86be885714b434f41d18d76121c2f3826510a6006c40b824703a10ace25884af16cd01ce0a1807284c3179c48a42498bce205c33d824904860bd20fcc5e7122a07e406786f7056616ec2f1845109f107e62f384fb09da14e429b82b3085607e4016846b04c21c8238bc3c70b7510ce21687170865014e0298a5c8e0f14e4383423b84760cbc149829100aa1bea38bc1d916a20bd2385c54f0afd12f624a84bc8a1b0ea42864709881213e2383c53700591bee17d805702d1175e1ce886b10190f5640687130b2620a446480050732237c2e785d707a91a86350869f0a6e213a090c4f9024213fa1fcc9db122222b427d41c393b6111450581c309f6188c1fc80f512251946267886c8c9f126c2b084fa8c7f0cbc37a463980120f822f4c59914a2194226fc5990c9e211a19ac3350bd21346442887e866b137c268863f0669160618b86c4811f023c01e417f84ea0ad40bf80010f0504ee266813a80a3175c028451f84d618e2027c689009d11e628f8478818f0dec0634565804e160226dc4db0ac9152626d85488853136c21440db89b6036a2afc4db0abd13fe27f87e889f713ec3f446f798121fa236acbcb0fd114c629887e88a6b14d43f445398a721fa227ac4f50fd1033e06787e881ab03543f445338a661fa220dc41b0fd114de29b87e88abb15743f4455b8ab61fa2297c52f0fd114b629687e88a5714ac3f445298a521fa2212c4250fd1105e20b87e8884f109c3f4441f883e1fa2018c50f00610146002805089e31a3427842ad861a1cd2096c2ad025904ee35a813a8bc7179c36a418184f206022aac5e30aa91bbe2e98836834b17940d240b3858a02ca19dc6b9067516d601585b4853b0b1414e40fd85d603f22f4c4cf0ed5016635c8058884317a421046a58bd61a9231ac6350e6116161f585fa8a03001c3d144f989f21fa227ec4fd0fd113b628087e8839700b403c8bb103960662027c4e709da044402743f7892216140d883f68c0f2e6c2ff8797100221143d5449389261002063c0c70c150d9e0f783670c0d0a2625984b500ce1d5211dc32f04750846144850709d505a60b4821087a70f4c3c746578f8614143e4440d860e0e3a205c40d08162062313c1751322128c25286c30a9e215c3568657071e28ac3d74065924a01922dcc60f0c1611dc22742af855e228a1ecc9bd0c4e2924098876106aa0d4c51480348303131c0c083cf0b72188a114c315055e22f4349851f0a3a187411486c5073a0d4c1ec46c98c52182c43f860908862dfa1c8c5d30b220abc59e847d02fa09b435585af0d860e4443b46c78346057c00288c8888f1b7c223824f9212093c369444794b22b74392429d8de6111c14e406d8dae1d54377806c817f02fc41f83ab01991a1e35382ff1701) (q (ReplayFast.packedGroup 6 0x52e0a5857a82bf24e43fe415382f216b20a5c047030a04242a985510f8a1fbc3f68b9b0c9a174c2e3886114ba2afc47f833d006a0f5438887130e1e08ac0e386c68213011c3f540f596b2226438340e18a6e1182035c19b00d5025e318860b0c121d3c5ed8a3a80bb2a1429c85370de62772024c5d30efd011e3e280971516011c02e839b0bde03d43fc8abf060e2034388804906a21e8c031c2690602290c4624049893a0e6c35a87bb0f362b4c220804900c502ae371880d0882174c1578391046602ac08a404780ba0e6c2f7803f0f861e8400387e312822a2c3d9835104d20c04462899d138e2f64101804680bb18ac35a805c808f0b8c1428175008e13940708108825309b43aa816d0b5d0376309886f0b5603743aa411f82f612742c989a504d609b438a85af02961d5204bc11f012e2a2c35a863b085600fc3e1849d0f9a1664094411f95160d2a04bc03f1736047c54580970f861274094c39b0d99025e545811f007e0e6c0ce80970252001c24e8b9b133a1ef40a987ba812f12745cd868b012e1eac13487bc812f193452e809702be30420cec22107e1054e32685d3093a1a2c01087150296054c13688dd08161b9c115882882bf1fe40a9815f140e1e2a0bec5d30fd9057e05e81538296012438a86d28297127428883ec80c7140c491815f096607ec1d58062823f2a2c35a852d1832153410f406780ce0b2a02ec69f0a5a0e6c31586b51516210c34f805d123e047c491405d8d6a2b4c02e85428253174c3d4411f843a1d8c30781e7085103d635a852d15a503ae3f285930fc502b60898230811f04dc56f408786f208141bb40818aba00f2032c5671465012624e89d4807f1f140328087010202b407a803f03ee140408587b9060201242f382830c0a05bc16a4081815a019429980810385019604780ad01ea00fc075854f023e18ec358863f00ca12141a7864b06622d44199897f12ba179c405411f935a1fba08ac26b0c9103ae07a87ea811f021c01f863b015a140429986a705fe2d441e784c700b60a82043c0ad0f4500fe07a803f0ca602b401f85330102070c3e240818a9a1e8c3e287b509f60d440a540658d620d3c338403f810e02b407a803f0abe18fc4d5808f0102019431586a716a20ccc1e4849502a60d0426340ab80060e644c6408781ea00fc05588f5010d0206267865109862d4404086a2810f03ac29980ad022a2d4419983c90ca2131c1d480870c9d045629986a3019e0bda075c5330c561a9c09d8b5081731bdc2b0849a815714cc056854d09f6033c351833116a20f240ab40a99416048201fc0ab0c5602a401f80f5015a14043d1863f0c8a306c60882350d5602c44da811f0c4e0a0c14382ff01d61a9c281892513fa1dd40fd881e816304543e440ab807e309a054c0b10a6600fc07a80ad15a618ac35382ff01fe0d0c4898213043a06d426384bf00b6136405480ab104219940eb89fb16161e6c280828a816303d401f853306d6136405884c714162d1427c40b1815a1404299836b0976020443785330f461ed41348686811f14cc492833101ea19141a78660807f00fc2998925066207ec28180f5015a12a4280863f0c8a1aac1a7814f01320bdc05c84e909d6129425184630f461f143f587d30fda0e3c4da851f0d8500fe07a80ad007e18ac3538b51066604ec2af813b0c8a18fc1a7864b125603e405884c3098e1364505844b0b0e07bc17883e517fa11fc04740b19256018405840f9883a1822058c4d901f20ea457080b1097e04a4505844b0b0e07bc1f289628277107c27f80fb8e7a03545a3403f815a03d434680fb0c7e1914355803f098e0e8c09d86a716a210b41db413b8746184c3f68b9b044616142d5403f81ea02b407d86450c7e1aac346803f01021a8c5a8842d02760e8c1db413b8c8a0d3c25f8b790156067201fc05b01ea02b428080fb0c8a0d3c31f86ab046a192c54382d70d1a13641d484bf07460bdc17e82ff16a20ccc34d842d0786112c043849b007e08dc33e85d10fd61fb45cd87a315ce16bc2d5817d07b20a142f98689131903ee07a80fb10de1a8c5a8813b098e0e8c505876109ee112c27c82ef05e2035437b8561180a083c5cc816f0bf62e6c5d5420f841e17b433e413b81ea03ec3518b51085a02b4346813b0746282c27c854d076f17ec5cd85010fda16bc35685ab04162c7c49c83d8827704ec25f8b7901562f7c1a7819d854e06742fd8b9c827713641d48761097d03ee0678761098e12fc04084d881eb04ec07d80f50c7629ca1a5c7b5135623fa07dc6b50a7a132c07d40f586960e8c50580f5015a2a2c1db87a307f21ac460d8c1117c6177c32a883c87f31f143da8b9b06020d444ce84e508d103d6545853d015a13fc5238a7301ea190c1a1434b8a7a131c29e8a47121e29ca07fc0ff01ea131c50584fe86831a9c1998b51075212ec058875f0982106401e82e786d204a20daca0b0c1d03ee24c82e70b1e03ec523406589860ea40da80ff0662021c03241b5836a1d6c0138064830303fc07a8761098d036e27d87610ae902b63e281810de6151406d830b01060d2c1978765015a18dc30040ad83020e6c19785ff015907de2a781c3938e1ed208ac3510f7102b606d82c50eca0e6c0c086f30a8a0c2c041834b06820cbc2f584c70c82070c3b084f9022a2c1c2b0891d015a) (ReplayFast.packedGroup 6 0x85c36986d70aae1cec39b86b100a2149c08789c909dd03ee39080fb168e13ec33d855b0119042e29484cb097d042622e8a650da5040e02c8567002612a40818a9b17362d0442282770f2d040e54d87ab0f0a2c7c51a86ad0c0e06840cf8b3b0e8a1a4c41686af05b60772076c0ed0cf103d6305862f0cf608dc13340ed88861822070c93d0a12184c24040dd81a200f2060c9e30916208c36586fd0dae00040bd85950022045428f813905062724347872a817b1fe4503878b017902de07680ef051502c61a78942813b051c01f40978d760b240a484cd0cce1afc22c803c80cf03bc2d681e304121492009c7dd0fda016400987a30fd614642e9897d0eea060c3108ae70f61004e00987dc8043033c4ac80fa80271fb43d1802100b216442fd897d00ce110400987d280431e8c04b809d00b2174c010409d800e1e4416f83df02c6049c3eb40978f4601642e981b3004300842c88067891625f440386d3139a04a4345405980161fc2023c5af1676082c0ad403f864e025a005c05900160df402c839b001621640058059133600fa021c56f071500fe04e80430f1e1fb402c8a8b007e1f943d580b10f7900fe0238043131601642c985e10016052435c87a302f6047c2d785ad0f660b24134833b007d011e02c8043008e1e543cb878d0b2612743458a8b04e5011e021804700b22a2c03388010fca1eac3de878102f609a4477406780ce1ddc3b780c10efd019e02c8a8b00ce1ea43f180b10f75019e021804700b2159c033805907d6164c2f0800b0d72054c05b87a10f3612744d2883f04e203744cb8288816f17840a9859302f6047c2d785ad0f66185c13488c713721d1c36b40678bc2010c0238153016e1e843cf849d119e0ec4008845b00ce12da05bc5e102a6164c005836d02f6047c07085af0fa2231c1d780b681c317840a9859300160db4346811f02f616bc3e885ad037226041d783a7044a095419081150e3903062f0811e80b3002c02c82c10182002c35b80f5110627dc1ff84550a91030600583390d6e283c4c18118816f1b6c008871f1461016600586b700b2010c600405986ba0572021c00b00860df400580430c76179c54086b704ca03041fd899e80870384021800b016e016404e87dd002a17ec5cd8103058e1fb43da87d3133a1e8c19c822c816309a405840b781c2010c04e80b714262ea440a8220816f18fc04e40438206002c35b862b0086192c05b86a08087010c315800b04ca1adc33f818708861f1a081c00b058e0ca41ae889e816f010c00583a501c2240405b87e081c3216400540c180161adc31d8253089a076a05bc9010ff6042c2c88832816312745cd868a815705041b2838c813b002c35b86a10c8621bc38388a6812f17dc1c5407f859e050c03f80b680d7120c212856480bb00ec27d80d50079011e2ac878e8087266c005403f8c2616a447486a8802b12743ee400b807e0174023800b002a18ac2f780430212153c42b86ad069e192c03580970296018e2828062812f031c1c1406b896225742f38096808714042f787eb008601ac3e140438a9e215c3fc859f00861e843f1809d13fa23b42b6838f02620dbc37c86ed0b2202ac3448124815713a4060868a813b167c02187e30f42153c2858507013a1a2427184e1055e0844362851f0f120e3a04ec5070a16167c02187e30f421fe42a7862510ae2504183840d0d161bb4362826d14ce0c44055825104ad017600580150bde011c01f805d0f861f24035c65700c7153c24e877500d612cc2738625060e0e4c40e405d801600fc3ee805d007e002c02387dd00c602c432240638016127402380150c560cbc4438503096a016c14982c5029d01762cf804280170054023803f00ba0614005809d13f6018a04ec1850c56179c48a827b05aa16ec25880f303220f042f184250a721b5435381790d3203142b1406380c60052005c62b0206002c2f287a5083e2f6c311866f02ed01763e2801500ba0d44031c1850f69017600a81850bde011c0b6810900ba140407089fb138e26c432c817510d606bc2eb86df0e221c6403180870f5215a423e809c81c31eec3cd847d1492174c010886b073a2afc500405d82da042400a819d05720aec0cd82a9002a017431586b10a9a23fc32584f501c214e429b869d005a0a440c781fd0825066e0c2862b0f0e1dc414e841f033615341ba86b2833b09d40c2862b0f6a271c4d881750cb221ac2a680e10a0614e429b802d03f61fb404ec6df0dd6174c2c88a090da60f6c04e811c833714dc31580e181c2188a0c2c62b01f6061429b813a830b1d7c5a882f705f60da40f4803d005a109429c82b682f3038427d81778a7200b20bac13106060dda035c51708690056023806b0c0a00520a5c7e10f86167c3d9406b85ae0054035814b135a1f34021c5050a9e10343fc86f9093a010a0a5c015008e284c023863e80d70054023803f0fc2088448040158fde16640b6814b008e05dc28087c5181a24e42a687a302ea193452e8abf069e044c21987eb0f1e154403585db101a1b8c36288df141a1b4400a41778f8a30340a5863b008e00fc44385390a6e11ec016823b032a0d141a78a5c82eb18ec0fc401586220aac0bb825104da06f43a8825f002905b601f87dc82cb128424f86d314de1cec4e6883900a1054e2c9861902a5010e25a804302c9)))) (q (q (ReplayFast.packedGroup 6 0x59a061c78d01ca1f92035c6290e5a17dc06e8b470e4214ac0358404815b17642cc83f3015900fe05d85e7007e2d4c297888507a1025e2f386290209007e04b801b00a202e402c87a3030a0cd406d8529003e0f4c3e287d30fde1e3c3bc89ab062a2afc2be88df1526283412f401f803e10bc06186110316174455340db8a521c840c280db110a033c0c084fb0ab6015c01e40db8bce14a439085b104c21c5c2a6855b0dee1ab401e80db0c96096a089c18700b1025e02c801b00a2044c04b81870f45025e19a801d0d7604742948721007a097404e809706ba1aec442812b092e0f3c121831b098d04ae5a9802d03c2113a08ec5290922156c0d884f9110a105c1a441138036044c028403f84ca02ec35d8b53049222140a386bf007d044e13285e7017614a419a82c7022605240a3847682271aec35f867507190236314808c80d30a8c0c186d2809b0db4095849d073d006e3f580510b46006c08e836d009a27ec00d805102ae01a43d381290f72044c09580ed8a1e1274460804480d3006c02689fb02ae0db4028806902ba047c57385db02be03b2034c01b009a27ec0ab836d00a2168c55580690f46146434a82ff041a168c4a8814302cf0db406040698a321a54555820d13fa1dd44fd87870f36176c072895114fa10f456e84b309721a140348281142210da0abc36d00a204b43f087b30f1a03943f2836d018a04aa0a1c5ef14fa10e421e856b0966153424e8142809b1fac028801b009a168c08ec15700b201442d1851915561dd434a89fd041a059c3ce8ac9157e163436f8a7d0dd610f456e84b3097204cc08e4167948a1f120abc7a1025a1f0c0bd8b9312a22b9c18a8229157e0e7428e86df14fa1bac562820b02662bf2026c04d0fd504ae314835d02ad013600d80b90fba0b5c1b6805106ba057c02c851915561a544fe820d0f461fbc17f831d015a119c46580250bb204ac026415f86ba17bc314806302af0374010864b09e61ab420f80e881bb00840d5860b0c121c9427a81ef084a0c9c06e4143804213b421281a281731ed43d1800100b101ee31486ad00f61ac205bc95108ce02da00dc0b9003627ec02887b50fd6050c3e280590fde08a43d1414382721b24325865d0d5a1abc2a6854f069e01740858021152102e600d89fb0fd601441b687b5017203063c780e50fdd02e631480b90182042c03585350059044e3fe80e50f2503b60568142818b153c284861b10ad02e62a7862910ae1ab403dc485069e192c2c180c7032e25fc19382f680371e8c02c81570036014400087b50272179c0d7807b17be1f14089834f117a204428185090c2616c448a8717017101ee2f3862901be16f407689150e2e0f3c0c88b47005a01ec06241578036014402c87c51022184c43f41139426057c36087fd0faa1f2435788610226137c18a85e90bf1006e3d1801b00b102de05786d2803709941b680510bce00040c3835d0336018400d83cd0cee16fc0c88157016d006e030819b06ba0b1c13285e7003613640ea85710b4e059c0b4819d079e0f1c5a985e301960be20cec5e70f6e22142dd406186ba0b1c2f3848d122a1c5c14f806117fa16ec06583cf0bc5066e2f3862901be245438b83cf0bc6032c27940b78d6218940af859b016e140c286864e830f00043da40ad94ba24e405688dc830b14a404341838a261a42021c6bb166a098c19280428017002c207417f801605fa0bdc00b0b4105e6005881282ef002c30a41758016198a0b6c00b036d05760058bbe82b7002c0f64153801607ca0a5c00b0489050e00588048273002c35e413180161e0a096c00b0fcd04a600587fe824f002c3ed41258016152a08fc00b0f3104660058803127a1fea08ac52909f1043e356869109ba17f2070c6bb021d030601080c10e6a13fa028c0510fd90306085802116a60bda05bc54f01c1014606080510016174c2c880b70f5a1e9c3ce80e3073a1b9410b40b780161fc42e9859101c602dc10b87eb073a1f1205bc951063a1f2434a803502f602da060c05901821e8a086c021021613ca060c5d3000216440718051069a1fac4a882170aa60302085c5310c5a04ea060c9390d620db42cd85090fde03043da4107804221e2074c54d09d9039e21284ec818300841b6859b0a0609e4279405180b2014400980c10ba606bc2b384a901d214a401a879d000209dc3d787cd010f1c8401084fb0a9a156c3588309007900d62e98ae513ce16440718035021a0d544f481d3010d00d62e9859107e62b9410b803506321c7c073869481d3174c2c88ae513ce038c08487c48183030402882650d76016400981070a521e8c00080e90f69041e2e9859101c60fcc08187a310461ec40838557168e1ac41a7810a821f2ecc201849703de1722085c2650d761ed416383670be20e32081c0fb061e298a07dc45f0ba616441f989e70f6226a453040e98e4200845a384fb09fe0d6c2ad841f10a1030602c8567002612a42e987a304ee1fba028c05902061e8c5a0801300a2122c3c7817b018213344aa82170f8a04b43bc40c182f603a43e2408d8d762d1c33c867b09220232028c78f1682279c2c883f30d760db400085ef095205ec47986130f6a01442f687d30b2a030429480fa818305ec24588230da61b143a1871b08220304518405182f6280c1d189e7091612a41f5810b1046) (q (ReplayFast.packedGroup 6 0x140c34a80af0d2100de00084ad058207ac22b841d08ea19d426d8037012a012a06dc001095a0b040e485e5016e006406d8029066e1d9c40783c10cea0f8c20040db8002072405b80190bca12b435d8885054a0c4c25783cb04ba100406f85ca81ab00ec068c0010d760b042568983110a0a941e7853b0876131c22b800f082a170433a828f07120b741c340bb81760f4a066c36d018f018c3f540bb80020b044c184d08173000401d81c901760f4c06380c50171031e000803b03920f4c05a809a8177000401d80bb0d7612b406080c5110a0a9405c852b03d615342ad855d0d5a19d401e864b04ba091c121824a818b000435d82c10052051c297880f0d7e19d205cc001039202dc00c80b90bca12b435d8885054a12bc189852b07960974249845708e6197a060c001095a0b044c18529110a0a941e7843b08ae135c26340bb80020b0401d81c90f6a02d404d801d09a602ec31480bf12320274013833716622a7c2138078813b000404e82a4817f000403f80be817702ec3ee40bf80020a9444282c1013a107c21d8b6908a2048205dc7eb0a3201743f7409b8bca02dc26a8019097a000405b80190bca0b0441a82a517721d9c1e0840708da026c2dd40b980020b042f281510c6a037c258802d078220d425540b780020b042f282b2816b00041608983110a0a941e7853110fe0a32052c30d0da629f415687be813b00ac380841f1661026e339811680c70134031403b80b200ec04d8c110f761f2c04e80a517f102c642e809d014b2af452e8ab3014710fc53e409b8076174c2c8834d01c61ed40818051013502761a889e881371f143f5830506a215f4032403b8076016204bc00109960f5a01dc03b0fd901ee00085290d9e19d4160898312b2203c0008531012d00ee3da803b0002174c2c880e300a21fac4f3810300f60b0404682650fba1cfc3c780010b22174c4f380e30da6059405f403b8ba6040c4f3859101c6014403d8a9b0fd614a401d8001153614a436782c1011a203c12e841f007a157408a403b869e19d4358854d0075025e20f812101e60a52047c04d149a0b4c525408d800212b435d82c10156184c54d8b470cfd01ee2e9859101c61a443498b3b061e0ac41d586d304360332039c07d0f72054c3d78a59025d01c65cb8bf880df1ee43dd877115ca279c5508ae7073a04cc52c86df049d018e284870a80c31f2c3d787c90ba61752026c275000100fe1928956806714ac319841f0e5a1cc200dc54d0065005e1ac8a6080270ef401840078e421b3c01e40018f46000400d8791000e005c35d82650552004c05d817f06ba0852009c01b056a1e44003801700261dfc25485910ba60ad409882a90d761e4413280ab0ace05fc13b827d06ba1e043098b4701c1005e35d82650fae121c0a4867500de12442f38013099a11c42c782eb176500063d1801b056a1de4000801b0f2214040308017007e044c1ae87dd0fd6016428c80ed15761a540ec827f096a12e43f787d313561a1424f83ad016e180c57386e0807f006c15485010f22000400b806109a600fc31485e704ca0d743238b47012604f403880b5038216f201fc001002e006c280879100c2025a00bc05900361e44352850102c6069c0008421007e07d400b80610bce061c1ae87dd01da0bd424d8b5301aa029437b403f8c521e442f3826505c2005c0b1842100c201ec094812d00c60b5c01f85050099018e09685ef034e05ac031807280f71e4403087910bce061c3ee80ed007f00fc06f40738e9a03cc0168427053e01ca030c0610225000600d8791056a1404009800101461de2000c5fb00b200043f68a9b173609f2000c00106da1ed408680c50fd501465118422804722144af802c803f1664087401b803e006c2b380510b46008c04680590f46026c03d88bd0a1e023a04dc7c50952159c2d1808f862a22f4349808f0a2614541838abf08ba1ccc3a586d30912082c56f87d301360a2a047c823117a20443fc8abf08ba144c37f808f0da50236011801f003601443d18059066a01ec3e780b080f703b43e14043887a0c5c53e403987de00440d081bb0b99008e3d180b9003e006c02c8023011a0144235836d05ae03041b0846b02821aec314807b0086031c4614023803e008c0468058804700e405c801b00a2008c028836d05ae03043148b4700f602742c186090a9a2cd420c834880471aec05d819b04ca2d4c06d853f028e008c06840db81762214016819103a1034613285e701761aec01e85e3092211bc0d840c7892e19ac06384f2813b2d1c35d803d0bee097404e888501c1023607687dc8073016400d80510172007c046801b06c2014423581410bca1aec0588a4d164e0bfc309838b0626098c01c893701a2065c1e085c281630cd43ee408d8bca02341b682d701821aec05d882504ca0f745a988850c9602c435740af861a0c3c53e405d8d221a541878659086100fe1e583c116a613cc1fe80cf038a1bda019c6910bfa140c384401f8f46007c00d803f00ba01642b387dd0f8a0c544be8811117a2afc2be843f0fde1934057893908621cbc15180530db61b2c2ed870d0dce1c7c3818033026e089a056c7c1015a1f3202ec01b00a202e401f80590c520fd4396803d0aba0172035c75f007a157409f809305cd01763e288bd0a06017201fc051003602e4035803f05ae) (ReplayFast.packedGroup 6 0x11e3f180eb00cd001e00080770042101427f8007083e0ba2017c001001200bc0508567035e02cc2fd8047009a2a6c3498b5701de2e6c3f6808b100e16b407188bf043629fc0df87d8808f000403b80210e4601aa01fc001004200fa017c001005e0b4400480470bf6003c000805d96ae2e5c56c816c801f0024010875f001e00aa028c5fb0f861f8c3e887e112822a844ba8809073a2b943d8804994b211e2023c00101061bd41f08a97021614c4263876107861bda01fc1f10eb62a5c316874c805f000400581a90d4a003c015815b16ad00ae004802105ee0d3c1b486b1007a1534073400f8002002417f8a970d2a13c4316800d8a0604ea005c001001e0024449812d059e0c8c149805b001a146c005400f80020024449836d0132003428d800e801b00bc00480b70002096416783230526129c0158075078a106c1d083fd001a0f9a017c02f00b100ee00080090646041a017c001001200bc167889306460db41ae851b168200ec01f893703320a4201dc04d00120b5c54d8b5717361a4c5cb81e301de00ea017c0010012224c19182cf0b661f7404c8059008a21e40108a9b15561faa013c00115ae1a4a00bc3b30001003e02280630fc100260048027169601640048017000200bc0d7800f0012009c1548099016602bc2fd803700921fb40268abf0b22279c3da8351060a271c3e987dd00ca2b241d88111008e0b92024c7c1009a1ebc3e587c30b2220e40a2845f0e7e202410b822f135200140ac86b1022209ba017c009001e000405080178ae6009a007c009001e2d2c013400f80b2002401382a900a2000400b8009004e0ee400785fb0122018415d8048801f0004017800f16e21bd200bc009004e0aa400b805180a202bc2e9807080a300040048c1500a2193403888970fdd014603e85910c42187c57283f300e601443f5402f804e018415d806f01ca1df200bc0010012009c1dc8017088a018200bc00103521bd43b2814b02ea063c07f802c801301640178017004e002403c8036801301b400b8027005e0024068805d013501b60008009005e02640b88036805f000400b8009004e0aa425680c500da0f4c017809700f622141528bb30a56192c56781ea80f7000425686bb0bda0234049402f804e0aa401780d10136034425482a9005e159c03d817717362d5c033869280db009c00b82a9001200bc06d8081012e01b404dc795057a1dfa04bc001005e031435d825d04c601fc202802d0b1202e41c0803d082e027c27e406d809a2d0404086bb0ace009c154808d01561a44349850301de0bfc0458387043614841a783630cea1abc03f83f7173602c45d680e30d1620fc15e827100d9020600085290996025c25f84c307922f02017c001095a1aec0a4866700fe162c2958405106a098c017407f8ab6020202ec1030f6900de02287dc802f002403f800103920994046803700020724132808d095a1aec39c842d0f6a1a4c02e801705fe0c3436980d30bea0d3c357864b140e0dfc3f7407f8012000401382a90392099404684ad0d76026c03f86910d26140c17f81eb013a17d203fc6bb07ba2094325807f159603f203fc001104a1aec03f8449126217d42e7867481271a4c17f809280ff031403f409d8ab619d204dc00103920994046856709521ce421686910d260ac418682090dde1eea049c681159a0e1a045c94100cd01fe06b8000806f1a4459385150f6603ec3f1400f8ff6040c3dc4009819a0004004836d004e0aa400785a3016a01fc06f89190f6a00dc3f78467011601e615e878e806f0004314809d066e0904149803700f101fe0008009001e02d404d84d3003a168c1b6809900fe02fc152842d0f6a1fac045ca231362022c2a88bc50149022e0ef86ad0a320882007c009004e2d0400780df0f6a039415e85d50f29003e3f58009001e009c15487b501aa022c014802b0c5a107c4bc874d168e05ac04980a68117000441a80a9084e0a440fe8576801f000437a876505fe20d44a986930c261d340bc40098fd600040e48265004e0aa4076800f0f6a03540048029005618b420f86391661002600088350152109c212867505260e1404581550012072a06acae701a902a6000883506da02a4090829281530134281812501ee03a42bf400f80021ce4298800f09b20a3405484c2801f000439c853104ca0f242638101051e07340d380f3001d040600087390a620f24263875701e7106c09040ed809a06bc1b6802701320afc39387290e0a1ed44d88a23026a21c432c86de814b1a44052869481cb26c4511877f15ce1672070c5e51269037e3c982bd0ef90376247865b0cf9035654d8a2316ae1a4c11c851d061a26c436989a90f7d017628a805c8183000459a830b005902e635d81410aba1622058c0010f7a1e1c3dd85e115b102be5be8000812b01143bb405d861e1a5a01dc0e3063d009e02c80270076168c3da87c506a202c2013c02700b1012e06080b4806f00042138752804f1ed401d80b9019a035400080cd0d76072416084ad01b6009c1e98036804f00040148027028e0cdc08040378002033406d84ad05821aec44282a5006e11440f5854d0d5a192c33c85b7052a016c52587dc806f00041528885019a036c25681c90b4610ec01b87ef0096140c02e404b802a07ac22b854d08121ab4273850f044100de21685ef006e))) (q (ReplayFast.packedGroup 6 0xd4357836f0d261a5401880a2806b00d455f85c50d5615544c483730212144c34a40358d5a1ac42e283710aa900be0058778804f04e4364864b0c7d00960108007021604e436482d90141005600a84a900370024037800b029a02d200ac00900060db404580150036012c06880c6803b034c263401580060024045801380120134037800b015a02041ae8879035a29a4153400780c201cc01080c900c1000e0018058800b015c03f84fa8007000c0038a9b002602e400a86910d26145418b802e80070074002800300ba001c54d869102da2e5c01288cf0fb900960028a9b0d26005418b8691173605b40288048803b0014003800306da01d400dc00905ae030a001c009000e2e6c54d82d70952004c34886930a0603bc00a8317003616ac2d681e300ce0e8c36b86db0ace026c39b802707d605cc1da800301220e5200dcb9b153620045d4801b127100563e58b9b1536002416b86910d26038c0f180ef0139003e099839d158a21c455f8446800f17bc00a800f000e1f72007c0090042003c043840500e60322007c00f002b00240098005002a002c00e87c5003200ec34886950c26083417f8319006a009459a81e90b7100d60058035005e10f421c88e4807700240098005002a1f142898035957e042455087ec8063081c1058af8805f1fe410b402589961264060837b168e046c1f4401d801601940a740158216008404b82fb05ee254c14d807a80270024002806f07fa254c0564007893a143c00482d7005e1a542598319062e292c348843d004a1b2c3a486fd0e560e4c0094005800a2e6c54d803b003a06bc005869316ae01dc07780750a1e148418b80250e9201b400385ab075616b42a081cf02b2027a003c03b000a2a6c00e8693035e01dc03a8b570a4200d40364005807600742f781af00ee001c005800905ae1f1400a850f1496293404a8ac9062e12cc348805f087a20ec53e80250d9600140b085a50e921bf40188465009d001e00e8009000e003a03bc00b0eee1f0c04687e2809f1044027403b803a0db43ee803b00eb2e6c54d800905ae1a4c5ab85230a4201d201dc01d0fba0db401d802f8a1e00bc3484075813a038c0ff880117522ad2026c35f03de02da017c49d0a1e002416b86950966083421e808e804f1a4434980ef0952002c071804d0b5a029436b809f09b21cdc00283eb0769007603a802f003a2e6c01387ec80eb02240048077005e007405f8b350d260bfc03a807d019a256401683c3083a0d5a05fc0bf0d2605bc17f807a817f20dc08c40b9973620045d4810e814b1a442818ae3097d023615d8034805f002c046802f0ae5023601787c5035e00d43f6402f9536002403b8613001601bc01782650172029405f80cd0786107407c83a1105e21e404685dc81130024005800700ee042c0108097014a00b417b807d0a6a0222069c5310a6a0264022802c809b01342cb4001849a0002066c7570001031644b800081830f5c00040bf8c1a000205cc0f1000102de4e08000816b2a7c00040b395820002058c1a5000102b65db8000815718d400040a9872e0002020c04d0081029e3a08000814b1ce400040a18cd2000204fc04d14fd0276026831e80ef01dc000409b851a000204ccbe90001025e54b800081272a640004091809a1b72045c84b0001021644a80008107226c00040818582000203ec085000101ee148800080f30a5c000407585260002039c32b000101c6196800080df0c8c000406b851e0002022c195000100de0c680008067064c000402f859a000200ec2c30001002e02c8045005e01ac1e9800b005e0004004809908f618f401b86f505fe28541dd400b808a00bc00e80010016159c004847b0066014e0148bdf06aa0d4c3e989ab0fde1ab426f86e88053002416b80ac803b00040228009005e01ac00e800b058a11ec014842d0c7a01bc03884d30fea016c02980210ebe1d3403982ed0055014e3ee87eb1556146425a87ef0c3a1a140294073800200fc010841f00ea0bdc27f828f03cd01c6000847b0dea14c41dd406f80161f12035c00105a202ba031c5db0f1901862028086808b00bc0228008808f176c3c94045800212c423d402f80b2018c022802f008e01840008009010613343b286f512a6087417f8a97166a132450584530c1e2d0a023c001058a00bc0318201008a01ac2b3800900de140c0438a9b0d26011c3f6800105fe08640b7829900b61fdc3e9406f80de0022031c063008a002403080010eca1bd410e832d0181018e0048063008a00bc005805d80120174037c69516ae0bfc010875f005501765a085670012140c0438a9b0d2603bc023852100ba01b65cd87cb10020c5c028405d809a2d0454d86931736002416b80e3063e014e3f7805187e6014a022c00b013201140288001005e0114100806d058a0172036c02f00d700040418009058a1bd43ae82ff007e2d0a022c02f00d601b4005809916820114024406d8002002437a82ff152e2854185406b805e2d0400082c50012018c02ec00f00b901263e1878d0fc61f841ce8347143e25d4024821680c7000404184cf01b2131429a8531077e00b45f481890dee16d2017c059005e018c00080a100c1018e031800b005e0264028c06b008a0142035c0010dea0bfc34a80658a121faa031c001005e002c0d48061813200da017c02f00b1) (q (ReplayFast.packedGroup 4 0x2c00c80010ba2002404b8073003618f42a3803701c208f42bc8682800b002c0048055000a01ac00d4015802a000a00dc0010ba2002403980710045005600085d10151004e006801a802302cc03c86f7008a0792006c00d000600042e8800b001200c41e9866d079a0cd40238011003a14242a788ed0ef1004603e8885014d003600180010012022c05d400382fa000602c8001001a006c00182a9001602bc2094001801a000c00882a90006002c00484130066000404982ff079e2202008c0090552002c037808b010a0d7443c83fd002629a411f8168801f004400787e4802302f403482a31161003e2878a4d164e010c4ad400d801a003c00a87c50fde0cfc564859914ba0fcc1aa8010801b003c00f8ac9001a143c5268b27060e1fe44ad820d157e270a006c0030c5200241fa802b05fe025c0068694803f00543e240118dbe203415186910d2614842c0400f8fba000c0088015001e009419a802914ca1fbc326801e804b002c3e2863f004a009c509400f8006004400a800f0ace0cd4029400f8f8a00bc00787ea806300cc2f3808305e6221403e8098803f2afc218801e804f142449040258f0226b43be40118fba000c31480c50bde00542d1800910fe1f140128a65004e159c18387f9157e1b64378802f0f1e1f4c00880390082) (ReplayFast.packedGroup 3 0x18001001200142ed85d9023e02c409340058026003400185a3000200541e980630cda001428780070d2a0c6400740078002174400480ab0c5212c407083f50b7a099c04b802d006e0374065803d06d20bda002c0130002005400683d30006001400380090002018c1e980030d2a1a4417f861301c2004400085d10016002402d805509721bec1d185be800f002400085d1015618a4010803f000e12c407083f502720284016826701ea005c4b38122800b0024000806307a6000c2818519008e001c002801900f202cc37d80cf0dee221407040198932))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434507 : (runProg 6 (evenMask 217) (s2434507,get4 s2434507 0) p2434507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  intro h43 h44 h51 h56 h58 h59 h61 h64 h91 h122 h123 h125 h188
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u120 := (R (R (R Z4128 u43 43) u56 56) u107 107)
  have u60 := (R (R (R Z4129 u43 43) u107 107) u124 124)
  have u63 := (R (R (R Z4131 u43 43) u107 107) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2434507 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4148,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1067 6),Z1848,(R (R Z2725 u61 61) u181 181)⟩,⟨Z460,Z1286,Z2011,(R u120 Z2910 120)⟩,⟨(R u70 Z677 70),Z1482,(R (R Z2328 u105 105) u125 125),Z3470⟩,⟨(R Z868 u2 2),Z1627,Z2476,Z4027⟩⟩,⟨⟨(R u6 Z262 6),Z1105,Z1889,Z2771⟩,⟨(R (R Z553 u44 44) u140 140),(R u91 Z1365 91),(R u57 Z2074 57),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u71 Z727 71),Z1505,Z2346,Z3553⟩,⟨(R u51 Z905 51),(R (R Z1687 u105 105) u113 113),(R u57 Z2506 57),Z4052⟩⟩,⟨⟨(R u1 Z370 1),(R u71 Z1150 71),(R Z1926 u166 166),(R u120 Z2793 120)⟩,⟨(R Z601 u5 5),(R u91 Z1402 91),(R Z2165 u105 105),Z3318⟩,⟨Z775,Z1526,Z2369,Z3651⟩,⟨Z980,Z1722,(R (R Z2592 u113 113) u122 122),Z4090⟩⟩,⟨⟨Z428,(R u120 Z1202 120),(R u7 Z1973 7),(R u120 Z2887 120)⟩,⟨(R u6 Z638 6),Z1439,Z2281,Z3384⟩,⟨(R u1 Z806 1),Z1563,(R (R Z2431 u107 107) u127 127),Z3816⟩,⟨Z1032,(R (R Z1768 u3 3) u43 43),(R u60 Z2662 60),Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u6 Z1074 6),Z1852,(R (R Z2747 u113 113) u125 125)⟩,⟨(R Z469 u66 66),(R (R Z1294 u58 58) u154 154),(R (R Z2035 u8 8) u56 56),(R u57 Z2928 57)⟩,⟨(R u7 Z688 7),Z1487,Z2332,Z3491⟩,⟨Z876,Z1636,Z2484,Z4035⟩⟩,⟨⟨(R u70 Z278 70),(R u7 Z1120 7),(R Z1900 u69 69),(R u120 Z2780 120)⟩,⟨Z568,Z1375,Z2117,(R Z3210 u122 122)⟩,⟨Z735,Z1511,Z2356,Z3586⟩,⟨(R u91 Z929 91),Z1698,Z2560,Z4056⟩⟩,⟨⟨(R u1 Z379 1),(R u71 Z1156 71),(R u70 Z1941 70),Z2804⟩,⟨Z610,(R u91 Z1407 91),(R Z2169 u122 122),Z3323⟩,⟨Z784,Z1531,Z2377,Z3670⟩,⟨Z992,Z1730,(R (R (R u51 Z2616 51) u59 59) u179 179),Z4094⟩⟩,⟨⟨Z437,(R u57 Z1223 57),(R u7 Z1978 7),(R u120 Z2892 120)⟩,⟨(R u6 Z648 6),(R (R Z1453 u61 61) u157 157),(R (R Z2299 u61 61) u173 173),Z3390⟩,⟨(R u65 Z824 65),(R u91 Z1572 91),Z2439,Z3866⟩,⟨Z1039,(R (R (R Z1798 u67 67) u107 107) u115 115),Z2689,(R (R Z4123 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z161,(R u70 Z1089 70),(R Z1875 u5 5),(R (R Z2752 u113 113) u125 125)⟩,⟨(R u91 Z503 91),(R (R Z1317 u89 89) u122 122),(R u120 Z2045 120),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z701 7),Z1492,Z2336,Z3517⟩,⟨Z884,(R u1 Z1644 1),(R u57 (R u51 Z2490 51) 57),Z4039⟩⟩,⟨⟨(R u7 Z296 7),(R u7 Z1127 7),(R u6 Z1914 6),Z2784⟩,⟨Z576,Z1389,Z2135,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z755,Z1516,Z2360,Z3613⟩,⟨Z952,Z1707,(R (R Z2567 u58 58) u178 178),Z4078⟩⟩,⟨⟨(R u1 Z386 1),Z1174,(R u70 Z1949 70),(R u51 Z2819 51)⟩,⟨Z618,Z1415,Z2267,Z3353⟩,⟨(R Z790 u72 72),(R u63 Z1538 63),(R u63 Z2390 63),Z3743⟩,⟨Z1000,(R Z1741 u66 66),Z2647,Z4102⟩⟩,⟨⟨(R Z446 u2 2),(R u57 Z1235 57),(R u71 Z1994 71),(R u120 Z2900 120)⟩,⟨(R u70 Z661 70),Z1462,Z2304,Z3417⟩,⟨Z847,Z1595,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4018⟩,⟨Z1048,(R (R Z1824 u44 44) u164 164),Z2701,(R (R Z4130 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u70 Z1097 70),Z1881,Z2760⟩,⟨Z527,(R Z1321 u122 122),(R u120 Z2054 120),Z3198⟩,⟨(R u71 Z720 71),Z1497,Z2341,Z3545⟩,⟨(R Z894 u66 66),(R u1 Z1653 1),(R u57 (R u51 Z2499 51) 57),Z4046⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1142 71),(R u6 Z1921 6),Z2788⟩,⟨Z580,(R u60 Z1393 60),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3306⟩,⟨(R Z763 u8 8),Z1520,Z2365,Z3641⟩,⟨(R Z975 u148 148),(R Z1717 u2 2),Z2586,Z4082⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1194,Z1958,(R u63 (R u51 Z2824 51) 63)⟩,⟨(R Z627 u69 69),Z1429,(R (R Z2274 u107 107) u124 124),Z3376⟩,⟨(R u1 Z798 1),(R u63 Z1550 63),(R Z2404 u43 43),Z3757⟩,⟨Z1004,(R Z1745 u66 66),(R u60 (R u51 Z2655 51) 60),Z4108⟩⟩,⟨⟨Z453,Z1275,(R u71 Z2002 71),(R u120 Z2906 120)⟩,⟨(R u70 Z670 70),(R Z1478 u125 125),(R (R Z2323 u105 105) u125 125),Z3443⟩,⟨Z858,(R (R Z1612 u64 64) u160 160),Z2467,(R (R Z4022 u43 43) u107 107)⟩,⟨(R Z1056 u69 69),Z1836,Z2707,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4151,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1069 6),Z1849,(R (R Z2726 u61 61) u181 181)⟩,⟨Z463,(R (R Z1291 u58 58) u154 154),Z2016,(R u120 Z2911 120)⟩,⟨(R u70 Z679 70),Z1484,Z2329,Z3472⟩,⟨Z872,Z1629,Z2479,Z4030⟩⟩,⟨⟨(R u6 Z263 6),(R u7 Z1113 7),Z1890,(R Z2775 u56 56)⟩,⟨Z554,(R u123 (R u91 Z1366 91) 123),(R u57 Z2081 57),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u71 Z729 71),Z1508,Z2348,Z3555⟩,⟨(R (R Z919 u3 3) u27 27),Z1693,Z2541,(R (R Z4053 u43 43) u107 107)⟩⟩,⟨⟨(R u1 Z373 1),(R u71 Z1152 71),(R u70 Z1935 70),(R u120 Z2794 120)⟩,⟨(R Z602 u5 5),(R u91 Z1403 91),(R (R Z2166 u105 105) u122 122),Z3319⟩,⟨Z777,Z1528,Z2371,Z3661⟩,⟨Z981,Z1724,(R Z2593 u122 122),Z4091⟩⟩,⟨⟨Z431,(R u120 Z1204 120),(R u7 Z1974 7),(R u120 Z2888 120)⟩,⟨(R u6 Z641 6),(R (R Z1450 u61 61) u157 157),Z2283,Z3385⟩,⟨(R u1 Z811 1),(R u91 Z1565 91),(R (R Z2433 u107 107) u127 127),Z3817⟩,⟨Z1034,Z1773,(R u60 Z2667 60),Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u6 Z1076 6),Z1860,(R (R Z2748 u113 113) u125 125)⟩,⟨(R Z472 u66 66),(R (R Z1295 u58 58) u154 154),(R (R Z2036 u8 8) u56 56),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u7 Z694 7),Z1488,Z2333,Z3495⟩,⟨Z878,Z1637,Z2485,Z4036⟩⟩,⟨⟨(R u70 Z279 70),(R u7 Z1122 7),(R Z1901 u69 69),(R u120 Z2781 120)⟩,⟨Z569,Z1386,Z2122,(R u63 Z3231 63)⟩,⟨Z739,Z1512,Z2357,Z3602⟩,⟨(R u91 Z935 91),Z1701,(R (R Z2562 u58 58) u178 178),Z4058⟩⟩,⟨⟨(R u1 Z382 1),Z1158,(R u70 Z1944 70),Z2806⟩,⟨Z612,(R u91 Z1409 91),Z2260,Z3325⟩,⟨(R Z786 u72 72),Z1532,Z2381,Z3689⟩,⟨Z995,Z1731,(R (R (R u51 Z2618 51) u59 59) u179 179),Z4095⟩⟩,⟨⟨Z440,(R u57 Z1225 57),(R u71 Z1988 71),(R u120 Z2895 120)⟩,⟨(R u6 Z650 6),(R (R Z1454 u61 61) u157 157),(R (R Z2300 u61 61) u173 173),Z3412⟩,⟨(R u65 Z830 65),(R Z1584 u127 127),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3868⟩,⟨Z1041,Z1799,(R u120 Z2692 120),(R (R Z4124 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u70 Z1091 70),(R Z1878 u5 5),Z2753⟩,⟨(R u91 Z506 91),(R (R Z1318 u89 89) u122 122),Z2048,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z706 7),Z1493,Z2337,Z3519⟩,⟨Z886,(R u1 Z1647 1),(R u57 Z2493 57),Z4040⟩⟩,⟨⟨(R u7 Z297 7),(R u7 Z1129 7),(R u6 Z1915 6),Z2785⟩,⟨Z577,(R u60 Z1390 60),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z758,Z1517,Z2361,Z3632⟩,⟨Z958,Z1710,Z2579,Z4079⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z1186 u8 8) u56 56),(R u70 Z1950 70),(R u63 Z2820 63)⟩,⟨Z619,Z1418,(R (R Z2270 u107 107) u124 124),Z3372⟩,⟨(R Z791 u72 72),(R u63 Z1543 63),(R u63 Z2392 63),Z3746⟩,⟨Z1001,(R Z1742 u66 66),(R u60 (R u51 Z2649 51) 60),(R (R Z4103 u43 43) u107 107)⟩⟩,⟨⟨Z448,(R Z1237 u27 27),(R u71 Z1997 71),(R u120 Z2901 120)⟩,⟨(R u70 Z664 70),Z1468,Z2306,Z3424⟩,⟨Z849,Z1601,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4019⟩,⟨(R Z1051 u69 69),(R (R Z1825 u44 44) u164 164),Z2703,Z4132⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u70 Z1099 70),Z1883,Z2761⟩,⟨Z538,(R u123 (R u91 Z1355 91) 123),(R Z2059 u72 72),Z3199⟩,⟨(R u71 Z721 71),Z1499,Z2342,Z3546⟩,⟨(R Z895 u66 66),(R u1 Z1655 1),(R u57 (R u51 Z2502 51) 57),Z4049⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z1144 71),(R u6 Z1923 6),(R u120 Z2790 120)⟩,⟨Z590,(R u60 Z1394 60),Z2158,(R u120 Z3310 120)⟩,⟨Z769,Z1522,Z2366,Z3642⟩,⟨(R Z976 u148 148),(R Z1718 u2 2),(R (R Z2588 u113 113) u122 122),Z4083⟩⟩,⟨⟨Z421,(R u120 Z1196 120),(R u7 Z1965 7),(R u120 Z2835 120)⟩,⟨(R Z630 u69 69),Z1430,Z2276,Z3378⟩,⟨(R u1 Z800 1),(R Z1555 u27 27),Z2410,Z3810⟩,⟨Z1022,Z1746,(R u60 (R u51 Z2656 51) 60),Z4111⟩⟩,⟨⟨Z454,Z1277,(R u71 Z2003 71),(R u120 Z2907 120)⟩,⟨(R u70 Z673 70),(R (R Z1479 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),Z3445⟩,⟨Z860,(R (R Z1613 u64 64) u160 160),Z2470,Z4023⟩,⟨Z1057,Z1837,Z2712,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4160,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1071 6),Z1850,Z2736⟩,⟨Z466,(R (R Z1292 u58 58) u154 154),Z2022,(R u57 Z2926 57)⟩,⟨Z682,Z1485,Z2330,Z3473⟩,⟨Z873,Z1634,Z2482,Z4032⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u7 Z1116 7),Z1892,(R Z2776 u56 56)⟩,⟨Z557,(R u123 (R u91 Z1368 91) 123),(R u57 Z2083 57),(R Z3208 u125 125)⟩,⟨(R u71 Z730 71),Z1509,Z2351,Z3560⟩,⟨Z925,Z1695,Z2547,Z4054⟩⟩,⟨⟨(R u1 Z376 1),(R u71 Z1153 71),(R u70 Z1938 70),Z2796⟩,⟨Z607,(R u91 Z1404 91),(R (R Z2167 u105 105) u122 122),Z3320⟩,⟨Z778,Z1529,Z2372,Z3663⟩,⟨Z984,Z1725,(R u51 Z2613 51),(R (R Z4092 u43 43) u107 107)⟩⟩,⟨⟨Z433,(R u120 Z1207 120),(R u7 Z1976 7),(R u120 Z2890 120)⟩,⟨(R u6 Z642 6),(R (R Z1451 u61 61) u157 157),Z2289,Z3386⟩,⟨(R Z814 u145 145),(R u91 Z1566 91),(R (R Z2434 u107 107) u127 127),Z3823⟩,⟨Z1035,(R (R (R Z1796 u67 67) u107 107) u115 115),(R u120 Z2685 120),Z4118⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u6 Z1077 6),Z1869,(R Z2750 u125 125)⟩,⟨(R (R (R Z500 u3 3) u27 27) u43 43),Z1307,Z2038,Z3158⟩,⟨(R u7 Z695 7),Z1490,Z2334,Z3501⟩,⟨Z880,Z1638,Z2486,Z4037⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u7 Z1124 7),Z1905,(R u120 Z2782 120)⟩,⟨Z574,Z1387,Z2124,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z745,Z1513,Z2358,Z3610⟩,⟨(R (R Z947 u67 67) u115 115),Z1704,(R (R Z2563 u58 58) u178 178),Z4061⟩⟩,⟨⟨(R u1 Z383 1),Z1163,(R u70 Z1946 70),(R u63 (R u51 Z2817 51) 63)⟩,⟨Z613,Z1412,Z2262,Z3328⟩,⟨(R Z787 u72 72),Z1533,Z2382,Z3696⟩,⟨Z998,Z1733,(R (R (R u51 Z2619 51) u59 59) u179 179),Z4097⟩⟩,⟨⟨(R Z442 u2 2),(R u57 Z1226 57),(R u71 Z1991 71),(R u120 Z2896 120)⟩,⟨(R u6 Z651 6),Z1456,(R (R Z2301 u61 61) u173 173),Z3413⟩,⟨(R (R Z840 u89 89) u113 113),Z1587,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4015⟩,⟨Z1043,(R (R Z1820 u44 44) u164 164),(R (R Z2697 u115 115) u124 124),(R (R Z4125 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u70 Z1093 70),Z1879,Z2758⟩,⟨(R u91 Z512 91),(R (R Z1319 u89 89) u122 122),(R u120 Z2049 120),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z714 71),Z1494,Z2339,Z3522⟩,⟨Z889,(R u1 Z1649 1),(R u57 Z2496 57),Z4041⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u7 Z1130 7),(R u6 Z1918 6),Z2786⟩,⟨Z578,(R u60 Z1391 60),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z3304 120)⟩,⟨(R Z760 u8 8),Z1518,Z2362,Z3633⟩,⟨(R Z972 u148 148),(R Z1715 u2 2),Z2580,(R (R Z4080 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z399 65),(R (R Z1187 u8 8) u56 56),(R u70 Z1951 70),(R u63 Z2821 63)⟩,⟨Z622,(R Z1427 u124 124),(R (R Z2272 u107 107) u124 124),Z3373⟩,⟨Z792,(R u63 Z1544 63),(R u63 Z2396 63),Z3749⟩,⟨Z1002,(R Z1743 u66 66),(R u51 Z2650 51),Z4105⟩⟩,⟨⟨Z450,Z1269,(R u71 Z1999 71),(R u120 Z2902 120)⟩,⟨(R u70 Z667 70),(R (R Z1476 u89 89) u125 125),Z2311,Z3427⟩,⟨Z854,(R (R Z1609 u64 64) u160 160),Z2464,Z4020⟩,⟨(R Z1053 u69 69),Z1828,Z2704,Z4133⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u70 Z1100 70),Z1884,Z2762⟩,⟨(R (R Z550 u44 44) u140 140),(R u123 (R u91 Z1357 91) 123),(R u57 Z2070 57),Z3200⟩,⟨(R u71 Z723 71),Z1500,Z2343,Z3547⟩,⟨Z898,(R u65 Z1670 65),(R u57 (R u51 Z2503 51) 57),Z4050⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u71 Z1146 71),(R u6 Z1924 6),(R u120 Z2791 120)⟩,⟨Z596,(R u60 Z1395 60),Z2161,(R (R Z3313 u124 124) u127 127)⟩,⟨Z771,Z1523,Z2367,Z3644⟩,⟨(R Z977 u148 148),Z1720,(R (R Z2589 u113 113) u122 122),Z4085⟩⟩,⟨⟨Z424,(R u120 Z1198 120),(R u7 Z1967 7),(R u120 Z2836 120)⟩,⟨Z633,Z1431,Z2278,Z3380⟩,⟨(R u1 Z802 1),(R u91 Z1561 91),Z2412,Z3811⟩,⟨(R Z1025 u5 5),(R u51 Z1749 51),(R u51 Z2657 51),(R (R Z4113 u43 43) u107 107)⟩⟩,⟨⟨Z457,Z1280,(R u71 Z2004 71),(R u120 Z2908 120)⟩,⟨(R u70 Z674 70),(R (R Z1480 u89 89) u125 125),(R Z2326 u125 125),Z3446⟩,⟨Z863,Z1617,Z2471,Z4024⟩,⟨(R u6 Z1063 6),Z1839,(R (R Z2721 u61 61) u181 181),Z4142⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u6 Z1073 6),Z1851,Z2742⟩,⟨(R Z468 u66 66),(R (R Z1293 u58 58) u154 154),(R (R Z2034 u8 8) u56 56),(R u57 Z2927 57)⟩,⟨Z686,Z1486,Z2331,Z3488⟩,⟨Z875,Z1635,Z2483,Z4034⟩⟩,⟨⟨(R u70 Z277 70),(R u7 Z1118 7),Z1895,(R Z2777 u56 56)⟩,⟨Z566,(R u91 (R Z1369 u89 89) 91),(R Z2086 u43 43),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u71 Z732 71),Z1510,Z2352,Z3581⟩,⟨(R u91 Z926 91),Z1696,Z2548,Z4055⟩⟩,⟨⟨(R u1 Z377 1),(R u71 Z1155 71),(R u70 Z1940 70),Z2797⟩,⟨Z609,(R u91 Z1406 91),(R (R Z2168 u105 105) u122 122),Z3321⟩,⟨Z781,Z1530,Z2374,Z3668⟩,⟨Z990,Z1727,(R (R (R u51 Z2615 51) u59 59) u179 179),Z4093⟩⟩,⟨⟨Z434,(R Z1210 u72 72),(R u7 Z1977 7),(R u120 Z2891 120)⟩,⟨(R u6 Z647 6),(R (R Z1452 u61 61) u157 157),(R (R Z2297 u61 61) u173 173),Z3388⟩,⟨(R u65 Z821 65),(R u91 Z1571 91),Z2435,Z3854⟩,⟨Z1037,(R (R (R Z1797 u67 67) u107 107) u115 115),(R u120 Z2686 120),Z4121⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u70 Z1086 70),(R Z1874 u5 5),(R (R Z2751 u113 113) u125 125)⟩,⟨Z501,Z1312,(R u120 Z2043 120),Z3178⟩,⟨(R u7 Z700 7),Z1491,Z2335,Z3505⟩,⟨Z882,Z1639,Z2487,(R (R Z4038 u43 43) u107 107)⟩⟩,⟨⟨(R u7 Z295 7),(R u7 Z1126 7),(R u6 Z1912 6),(R u120 Z2783 120)⟩,⟨Z575,(R u60 Z1388 60),Z2126,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z749,Z1514,Z2359,Z3611⟩,⟨Z951,Z1705,(R (R Z2565 u58 58) u178 178),Z4077⟩⟩,⟨⟨(R u1 Z385 1),Z1168,(R u70 Z1947 70),(R u51 Z2818 51)⟩,⟨Z616,Z1413,Z2264,Z3351⟩,⟨(R Z789 u72 72),Z1534,(R u63 Z2385 63),Z3703⟩,⟨Z999,Z1736,(R (R (R u51 Z2620 51) u59 59) u179 179),Z4100⟩⟩,⟨⟨(R Z443 u2 2),(R u57 Z1234 57),(R u71 Z1993 71),(R u120 Z2897 120)⟩,⟨(R u6 Z653 6),Z1457,(R (R Z2302 u61 61) u173 173),Z3415⟩,⟨Z845,Z1590,(R (R Z2459 u64 64) u176 176),Z4016⟩,⟨Z1045,(R (R Z1823 u44 44) u164 164),Z2700,(R (R Z4127 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z187,(R u70 Z1095 70),Z1880,Z2759⟩,⟨(R (R Z522 u67 67) u107 107),(R (R Z1320 u89 89) u122 122),(R u120 Z2051 120),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R u71 Z717 71),Z1496,Z2340,Z3524⟩,⟨(R Z892 u66 66),(R u1 Z1650 1),(R u57 Z2497 57),Z4043⟩⟩,⟨⟨(R u71 Z311 71),(R u71 Z1139 71),(R u6 Z1920 6),Z2787⟩,⟨Z579,Z1392,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z3305 120)⟩,⟨(R Z761 u8 8),Z1519,Z2363,Z3635⟩,⟨(R Z973 u148 148),(R Z1716 u2 2),Z2583,Z4081⟩⟩,⟨⟨(R u65 Z405 65),Z1191,Z1952,(R u63 (R u51 Z2823 51) 63)⟩,⟨Z625,Z1428,(R (R Z2273 u107 107) u124 124),Z3375⟩,⟨(R u1 Z795 1),(R u63 Z1549 63),(R u63 Z2398 63),Z3756⟩,⟨Z1003,(R Z1744 u66 66),(R u51 Z2651 51),Z4106⟩⟩,⟨⟨Z451,Z1274,(R u71 Z2000 71),(R u120 Z2903 120)⟩,⟨(R u70 Z668 70),(R (R Z1477 u89 89) u125 125),Z2317,Z3441⟩,⟨Z856,(R (R Z1610 u64 64) u160 160),Z2466,Z4021⟩,⟨(R Z1054 u69 69),Z1833,Z2706,Z4135⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u70 Z1103 70),Z1886,Z2770⟩,⟨(R (R Z552 u44 44) u140 140),(R u123 (R u91 Z1358 91) 123),(R u57 Z2072 57),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u71 Z726 71),Z1502,Z2345,Z3550⟩,⟨(R u51 Z902 51),(R u65 Z1673 65),(R u57 Z2505 57),Z4051⟩⟩,⟨⟨Z368,(R u71 Z1148 71),(R u6 Z1925 6),(R u120 Z2792 120)⟩,⟨Z599,(R Z1396 u27 27),(R (R Z2164 u105 105) u122 122),Z3317⟩,⟨Z772,Z1525,Z2368,Z3645⟩,⟨Z978,Z1721,(R (R Z2591 u113 113) u122 122),Z4088⟩⟩,⟨⟨Z425,Z1200,(R u7 Z1968 7),(R (R Z2858 u115 115) u127 127)⟩,⟨(R u6 Z635 6),Z1433,Z2280,Z3382⟩,⟨(R u1 Z804 1),Z1562,(R (R Z2429 u107 107) u127 127),Z3813⟩,⟨(R Z1027 u5 5),(R u51 Z1752 51),(R u60 Z2661 60),Z4114⟩⟩,⟨⟨Z459,Z1281,Z2005,(R u120 Z2909 120)⟩,⟨(R u70 Z676 70),Z1481,(R (R Z2327 u105 105) u125 125),Z3469⟩,⟨(R Z866 u2 2),Z1621,Z2474,Z4025⟩,⟨(R u6 Z1065 6),Z1842,(R (R Z2722 u61 61) u181 181),Z4145⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434507 ok2434507)
