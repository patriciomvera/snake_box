import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13577312605488510992432) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 3187075) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570860085) (lf 52233044189211)) (node (node (lf 1695889) (lf 1720444884026638398) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 1572999) (lf 129204361732267) (lf 129204361732267)) (lf 106115691389089) (lf 14967087313)) (node (node (lf 84023517438318590189256710) (lf 3195157) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030849705) (lf 119856968712216) (lf 132503030849705) (lf 132503030849705)) (lf 44535120453641) (lf 128108608413863)) (node (node (lf 2080595991) (lf 3424585) (lf 2080595991) (lf 2080595991)) (node (lf 855785096552431766) (lf 1572950) (lf 855785096552431766) (lf 855785096552431766)) (lf 1712209) (lf 68726792429613))) (node (node (node (lf 1089541) (lf 141303419347153) (lf 1089541) (lf 1089541)) (node (lf 100616656707747) (lf 1089543) (lf 100616656707747) (lf 100616656707747)) (lf 106115557138605) (lf 122610245001371)) (node (node (lf 1204243) (lf 17249067257) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 16107233392) (lf 4094042157) (lf 4094042157)) (lf 5570601027) (lf 6913040483)) (node (node (lf 101715631349909) (lf 3375401) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959840803) (lf 125355600674856) (lf 3959840803) (lf 3959840803)) (lf 129206509461699) (lf 62129454243881)) (node (node (lf 8191210140627843104918) (lf 3178841) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107974297) (lf 16643981384) (lf 101717107974297) (lf 101717107974297)) (lf 5839151123) (lf 139104396091565))) (node (node (node (lf 1630343) (lf 1859763) (lf 1630343) (lf 1630343)) (node (lf 31338833174565) (lf 589829) (lf 31338833174565) (lf 31338833174565)) (lf 69823216705591) (lf 16980353243)) (node (node (lf 7748434236364146507923) (lf 3162371) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 12483436602) (lf 1433647) (lf 1433647)) (lf 55530236715075) (lf 1876069)) (node (node (lf 120407194837147) (lf 3424565) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538930286613) (lf 15704948788) (lf 33538930286613) (lf 33538930286613)) (lf 100344827939109294114947140) (lf 128108608659625)) (node (node (lf 6644097059) (lf 3391845) (lf 6644097059) (lf 6644097059)) (node (lf 136902151184537) (lf 16107044950) (lf 136902151184537) (lf 136902151184537)) (lf 51132995510293) (lf 69826438291503))) (node (node (node (lf 1417349) (lf 1711436585126035516) (lf 1417349) (lf 1417349)) (node (lf 128104447402121) (lf 16643981317) (lf 128104447402121) (lf 128104447402121)) (lf 105015911309487) (lf 52232909938767)) (node (node (lf 117108525703317) (lf 3178765) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226795) (lf 1917073) (lf 12819226795) (lf 12819226795)) (lf 1630279) (lf 1062977070778040516)) (node (node (lf 4093878293) (lf 3522875) (lf 4093878293) (lf 4093878293)) (node (lf 846776247694688404) (lf 138550679928886) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449731147) (lf 130307900137643)) (node (node (lf 55528894308389) (lf 3441009) (lf 55528894308389) (lf 55528894308389)) (node (lf 105016045559963) (lf 139653278580836) (lf 105016045559963) (lf 105016045559963)) (lf 47834326425623) (lf 140203773485231)))) (node (node (node (node (lf 548899) (lf 13577312604388730732592) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 3416479) (lf 30239321546787) (lf 30239321546787)) (lf 68723570810909) (lf 12765570287955625000986)) (node (node (lf 1433759) (lf 141304358756543) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 14228185172) (lf 102816082649251) (lf 102816082649251)) (lf 106115557171361) (lf 14966988961)) (node (node (lf 711652314142883974) (lf 3227927) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132504104607917) (lf 131951596797976) (lf 132504104607917) (lf 132504104607917)) (lf 99135754491495030974873608) (lf 1071984270166999206)) (node (node (lf 6375596055) (lf 3342667) (lf 6375596055) (lf 6375596055)) (node (lf 31339772813337) (lf 1917120) (lf 31339772813337) (lf 31339772813337)) (lf 14027448525) (lf 139104396091627))) (node (node (node (lf 565253) (lf 132506789224625) (lf 565253) (lf 565253)) (node (lf 127005875314855) (lf 10200743941) (lf 127005875314855) (lf 127005875314855)) (lf 139101174472861) (lf 999920078253801626)) (node (node (lf 5570207763) (lf 17249067201) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 16912539772) (lf 7315365933) (lf 7315365933)) (lf 6644392003) (lf 6913024035)) (node (node (lf 828746454143238280) (lf 3506473) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12148170915) (lf 136350717116456) (lf 12148170915) (lf 12148170915)) (lf 1053955576194228418) (lf 66528037642341)) (node (node (lf 10805829785) (lf 3440987) (lf 10805829785) (lf 10805829785)) (node (lf 136902151184567) (lf 119860995244116) (lf 136902151184567) (lf 136902151184567)) (lf 14295916739) (lf 9298240007368016167084))) (node (node (node (lf 684626317392527492) (lf 206716307046456) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57728185999397) (lf 704517) (lf 57728185999397) (lf 57728185999397)) (lf 69823216672799) (lf 121510733455517)) (node (node (lf 46732801122323) (lf 3227907) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 1187912) (lf 7449485359) (lf 7449485359)) (lf 55531042054213) (lf 13134568226422340206628)) (node (node (lf 102815008776339) (lf 3359031) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464594523139899412) (lf 139650057355316) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906480331) (lf 136905372803301)) (node (node (lf 12013838499) (lf 3359079) (lf 12013838499) (lf 12013838499)) (node (lf 9150449853405433594008) (lf 125358956118106) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 121510330671253) (lf 140203907735787))) (node (node (node (lf 1679533) (lf 141304224653501) (lf 1679533) (lf 1679533)) (node (lf 128104447385737) (lf 17046683653) (lf 128104447385737) (lf 128104447385737)) (lf 140200551866527) (lf 69825364451359)) (node (node (lf 7822122132367603810436) (lf 3293453) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040583343) (lf 16644186232) (lf 16040583343) (lf 16040583343)) (lf 56630151028807) (lf 1062977070777794724)) (node (node (lf 10805813403) (lf 3309885) (lf 10805813403) (lf 10805813403)) (node (lf 34638441930775) (lf 116560715481146) (lf 34638441930775) (lf 34638441930775)) (lf 100949364644900102929465414) (lf 1071986469458690250)) (node (node (lf 95119098552483) (lf 3391859) (lf 95119098552483) (lf 95119098552483)) (node (lf 105015911276715) (lf 138553901154406) (lf 105015911276715) (lf 105015911276715)) (lf 5839167513) (lf 9372026984762366017710)))) (node (node (node (node (lf 1597573) (lf 132507192107185) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 3539325) (lf 56628540153895) (lf 56628540153895)) (lf 106115557187757) (lf 122610379350227)) (node (node (lf 1187857) (lf 140754602934462) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 14630838362) (lf 837765199746654370) (lf 837765199746654370)) (lf 7121298999747529801888) (lf 17248788641)) (node (node (lf 1253401) (lf 3277083) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497287824) (lf 98967321215016) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1486230763086635074) (lf 1071983720075411622)) (node (node (lf 12819112095) (lf 3178833) (lf 12819112095) (lf 12819112095)) (node (lf 66524279136281) (lf 17047224446) (lf 66524279136281) (lf 66524279136281)) (lf 1080978823360118928) (lf 130307900350669))) (node (node (node (lf 1613957) (lf 9445818464107209818288) (lf 1613957) (lf 1613957)) (node (lf 127005875364007) (lf 12080021509) (lf 127005875364007) (lf 127005875364007)) (lf 9298023808194401697964) (lf 68725718605909)) (node (node (lf 10134659219) (lf 17249050865) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 10201735192) (lf 15906218155) (lf 15906218155)) (lf 15235326147) (lf 15369789635)) (node (node (lf 32437673631771) (lf 3244331) (lf 32437673631771) (lf 32437673631771)) (node (lf 12282388627) (lf 102266661453876) (lf 12282388627) (lf 12282388627)) (lf 6241755211) (lf 66527500738601)) (node (node (lf 12953329821) (lf 3211615) (lf 12953329821) (lf 12953329821)) (node (lf 106115288703145) (lf 131955623329876) (lf 106115288703145) (lf 106115288703145)) (lf 981901281160872082) (lf 9298240007367613317292))) (node (node (node (lf 630801) (lf 17181909176) (lf 630801) (lf 630801)) (node (lf 89464347826474012186542088) (lf 15301640197) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691405487) (lf 16980353237)) (node (node (lf 83418980732527781374738436) (lf 3416479) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 1187926) (lf 4228243495) (lf 4228243495)) (lf 125907840311491) (lf 128108474425541)) (node (node (lf 837756402579759250) (lf 3522871) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996995733) (lf 116560447045686) (lf 103915996995733) (lf 103915996995733)) (lf 14832738501) (lf 1117024664621465828)) (node (node (lf 15235080355) (lf 3539303) (lf 15235080355) (lf 15235080355)) (node (lf 1531963) (lf 136354072559706) (lf 1531963) (lf 1531963)) (lf 990909030104334484) (lf 132507192058063))) (node (node (node (lf 647185) (lf 140754468700348) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 10201653272) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9371810785588751548590) (lf 14967070927)) (node (node (lf 1237015) (lf 3244303) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 92369177608216) (lf 62125695672361) (lf 62125695672361)) (lf 98530627489893313900199942) (lf 56631493189671)) (node (node (lf 10805813397) (lf 3309887) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579116744491030) (lf 126456320278586) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16040730831) (lf 1071985919098699946)) (node (node (lf 125905692565667) (lf 3539315) (lf 125905692565667) (lf 125905692565667)) (node (lf 855787295844221098) (lf 16913350780) (lf 855787295844221098) (lf 855787295844221098)) (lf 8120868937) (lf 9372022478413690945710)))) (node (node (node (node (lf 1335443) (lf 132507191877809) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 3441023) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 103916399665309) (lf 121510733439131)) (node (node (lf 1187977) (lf 141304359002353) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 15436144742) (lf 1417261) (lf 1417261)) (lf 9445602264933327044768) (lf 1153043565163184288)) (node (node (lf 88520954929301) (lf 3309861) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187619) (lf 11274879016) (lf 3557187619) (lf 3557187619)) (lf 120410282221763) (lf 57731273498697)) (node (node (lf 14966579355) (lf 3424597) (lf 14966579355) (lf 14966579355)) (node (lf 66524279021593) (lf 15301640264) (lf 66524279021593) (lf 66524279021593)) (lf 5704933443) (lf 139104396091621))) (node (node (node (lf 581639) (lf 811059) (lf 581639) (lf 581639)) (node (lf 8486322024707362447494) (lf 12482723845) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9298023808193998979228) (lf 68725718556701)) (node (node (lf 10403111059) (lf 141303956250817) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 12080783412) (lf 12684992677) (lf 12684992677)) (lf 14161633475) (lf 15504007331)) (node (node (lf 50031738707987) (lf 3244337) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482805) (lf 12080300084) (lf 1482805) (lf 1482805)) (lf 7315529805) (lf 62129453998121)) (node (node (lf 2617548835) (lf 3162467) (lf 2617548835) (lf 2617548835)) (node (lf 136901614280873) (lf 14630469718) (lf 136901614280873) (lf 136901614280873)) (lf 46734814781461) (lf 62129856897071))) (node (node (node (lf 9887797121271134814212) (lf 68726792364093) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 1916933) (lf 101716168335525) (lf 101716168335525)) (lf 106115691372703) (lf 139103053717709)) (node (node (lf 99516339626131) (lf 3547567) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 15302008932) (lf 11879702695) (lf 11879702695)) (lf 1026932878448541828) (lf 130307766132933)) (node (node (lf 1946378261) (lf 3359035) (lf 1946378261) (lf 1946378261)) (node (lf 103915996881045) (lf 126456051843126) (lf 103915996881045) (lf 103915996881045)) (lf 1695823) (lf 1117024664621465768)) (node (node (lf 1351717) (lf 3309935) (lf 1351717) (lf 1351717)) (node (lf 11584834534455804051482) (lf 15705342052) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6376054807) (lf 140203773485287))) (node (node (node (lf 647199) (lf 69826438225983) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 12214255623) (lf 1400875) (lf 1400875)) (lf 9371806279240076607646) (lf 17114587295)) (node (node (lf 47832447000599) (lf 3473683) (lf 47832447000599) (lf 47832447000599)) (node (lf 97318524526761) (lf 12886147096) (lf 97318524526761) (lf 97318524526761)) (lf 126457663250566) (lf 13208364209916567142438)) (node (node (lf 14832345237) (lf 3227973) (lf 14832345237) (lf 14832345237)) (node (lf 105015642841255) (lf 138550948364346) (lf 105015642841255) (lf 105015642841255)) (lf 14966972615) (lf 62129722662957)) (node (node (lf 125906229469349) (lf 3424633) (lf 125906229469349) (lf 125906229469349)) (node (lf 855786745484361882) (lf 139654083887216) (lf 855786745484361882) (lf 855786745484361882)) (lf 1549304248285167688) (lf 62129856946225))))) (node (node (node (node (node (lf 286727) (lf 111225344864161882050265136) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 3219847) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723570860077) (lf 51133398278171)) (node (node (lf 1302663) (lf 1720444884026638398) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 589831) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744825) (lf 17248805085)) (node (node (lf 100615582834835) (lf 3227925) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607919) (lf 125354526933016) (lf 132504104607919) (lf 132504104607919)) (lf 5436416069) (lf 131407143526567)) (node (node (lf 4228112411) (lf 3490121) (lf 4228112411) (lf 4228112411)) (node (lf 855784546461073558) (lf 14631305306) (lf 855784546461073558) (lf 855784546461073558)) (lf 62127843434569) (lf 13429734148748914294828))) (node (node (node (lf 73733) (lf 132507057660081) (lf 73733) (lf 73733)) (node (lf 127004935774371) (lf 1106053) (lf 127004935774371) (lf 127004935774371)) (lf 106115557138589) (lf 120410684874907)) (node (node (lf 1543675923) (lf 141304358969537) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 16643981319) (lf 7315267629) (lf 7315267629)) (lf 6644342851) (lf 6778806339)) (node (node (lf 6789122479188201341064) (lf 3408169) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840787) (lf 126455112319016) (lf 3959840787) (lf 3959840787)) (lf 129207314800843) (lf 66527500755017)) (node (node (lf 88521357631641) (lf 3293529) (lf 88521357631641) (lf 88521357631641)) (node (lf 136901614297269) (lf 16912449608) (lf 136901614297269) (lf 136901614297269)) (lf 6107586627) (lf 139104127590605))) (node (node (node (lf 40134926082057) (lf 1728691) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241189) (lf 1089608) (lf 57727112241189) (lf 57727112241189)) (lf 69823216705583) (lf 14832853149)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 1572881) (lf 3288719403) (lf 3288719403)) (lf 55530505150531) (lf 57731139264549)) (node (node (lf 102814874558611) (lf 3473717) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608782372) (lf 131953475846196) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027432139) (lf 136905372803303)) (node (node (lf 6644129827) (lf 3424613) (lf 6644129827) (lf 6644129827)) (node (lf 136901614182553) (lf 16643981398) (lf 136901614182553) (lf 136901614182553)) (lf 12544200348022960848916) (lf 13503521126143398363182))) (node (node (node (lf 1679493) (lf 1711436585126035516) (lf 1679493) (lf 1679493)) (node (lf 97318121808009) (lf 16644087928) (lf 97318121808009) (lf 97318121808009)) (lf 105015911309471) (lf 69825364451415)) (node (node (lf 117110136316053) (lf 3195149) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452267) (lf 16107044881) (lf 16040452267) (lf 16040452267)) (lf 43435608825923) (lf 1062977070778040484)) (node (node (lf 6241361941) (lf 3178813) (lf 6241361941) (lf 6241361941)) (node (lf 846777897163456660) (lf 139650191573046) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989319) (lf 131407411962059)) (node (node (lf 55528894341157) (lf 3457393) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916399648939) (lf 15705358438) (lf 103916399648939) (lf 103916399648939)) (lf 12617996332616565440534) (lf 140203773452495)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507192107241) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 3441021) (lf 56627600613411) (lf 56627600613411)) (lf 11658617006051033448476) (lf 12765570287955624935450)) (node (node (lf 1695903) (lf 140203773386943) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 704519) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728441) (lf 17248805025)) (node (node (lf 819738705199775878) (lf 3162395) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 132504104607913) (lf 136349643374616) (lf 132504104607913) (lf 132504104607913)) (lf 1663051) (lf 8781695141208057757862)) (node (node (lf 6375858207) (lf 3457357) (lf 6375858207) (lf 6375858207)) (node (lf 66524279136309) (lf 16107700336) (lf 66524279136309) (lf 66524279136309)) (lf 132505178595533) (lf 132507057873101))) (node (node (node (lf 1122437) (lf 9445818464107210014928) (lf 1122437) (lf 1122437)) (node (lf 100617059360931) (lf 10201636888) (lf 100617059360931) (lf 100617059360931)) (lf 139100905971885) (lf 990912328639266970)) (node (node (lf 1812127763) (lf 141304224751857) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 17046683655) (lf 11879686315) (lf 11879686315)) (lf 13356277955) (lf 13060754226330580041762)) (node (node (lf 828750302635278472) (lf 3522857) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12148170899) (lf 138549740404776) (lf 12148170899) (lf 12148170899)) (lf 1053962173398221003) (lf 62129454227529)) (node (node (lf 12953329823) (lf 3490139) (lf 12953329823) (lf 12953329823)) (node (lf 101717107875993) (lf 125358553464916) (lf 101717107875993) (lf 101717107875993)) (lf 14295916691) (lf 8855504637150434525356))) (node (node (node (lf 756683911430455428) (lf 141303956185273) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57728186064937) (lf 1089622) (lf 57728186064937) (lf 57728186064937)) (lf 11732412989545260630046) (lf 139103053766861)) (node (node (lf 29139004497941) (lf 3260675) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 14227767313) (lf 3154468903) (lf 3154468903)) (lf 55531042086981) (lf 13134550210374361710628)) (node (node (lf 120407194820755) (lf 3408183) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608667668) (lf 102266795671606) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027432133) (lf 132506789388457)) (node (node (lf 15235063971) (lf 3408231) (lf 15235063971) (lf 15235063971)) (node (lf 9150418326558640242840) (lf 126458467762266) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 120960574963908) (lf 132507192090831))) (node (node (node (lf 918828892453732484) (lf 139104127525053) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289417) (lf 17046741118) (lf 128104984289417) (lf 128104984289417)) (lf 140200551833775) (lf 69825364418639)) (node (node (lf 7822230218758660702340) (lf 3326221) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8781505959783715651750) (lf 16912449553) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687899719) (lf 1892455)) (node (node (lf 10537361557) (lf 3162431) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579666835947558) (lf 12482953274) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027448523) (lf 1071986469458690218)) (node (node (lf 99517145063587) (lf 3424627) (lf 99517145063587) (lf 99517145063587)) (node (lf 105015911276699) (lf 139653412798566) (lf 105015911276699) (lf 105015911276699)) (lf 8120885321) (lf 8855513644349823500462)))) (node (node (node (node (lf 1204359) (lf 141303419363561) (lf 1204359) (lf 1204359)) (node (lf 56628003266595) (lf 3359103) (lf 56628003266595) (lf 56628003266595)) (lf 106115557187741) (lf 122610379350219)) (node (node (lf 139273) (lf 1153061708313116862) (lf 139273) (lf 139273)) (node (lf 1053937981860438178) (lf 15301640199) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595545776) (lf 140752388325584)) (node (node (lf 1677910037) (lf 3490077) (lf 1677910037) (lf 1677910037)) (node (lf 1466419) (lf 100066832859176) (lf 1466419) (lf 1466419)) (lf 113813212455107) (lf 1908841)) (node (node (lf 14966595743) (lf 3211601) (lf 14966595743) (lf 14966595743)) (node (lf 31339638497305) (lf 14227767368) (lf 31339638497305) (lf 31339638497305)) (lf 1728595) (lf 130307900350637))) (node (node (node (lf 73735) (lf 9445818464106941382832) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 12080685108) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9298023808194401697948) (lf 68725718605901)) (node (node (lf 10403094675) (lf 141304224686273) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 11274616849) (lf 11879686309) (lf 11879686309)) (lf 13624729795) (lf 15369789603)) (node (node (lf 50031738724379) (lf 3309867) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824099) (lf 12886376500) (lf 12550824099) (lf 12550824099)) (lf 7315497035) (lf 57731139051561)) (node (node (lf 12953329817) (lf 3318163) (lf 12953329817) (lf 12953329817)) (node (lf 106115288703129) (lf 136353669906516) (lf 106115288703129) (lf 106115288703129)) (lf 1744981) (lf 1957999))) (node (node (node (lf 368669) (lf 16712007864) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582280) (lf 15301910628) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691405471) (lf 14832803997)) (node (node (lf 86321931657363) (lf 3449251) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 14630469649) (lf 7449468967) (lf 7449468967)) (lf 125908377182403) (lf 128108474425509)) (node (node (lf 981871590655615122) (lf 3178809) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 99517816152213) (lf 12214517814) (lf 99517816152213) (lf 99517816152213)) (lf 15906480325) (lf 9150666052579048063144)) (node (node (lf 12013887651) (lf 3309933) (lf 12013887651) (lf 12013887651)) (node (lf 34638710399003) (lf 138553095848026) (lf 34638710399003) (lf 34638710399003)) (lf 120960574849172) (lf 132507192058031))) (node (node (node (lf 253959) (lf 139104060407996) (lf 253959) (lf 253959)) (node (lf 8560118005452542083208) (lf 11274616839) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371810785588751548574) (lf 17114587355)) (node (node (lf 30238247673875) (lf 3260687) (lf 30238247673875) (lf 30238247673875)) (node (lf 11215841098488869093392) (lf 98966247473176) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 127007486173379) (lf 13208364209916567371846)) (node (node (lf 12684894365) (lf 3350935) (lf 12684894365) (lf 12684894365)) (node (lf 101717107957927) (lf 15704997946) (lf 101717107957927) (lf 101717107957927)) (lf 13893198023) (lf 1941613)) (node (node (lf 125906229436579) (lf 3252619) (lf 125906229436579) (lf 125906229436579)) (node (lf 855787295844221082) (lf 17047568510) (lf 855787295844221082) (lf 855787295844221082)) (lf 5704851481) (lf 1974385)))) (node (node (node (node (lf 1597587) (lf 141303419347177) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 3473791) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100906021045) (lf 121510733373595)) (node (node (lf 1319057) (lf 17249067261) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 1916935) (lf 3020251173) (lf 3020251173)) (lf 9445602263833815416992) (lf 140752388227232)) (node (node (lf 84122774184073) (lf 3211559) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187603) (lf 116559507521576) (lf 3557187603) (lf 3557187603)) (lf 129206375243971) (lf 57731273498665)) (node (node (lf 12819095703) (lf 3359063) (lf 12819095703) (lf 12819095703)) (node (lf 11511308765289750265880) (lf 15435874376) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 5704933395) (lf 132507057823949))) (node (node (node (lf 1122439) (lf 679987) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 12483338298) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1564735) (lf 12839352759550854397980)) (node (node (lf 14161207443) (lf 17249018049) (lf 14161207443) (lf 14161207443)) (node (lf 15906218149) (lf 12214255633) (lf 15906218149) (lf 15906218149)) (lf 15235375299) (lf 15772442819)) (node (node (lf 10404224882845128286226) (lf 3309873) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834789) (lf 119858847760436) (lf 33538661834789) (lf 33538661834789)) (lf 6241755205) (lf 66527500509225)) (node (node (lf 2885984291) (lf 3195235) (lf 2885984291) (lf 2885984291)) (node (lf 136901614280857) (lf 15301640278) (lf 136901614280857) (lf 136901614280857)) (lf 6241820741) (lf 69826572574799))) (node (node (node (lf 1286289) (lf 208915598770268) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 1917061) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117047) (lf 139103053717661)) (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 15435874321) (lf 12819243183) (lf 12819243183)) (lf 1026937276495052932) (lf 130307766132901)) (node (node (lf 4093878299) (lf 3391803) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163571364) (lf 15704965174) (lf 846777897163571364) (lf 846777897163571364)) (lf 5436465223) (lf 1117024664621449384)) (node (node (lf 29139809902627) (lf 3342703) (lf 29139809902627) (lf 29139809902627)) (node (lf 11584825526706189451290) (lf 131956697071716) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 5839052823) (lf 131407411994831))) (node (node (node (lf 647215) (lf 210015244632158) (lf 647215) (lf 647215)) (node (lf 1342097980676988962) (lf 12214919222) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 106115691421881) (lf 140202699612367)) (node (node (lf 47832446984211) (lf 3490067) (lf 47832446984211) (lf 47832446984211)) (node (lf 106114751783085) (lf 10201137176) (lf 106114751783085) (lf 106114751783085)) (lf 44535120453701) (lf 128108608643239)) (node (node (lf 14832607389) (lf 3342661) (lf 14832607389) (lf 14832607389)) (node (lf 855785096552530086) (lf 139650460008506) (lf 855785096552530086) (lf 855785096552530086)) (lf 16040714439) (lf 68727060930637)) (node (node (lf 125906229502117) (lf 3449251) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548349) (lf 138555109113976) (lf 1548349) (lf 1548349)) (lf 1549304248285069336) (lf 62129722695761))))) (node (node (node (node (node (lf 286739) (lf 13577312605488510795824) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 3375485) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 68723570860061) (lf 52232909905947)) (node (node (lf 1433735) (lf 141304358887647) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 1105992) (lf 129204227498147) (lf 129204227498147)) (lf 106115691323553) (lf 14967087265)) (node (node (lf 100615985504407) (lf 3277077) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751766697) (lf 126454038577176) (lf 106114751766697) (lf 106114751766697)) (lf 44535120437257) (lf 131407143297191)) (node (node (lf 6375596059) (lf 3162443) (lf 6375596059) (lf 6375596059)) (node (lf 1515577) (lf 15302393956) (lf 1515577) (lf 1515577)) (lf 62127843418185) (lf 13429788193594314162220))) (node (node (node (lf 172037) (lf 141303419314385) (lf 172037) (lf 172037)) (node (lf 100617059377319) (lf 1089553) (lf 100617059377319) (lf 100617059377319)) (lf 139101174472885) (lf 999920078253867210)) (node (node (lf 1812111379) (lf 17249067249) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 16644104312) (lf 4094009381) (lf 4094009381)) (lf 5033746499) (lf 6778806307)) (node (node (lf 720660063086346376) (lf 3424553) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12282405043) (lf 15704850472) (lf 12282405043) (lf 12282405043)) (lf 129207314768067) (lf 66527500754985)) (node (node (lf 106113677910173) (lf 3359067) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288719529) (lf 17046683720) (lf 106115288719529) (lf 106115288719529)) (lf 6107586579) (lf 139104127590573))) (node (node (node (lf 79790579942186610048679940) (lf 15168323762) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339370061861) (lf 14227767301) (lf 31339370061861) (lf 31339370061861)) (lf 69823216705567) (lf 121510733455565)) (node (node (lf 29138736029715) (lf 3195139) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 1573009) (lf 3288719399) (lf 3288719399)) (lf 55531042021443) (lf 59930162520101)) (node (node (lf 120407060603027) (lf 3506485) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782356) (lf 136351522422836) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 13758980293) (lf 132506789404841)) (node (node (lf 11208532131) (lf 3457381) (lf 11208532131) (lf 11208532131)) (node (lf 7084382990303170461848) (lf 16912449622) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 121510330785941) (lf 13503584176538181550126))) (node (node (node (lf 1417373) (lf 1711436585126035516) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 16912449541) (lf 128104984289445) (lf 128104984289445)) (lf 140200551866551) (lf 52232909938719)) (node (node (lf 117110136348821) (lf 3244301) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226791) (lf 16107315312) (lf 12819226791) (lf 12819226791)) (lf 47833655337027) (lf 1044961022799544484)) (node (node (lf 6241624093) (lf 3195197) (lf 6241624093) (lf 6241624093)) (node (lf 1499191) (lf 12886425658) (lf 1499191) (lf 1499191)) (lf 7449731143) (lf 131407411962027)) (node (node (lf 88253503491431971867082756) (lf 3482023) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916399648923) (lf 131956831289446) (lf 103916399648923) (lf 103916399648923)) (lf 5839167561) (lf 140203773452463)))) (node (node (node (node (lf 1204357) (lf 141303419363565) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 3473789) (lf 30239724216359) (lf 30239724216359)) (lf 11658900734477227884572) (lf 12765561280206010400794)) (node (node (lf 1695919) (lf 140754603065566) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 1106006) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728417) (lf 17248788689)) (node (node (lf 819742003801809030) (lf 3195163) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 7084346957107568115856) (lf 138548666662936) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 50032947060803) (lf 1044962122311188646)) (node (node (lf 10805829787) (lf 3359055) (lf 10805829787) (lf 10805829787)) (node (lf 31339772715033) (lf 16644571256) (lf 31339772715033) (lf 31339772715033)) (lf 16174948559) (lf 132507057873069))) (node (node (node (lf 1220741) (lf 9445818464107210014896) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 11274616837) (lf 127005338427555) (lf 127005338427555)) (lf 139100905971869) (lf 999919527894007962)) (node (node (lf 5570256915) (lf 17249050873) (lf 5570256915) (lf 5570256915)) (node (lf 11611234469) (lf 17046757502) (lf 11611234469) (lf 11611234469)) (lf 13624713411) (lf 15504023779)) (node (node (lf 828750302635262088) (lf 3162411) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12550856883) (lf 139649252048936) (lf 12550856883) (lf 12550856883)) (lf 1679437) (lf 62129454227497)) (node (node (lf 106113677893785) (lf 3178845) (lf 106113677893785) (lf 106113677893785)) (node (lf 136901614297257) (lf 126458065109076) (lf 136901614297257) (lf 136901614297257)) (lf 14698569923) (lf 9298240007368015970476))) (node (node (node (lf 237585) (lf 17181909224) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582308) (lf 14630469637) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11732696719070832476190) (lf 139103053766813)) (node (node (lf 46732801155093) (lf 3293443) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 14228267092) (lf 4228243499) (lf 4228243499)) (lf 97926090784102505085681668) (lf 13134568226422339960868)) (node (node (lf 120409073901723) (lf 3424567) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447603) (lf 12886392886) (lf 103916265447603) (lf 103916265447603)) (lf 14832771277) (lf 136904835899561)) (node (node (lf 11476983971) (lf 3424615) (lf 11476983971) (lf 11476983971)) (node (lf 9150449853405433495704) (lf 15705260122) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 120960574963860) (lf 132507192090799))) (node (node (node (lf 253969) (lf 140754468831452) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 1187975) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551833759) (lf 69825364418591)) (node (node (lf 7822230220957683957892) (lf 3162383) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 16912621692) (lf 1450033) (lf 1450033)) (lf 56630687883331) (lf 61029942616103)) (node (node (lf 12684861595) (lf 3211583) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835947542) (lf 119859250413626) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027448519) (lf 1071986469458493610)) (node (node (lf 125905424130211) (lf 3473779) (lf 125905424130211) (lf 125905424130211)) (node (lf 105015911211163) (lf 16108044400) (lf 105015911211163) (lf 105015911211163)) (lf 5839069209) (lf 9372026984762365821102)))) (node (node (node (node (lf 1335431) (lf 132507192074449) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 3383707) (lf 56628540137507) (lf 56628540137507)) (lf 139101174472891) (lf 122610379350171)) (node (node (lf 401425) (lf 140203706269886) (lf 401425) (lf 401425)) (node (lf 1053944578930204834) (lf 15301927012) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933595545760) (lf 122060556337312)) (node (node (lf 1677893641) (lf 3178789) (lf 1677893641) (lf 1677893641)) (node (lf 3691421747) (lf 102265856147496) (lf 3691421747) (lf 3691421747)) (lf 120410416455883) (lf 62129454243941)) (node (node (lf 10671579287) (lf 3342673) (lf 10671579287) (lf 10671579287)) (node (lf 66524279119913) (lf 704584) (lf 66524279119913) (lf 66524279119913)) (lf 5839167571) (lf 139104127639757))) (node (node (node (lf 188423) (lf 9445818463007429755056) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 12214255621) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298023808194401632412) (lf 68725718605853)) (node (node (lf 12013707411) (lf 17249050817) (lf 12013707411) (lf 12013707411)) (node (lf 12685025453) (lf 11275477032) (lf 12685025453) (lf 12685025453)) (lf 14161600707) (lf 15772475619)) (node (node (lf 50029859659795) (lf 3178801) (lf 50029859659795) (lf 50029859659795)) (node (lf 12550824083) (lf 12080185396) (lf 12550824083) (lf 12550824083)) (lf 5436448837) (lf 66528037642313)) (node (node (lf 7084274890716363292816) (lf 3342687) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 136902151184565) (lf 138552693194836) (lf 136902151184565) (lf 136902151184565)) (lf 51132995625029) (lf 69826572574823))) (node (node (node (lf 630813) (lf 140754200363192) (lf 630813) (lf 630813)) (node (lf 89464347826477860678565896) (lf 15435874309) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200686117051) (lf 16980353229)) (node (node (lf 99516071190675) (lf 3482023) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 14630920282) (lf 7449600047) (lf 7449600047)) (lf 125908377247941) (lf 130307497681093)) (node (node (lf 1286173) (lf 3211577) (lf 1286173) (lf 1286173)) (node (lf 103916265447589) (lf 119858981978166) (lf 103916265447589) (lf 103916265447589)) (lf 15906611405) (lf 1080992019110461608)) (node (node (lf 15235113123) (lf 3342701) (lf 15235113123) (lf 15235113123)) (node (lf 34638576115739) (lf 139652607492186) (lf 34638576115739) (lf 34638576115739)) (lf 6376054867) (lf 140203907735759))) (node (node (node (lf 647175) (lf 1153060608667254972) (lf 647175) (lf 647175)) (node (lf 8560118009301034123400) (lf 11275395112) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9371810785588751483038) (lf 14967070879)) (node (node (lf 47830433718291) (lf 3293455) (lf 47830433718291) (lf 47830433718291)) (node (lf 11216124826914795126800) (lf 100065759117336) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 113263053914246) (lf 13208364209916567371814)) (node (node (lf 14832378013) (lf 3547567) (lf 14832378013) (lf 14832378013)) (node (lf 105015777091751) (lf 131953878499386) (lf 105015777091751) (lf 105015777091751)) (lf 14966972619) (lf 68727060930661)) (node (node (lf 99517413531813) (lf 3375481) (lf 99517413531813) (lf 99517413531813)) (node (lf 855787295844155546) (lf 136355548954736) (lf 855787295844155546) (lf 855787295844155546)) (lf 8120868889) (lf 62129856946281)))) (node (node (node (node (lf 1597603) (lf 132507057856721) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 3506559) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139100906021037) (lf 122610245066955)) (node (node (lf 1450129) (lf 141304359002305) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 1917063) (lf 7315234859) (lf 7315234859)) (lf 4765294659) (lf 140752254009504)) (node (node (lf 101715631349911) (lf 3227943) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959873587) (lf 11274993704) (lf 3959873587) (lf 3959873587)) (lf 129207314784459) (lf 66528037642343)) (node (node (lf 14966579351) (lf 3408215) (lf 14966579351) (lf 14966579351)) (node (lf 106115288719541) (lf 1917000) (lf 106115288719541) (lf 106115288719541)) (lf 6107619411) (lf 132507057823917))) (node (node (node (lf 1237127) (lf 203416228479026) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 1572869) (lf 1384489) (lf 1384489)) (lf 34638576148527) (lf 14832853205)) (node (node (lf 12013756563) (lf 17248952513) (lf 12013756563) (lf 12013756563)) (node (lf 15906349229) (lf 12215001142) (lf 15906349229) (lf 15906349229)) (lf 8338874188302428700867) (lf 15772442787)) (node (node (lf 10404368998033204142098) (lf 3375413) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 29140480991253) (lf 125356405981236) (lf 29140480991253) (lf 29140480991253)) (lf 7315497029) (lf 132506789404901)) (node (node (lf 6644080675) (lf 3342691) (lf 6644080675) (lf 6644080675)) (node (lf 106115288604825) (lf 15435874390) (lf 106115288604825) (lf 106115288604825)) (lf 6241820693) (lf 69826572574767))) (node (node (node (lf 1417361) (lf 208915598770236) (lf 1417361) (lf 1417361)) (node (lf 97318121824393) (lf 16107044869) (lf 97318121824393) (lf 97318121824393)) (lf 140200686117039) (lf 9298154428528259072156)) (node (node (lf 117110136283283) (lf 3178761) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 15436226662) (lf 16040468655) (lf 16040468655)) (lf 8412670172895966150788) (lf 128108474179749)) (node (node (lf 6241361947) (lf 3440955) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163571348) (lf 131953610063926) (lf 846777897163571348) (lf 846777897163571348)) (lf 6376005711) (lf 131407546245323)) (node (node (lf 55528894275619) (lf 3375473) (lf 55528894275619) (lf 55528894275619)) (node (lf 11584834533905444192282) (lf 136354743648356) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 52232641470535) (lf 131407411994799))) (node (node (node (lf 9961593105864873607174) (lf 210015244632126) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 96218878664867) (lf 12483354682) (lf 96218878664867) (lf 96218878664867)) (lf 106115691421857) (lf 140202699612319)) (node (node (lf 47832447049751) (lf 3522835) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030849709) (lf 116558433779736) (lf 132503030849709) (lf 132503030849709)) (lf 4899528773) (lf 131407277777095)) (node (node (lf 8117414157133615939732) (lf 3211591) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855785096552530070) (lf 1572936) (lf 855785096552530070) (lf 855785096552530070)) (lf 16040845519) (lf 68727060930605)) (node (node (lf 6641602578041397330052) (lf 3473785) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 33539064504365) (lf 139654620758136) (lf 33539064504365) (lf 33539064504365)) (lf 1549304248150851608) (lf 62129722499121))))) (node (node (node (node (node (lf 548883) (lf 13577312605488242360368) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 3391869) (lf 1368103) (lf 1368103)) (lf 68723570810925) (lf 12765570287955625001034)) (node (node (lf 1695879) (lf 141304358887615) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 14227767303) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744801) (lf 17248805073)) (node (node (lf 100615985488019) (lf 3211543) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030833321) (lf 15704719384) (lf 132503030833321) (lf 132503030833321)) (lf 5436416009) (lf 1071984270166999238)) (node (node (lf 4228112407) (lf 3195211) (lf 4228112407) (lf 4228112407)) (node (lf 31339772813353) (lf 15436611686) (lf 31339772813353) (lf 31339772813353)) (lf 12396576851988690042896) (lf 132507057873125))) (node (node (node (lf 303109) (lf 141303419314353) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 1187973) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472877) (lf 999920078253867162)) (node (node (lf 3422724115) (lf 141304358904001) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 16912449543) (lf 7315234853) (lf 7315234853)) (lf 6644359235) (lf 6913024067)) (node (node (lf 828750302635278484) (lf 3457321) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12550840499) (lf 131952670539816) (lf 12550840499) (lf 12550840499)) (lf 981897982156300482) (lf 57731273269289)) (node (node (lf 10805829789) (lf 3391835) (lf 10805829789) (lf 10805829789)) (node (lf 106115288719513) (lf 14227783764) (lf 106115288719513) (lf 106115288719513)) (lf 14698586323) (lf 9298240007368016167116))) (node (node (node (lf 79791760533807327459983364) (lf 2039929) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 14228168788) (lf 57727649128485) (lf 57727649128485)) (lf 69823216672815) (lf 139103053766869)) (node (node (lf 29139004465171) (lf 3219847) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228259887) (lf 589841) (lf 4228259887) (lf 4228259887)) (lf 55530505183301) (lf 13134568226422340206660)) (node (node (lf 120409073885339) (lf 3522869) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363446580124630417428) (lf 138550545711156) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832738507) (lf 136904835915945)) (node (node (lf 11476967587) (lf 3539301) (lf 11476967587) (lf 11476967587)) (node (lf 9150449853405433594024) (lf 17046683734) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 117112149942421) (lf 132507192090855))) (node (node (node (lf 1679517) (lf 141304224653533) (lf 1679517) (lf 1679517)) (node (lf 128105521160357) (lf 16912523388) (lf 128105521160357) (lf 128105521160357)) (lf 140200551866543) (lf 69825364451407)) (node (node (lf 6641530511650192507012) (lf 3260685) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452263) (lf 16643981329) (lf 16040452263) (lf 16040452263)) (lf 56629748359235) (lf 1062975421309026468)) (node (node (lf 85837127663781805736280084) (lf 3277117) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638441930791) (lf 12482838586) (lf 34638441930791) (lf 34638441930791)) (lf 7449862223) (lf 129207851638955)) (node (node (lf 88255274378863047984037892) (lf 3359091) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399583387) (lf 136354877866086) (lf 103916399583387) (lf 103916399583387)) (lf 8120885333) (lf 9372026984762366017742)))) (node (node (node (node (lf 1335429) (lf 132507192107217) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 3506557) (lf 56628003282983) (lf 56628003282983)) (lf 106115557187765) (lf 12765570287405265141786)) (node (node (lf 927837191354318982) (lf 140754603065534) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 14630469639) (lf 129205167022243) (lf 129205167022243)) (lf 106115288670369) (lf 14832771233)) (node (node (lf 819742003734659206) (lf 3244315) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8855234388183685070992) (lf 139648178307096) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 50033081278531) (lf 1071984270166769830)) (node (node (lf 10805829783) (lf 3457359) (lf 10805829783) (lf 10805829783)) (node (lf 66524279136297) (lf 16913006716) (lf 66524279136297) (lf 66524279136297)) (lf 16174948557) (lf 139104127639781))) (node (node (node (lf 1351813) (lf 8892402629997261095088) (lf 1351813) (lf 1351813)) (node (lf 127005875298467) (lf 11275378728) (lf 127005875298467) (lf 127005875298467)) (lf 7084401006900703232156) (lf 1810525)) (node (node (lf 82814444134824463330082835) (lf 141304224751809) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992683) (lf 10200743953) (lf 12684992683) (lf 12684992683)) (lf 14161584323) (lf 15772459235)) (node (node (lf 1269787) (lf 3195179) (lf 1269787) (lf 1269787)) (node (lf 12282388643) (lf 100067638165556) (lf 12282388643) (lf 12282388643)) (lf 5167996997) (lf 66527500738633)) (node (node (lf 10805813401) (lf 3277149) (lf 10805813401) (lf 10805813401)) (node (lf 136901614297241) (lf 15705210964) (lf 136901614297241) (lf 136901614297241)) (lf 14698569875) (lf 9298226494919463764140))) (node (node (node (lf 368657) (lf 140754200363192) (lf 368657) (lf 368657)) (node (lf 89464347790445215167578120) (lf 14630821978) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691405495) (lf 14832804045)) (node (node (lf 46732801187861) (lf 3350935) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 704529) (lf 7449468971) (lf 7449468971)) (lf 117111747289283) (lf 130307766132963)) (node (node (lf 120409073868947) (lf 3473719) (lf 120409073868947) (lf 120409073868947)) (node (lf 101716973740197) (lf 12214403126) (lf 101716973740197) (lf 101716973740197)) (lf 15906513101) (lf 136905372803241)) (node (node (lf 12013854883) (lf 3457383) (lf 12013854883) (lf 12013854883)) (node (lf 9150449853405299277976) (lf 131956025983066) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 117112082825364) (lf 140203907735783))) (node (node (node (lf 385041) (lf 140754468831420) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 10200743943) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7084410014100092207262) (lf 12913148743045081579550)) (node (node (lf 7822230220957885309060) (lf 3211535) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62125695688745) (lf 17046683665) (lf 62125695688745) (lf 62125695688745)) (lf 56630687948871) (lf 61029808365607)) (node (node (lf 14832345243) (lf 3277119) (lf 14832345243) (lf 14832345243)) (node (lf 11437233557518980268054) (lf 125356808634426) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14966989007) (lf 1062978719843958954)) (node (node (lf 99517413499043) (lf 3506547) (lf 99517413499043) (lf 99517413499043)) (node (lf 102816351084699) (lf 16644915320) (lf 102816351084699) (lf 102816351084699)) (lf 8120885273) (lf 9372026984762097385646)))) (node (node (node (node (lf 1597575) (lf 132507192074417) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 3408255) (lf 56628540203047) (lf 56628540203047)) (lf 103916399665325) (lf 121510733439179)) (node (node (lf 663569) (lf 141304359002361) (lf 663569) (lf 663569)) (node (lf 1053944579064422562) (lf 15435874311) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595480224) (lf 140752388325536)) (node (node (lf 3825410069) (lf 3227941) (lf 3825410069) (lf 3825410069)) (node (lf 3959857203) (lf 12886278184) (lf 3959857203) (lf 3959857203)) (lf 129206509478091) (lf 66527500755045)) (node (node (lf 12819095707) (lf 3391829) (lf 12819095707) (lf 12819095707)) (node (lf 66524279119897) (lf 14630469704) (lf 66524279119897) (lf 66524279119897)) (lf 6107603027) (lf 139104127639725))) (node (node (node (lf 319495) (lf 811091) (lf 319495) (lf 319495)) (node (lf 8486322021408760414342) (lf 12214902838) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9298010295745849426076) (lf 68725718556749)) (node (node (lf 14161191059) (lf 17249018097) (lf 14161191059) (lf 14161191059)) (node (lf 15906250925) (lf 12080021521) (lf 15906250925) (lf 15906250925)) (lf 15235342531) (lf 15504007363)) (node (node (lf 50031738740763) (lf 3211569) (lf 50031738740763) (lf 50031738740763)) (node (lf 6863008549520194945170) (lf 116560312827956) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6241787981) (lf 66528037642281)) (node (node (lf 1335331) (lf 3514795) (lf 1335331) (lf 1335331)) (node (lf 101716973658265) (lf 139652204838996) (lf 101716973658265) (lf 101716973658265)) (lf 51132995624981) (lf 62129856897103))) (node (node (node (lf 630829) (lf 2072701) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 15436128358) (lf 97318121824421) (lf 97318121824421)) (lf 106115691372719) (lf 16980353181)) (node (node (lf 117108257235091) (lf 3514795) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 15301640209) (lf 11879702699) (lf 11879702699)) (lf 954875284410613892) (lf 125909316706469)) (node (node (lf 2214830107) (lf 3277113) (lf 2214830107) (lf 2214830107)) (node (lf 103916265447573) (lf 125356540198966) (lf 103916265447573) (lf 103916265447573)) (lf 8707854109071898132676) (lf 1117020816129425576)) (node (node (lf 8338730055520019054755) (lf 3285391) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11584834534455804051498) (lf 126459138850916) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6376054855) (lf 140203907735727))) (node (node (node (lf 385055) (lf 2089087) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 12080701492) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588483047582) (lf 17114587343)) (node (node (lf 30238650343447) (lf 3326223) (lf 30238650343447) (lf 30238650343447)) (node (lf 11216124826914660876304) (lf 102264782405656) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 126457193447558) (lf 13208337187768711561254)) (node (node (lf 12684861589) (lf 3195205) (lf 12684861589) (lf 12684861589)) (node (lf 101717107859607) (lf 136351925076026) (lf 101717107859607) (lf 101717107859607)) (lf 16040714443) (lf 62129722662989)) (node (node (lf 125905692598437) (lf 3408249) (lf 125905692598437) (lf 125905692598437)) (node (lf 846779546229620890) (lf 138554572243056) (lf 846779546229620890) (lf 846779546229620890)) (lf 8120770585) (lf 62129856946257)))) (node (node (node (node (lf 873787397950718084) (lf 132507057856689) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218610196643) (lf 3539327) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021021) (lf 122610245066907)) (node (node (lf 1712273) (lf 141304358969585) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 16107044871) (lf 3288703013) (lf 3288703013)) (lf 5033730115) (lf 1859683)) (node (node (lf 88520954912905) (lf 3309863) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691405347) (lf 119858042454056) (lf 3691405347) (lf 3691405347)) (lf 120410416439491) (lf 62129454243913)) (node (node (lf 14966841503) (lf 3424599) (lf 14966841503) (lf 14966841503)) (node (lf 101717107974313) (lf 16107044936) (lf 101717107974313) (lf 101717107974313)) (lf 5839151171) (lf 139104396091597))) (node (node (node (lf 1368199) (lf 1859795) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 1572997) (lf 26940786663461) (lf 26940786663461)) (lf 34638576148511) (lf 14832853197)) (node (node (lf 14161240211) (lf 9482770506747171700928) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488486564) (lf 12482723857) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1613893) (lf 8634112179769926238370)) (node (node (lf 102815008792731) (lf 3391797) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286629) (lf 126455917625396) (lf 33538930286629) (lf 33538930286629)) (lf 7315628109) (lf 136904835916005)) (node (node (lf 2886000675) (lf 3375461) (lf 2886000675) (lf 2886000675)) (node (lf 136902151184553) (lf 1917014) (lf 136902151184553) (lf 136902151184553)) (lf 5704818709) (lf 69826438291535))) (node (node (node (lf 1286277) (lf 208915598639164) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 16107217008) (lf 128105521160359) (lf 128105521160359)) (lf 140200686117023) (lf 1826911)) (node (node (lf 99516339658901) (lf 3211529) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 1916945) (lf 11745452199) (lf 11745452199)) (lf 1026937276964839556) (lf 130307497435301)) (node (node (lf 2214830101) (lf 3506491) (lf 2214830101) (lf 2214830101)) (node (lf 828761849185206420) (lf 136351656640566) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449747535) (lf 131407546245291)) (node (node (lf 29140078370853) (lf 3408241) (lf 29140078370853) (lf 29140078370853)) (node (lf 105016045559979) (lf 138553766936676) (lf 105016045559979) (lf 105016045559979)) (lf 52232641470487) (lf 140203773485263))) (node (node (node (lf 1302673) (lf 210015244501054) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 1572871) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744829) (lf 1144036915530023070)) (node (node (lf 84022336846697872777953286) (lf 3178773) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751783081) (lf 10201251864) (lf 106114751783081) (lf 106114751783081)) (lf 5436416071) (lf 131407277777063)) (node (node (lf 1302559) (lf 3375433) (lf 1302559) (lf 1302559)) (node (lf 828762948696850582) (lf 14228652116) (lf 828762948696850582) (lf 828762948696850582)) (lf 8781650092566125297862) (lf 68726792429645)) (node (node (lf 8412490009117514285188) (lf 3539321) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 33539064504349) (lf 139654889193596) (lf 33539064504349) (lf 33539064504349)) (lf 1794139) (lf 13577312605488510992464))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2456e87731b862b6263ac6bd18e9372618a83429b8f10ec4474c3d818630f26e2c0dd06c10f361e380e307991afe35f88449b8707846404d3d9a7a25226e0c1e10d9536fe3b283f89b7b08fc4004dbb8e7e1fba6dcc7730d8d36de06683469b6b084437a4db386d636c650c894d93f625326d7ca191b5b27ec4e64dab83c20d0c6568c828a0f141c4044da98d6a1da235fc01900361afa6d3c3250d5a21126d2cacd15a217945644da3933627d26d0c5af02a1367e3d9888c9b3b0ea455e4d9b8772213a6cccc5f0d91365e11787109b2b19044384d938a5218b26c8c6bf1089363e07c8ab09b1b218c60ccc191385362e21d8441092e10545604d89898e1b1a623c59f1185231650188c4918f231c2628c46987730ec03e4d8781f20dba6c2c0cb0689360e47080589837306c4fc4c3589921b1a461c8c31869360606683449aff01f43e188f5136627626beca01130910ce256854509b910c6219806508610dde0e2837706bd35ee2d38626999322cc6bc8cb30f3e33226bcc87110de196c6784d7790be281446d8a13184934462c78d109aeb0e946b9c22904e932ce2148cb29ae31f4c11687089adf0e941bd4d6b9ad635b632a87a310d935ae6698d6990da21bc32b8cb29acf31942934d658aa2135a6b1c55109b935566aa8d619ac22c643968b989ac31ce43958b209aab35545ed4d5b9aae1e8c3d28d5a9abf1ab43724d5d9aae1e843cf8d5b988601ac6acc42910e1355e436886f084e310a6aacb9f0e662c9a6a9cd5317361ccc5914d538e321c6c58c4c438c9a310a6a8c45b1121353e212835c928f27f442448d9928e23644244d4d860a09da6a5c2070e21352615c806a9a8f0eec4274d45870a21426a1c85b1a7f329c5024d3b948a34de69b8a489a03298469d8d01145234fc4284d418f9231b269dcd3b14c134fe1e08a3c9a7b28544df499f93f6267a4cdca15133534ee45d8a3c9a730eec4284d378bca290269acc85137d34ce52a8c9d14a125be03e844b11e6275c4b74d318b12155a4b2ca0312c934be27586f29a5b1abc4224cf58aba33d265dc3b11975236646c89fe9a570bfc2484d29864e103c1ad4d2787620c2c24848f7936a233e03e88cf11ed349620083d89a4721043b54d21862a0d1a68fc3a310a534066808a489a3b106c4394d1b829e0fe268cc79b00d5345e2128870925723644954d158f7e21ea492c9fb1249344e687885e993b00a40138c9c9a231e6c41a4cf18f3e33c2687cc19128134363da86a10de5342e2758d098d421bda683c6a10f6a1c5437a4cdd889e3372682c2290e11340e196846507e534062f68a4099ff1f8c4464cfd85ca023a67dc749109933e63a1884c99ef0e8c4284cf58abe21ea679c3b510a124fe504893e938328244e04cf18f4201aa677cc2d124133b660987b5195533ae3da887c99d3234c4fc490b9402242a670c65f19c1159e43f856710f92436501890c99cf1dd438a8c8099cb32a443f4ce38f7621ea670c8db142621fa66fc30b09313376196837c99b71f542c6883099b327f44e786f499af135403549279286094446ac8d5124d335641e893d142a279a669c7a500d533463a38ccf877e213a666c93d11b6284c43d4ccb8cbe21ea664c65910d9331e42f8cc593ee330e5048a06998322ec4264cbf994e24f265ec325073a0df264dcc9b124d32ee185849a996f169c65b4cb98a4a18b265bc63d0c4d32d646c89469967109c0354cb193ee282449f8346932f28244cb4caf8772214a656c9c5128532ae43e8ca993ea329e50a8a12994b1dd45284ca3990a27d2650c9f913f6278264fc4e90de5327635086ca993727944fe491d93e6247264cc3a9109d325e1eb895991b6256264ac027004a0d1a494c3a910a1235e46b892893071cfc42648d791ae260a649c78f10dd32461da88b9109d23be03e88ef118e24bc13d4c5d98ba24fa647c32507460dfa646c743191722dc4264c89884a21ba643c31708020d0a642ca151391320e26486ca99031a843644c7f9142214263ec0dd0b9931ee210806a98cb151c6324c798dca1b8c2a9879d00d531de37286e30aa6135a637c57b18dd31d6147877098e7088c3a3870c98e31f1c3b84c6f85d2023a636c89f111931ae2a482b100d531a62a4862a98cf28544904c658a9221b2631c84307ca189a630c6b31089317e4e08c5d941227da610c0fd01f6308262dc36b0dea253c4e7c9e5139d31662d5884498af0fcc0cf862698ab053c31349c591aa2712629c0f906d93146108836a989f0fa44224c4d91a224fc1a24c4b8d6a2112624c7c9111d311e462800a988b1b9c370874d03f9310e325806a9883107c6154c3f8ed61dc415e854900d530f625f85ce987723bc61cc05911c7231c4714c379186032461ac8c1001530ce35d85250edd30c60058059118228044704c2f86d627d4616ca15129130ae3cb879500d530a6291867b0c49309e193840f07e53096220887c9847147c25e4c21842a085c60fc00b00fa231450188ee983b23bc03e4c1b90b630664698a0a982f20f460789e7142a27d260ac4b1095a1da2609c71d10913046114870c981f1ca44244c0d83d60d7a605cbad0e3a2ec2604cb4f0bd62d4a603cb4d180b0e2c5994c0398062f745f3871517e9300e6018bd70e3a2f6a601c7170e522f92600c02d016605ac0a8807f00d5) (q (ReplayFast.packedGroup 6 0x281e1df885089f713ec3ff49c3938639224e4c5230d6a1f6c3b449c39392120c4e189cd8e8e214a4e1c9c9089e2d4422a8bb7087622ec5d989c31756281c45e8bad1762302c3da8cab1091270e45e8bad0d4222ec5d987171392120c2278b5108aa2edc21d8bb10f6a2e4c45a8bb50eea21f44e68a1913861ffa72ac74d10a539361c48c5293932e4c73f8bad1c9a272473b8bb30e6a395273fc9c90e3e1c8c38c8bb117662eac1df88b91c85395672a8bb09c9b27243898acd148e39345c98e7f175a33445d987350e5e2ec45d5830b105a1ea420981b1092d39fe4e48713159a291c38f87230e322ec45d98bab061620b41df87a90826124a726c9c91cee2ecc5c987351c99281e1c2838b140d25064fd89409cfb07dc3714e7b82d2125273cc71310a539de4e48713077e214a73ac19907e539ce2c786989ce31e2c3c6806a9cdf30ac4374e6d850e0fc2476c8ed00f939ae28b87689cd30ac41494e678aa21b9a726c8bd176138be204885e94270b54169836a8197032c20483449393272472449f982c60d124e6c9e113ba27ec50a89cd13f2284c424887d07160d9c59b8e2f1c9e2eaa474c059136623a2686c82d0a9e20ca503ce4f166d27261df88bb10aa291c56683bf1176399c5da8ba717261d343a3874f17562eb45d884eb1cd22edc68689cb1392282450a8a0713ba3932734c4eb0d42291c5668e67176a1dd444787b31a6a1bcc4e48a1513ba140c3ff49c393f6270c4e686c709f63432733c41510de21c42498495056e15540ba806a9c6b38d43ff48c5918a002a732c5ef174d238e179805911c624da691cd2307e125e64f989789cc70b1c162836a9cc30fec1f84977940625da72fc0b302d603b22afc55f101139760e781cd07e1396e07c8afc9cb30ab41f84e578d16124272ac7c7175d394e10a86a90de9394614783f09c9f07e46944e4d8f6a1dd4400885d05da0fec2494e4b835605340d04e499c7a2eca723cba70bde2bf2722c74f109d390e3a6884e9c831dd442e4dd99bb2272271fc5ed172538f65d38e3b8bd62e4a71cc59d175138de4008e3590ba38ce66189de9a330fe41f8816d187d1ea63ce8d188f4f1e9c03487a88d7f02fc35f4e318d921b3435184cc9c5f1a843da86f49c5b08a41bd4e2b863a11041ec4e29984a2d32713c22f0705389603380650f55388e2d3864710e235ec239c625057a05b4632806a88e311cc04484709c431124336887e9c3f37746124e1d943221f270dc2e30525386662e83429c2f196c32c806a9c2b195432b806a9c27122c23f837a9c23019c034842e99471c5c4248ca30ded383e1af835b02ee03a2706c459020a0df263bcc7700621b924f4c9e91079382e0f686e298b7084462d4e09913e33e267ec03f19f9381e3eb8467111d381601680310b9d380e3a486e89c0311ec4284dff862e0c545a54df783c237dc6e14dfd954a023a6fdc6270c5212e42944df98d422f8a476ca0111d937de65683429beb12b42944d358de634d43634df3805a05dc6784df1805a00c42e84def862e0d0a6f6c465070537ae44b888c9bd310045058862933327ec4cc4de787de21126f2c9fb1385378e45188509bc322e467c4dc18d421c6c6e0405d8eea0174686498193f626024a8c97512a1377e3b383f89b9707e41364d9d817a05426c9c325108930d635087751869363e19688449b1707841a34ca9995221ea685c3371089319e04e809b0876319c6ce849898cf027404d8d8a984310ec1bd4add864e34b2430cad100b6027c04d869b158a22ec4304ac1995221224f1ca1b100e26164f289e292930c9c42248f1915a2132470c32b1089236e35681f90e821b922d8c019003a16c2469c36d18420daa468c8f100f9222639e86e0848701644708a01130a144203fc01b029e364a02dcac500fe342c5748dcb157a228c6338aed15a218bc02d843b08aa2b0418e82431b4a217c55c83fb076a2222121ca0511b6252442883850782363c1b6405b95a201fc6858ae91b962af4451805b15ca027404d8499092e0e141da83bf07820fec55c8ab51562223c18a80f90f66377c5028a071416236c46888d31292277c4a0836f068608440ec81e1048608fc56e8ad910021cfc35687730dc5377e1fd8c6715da18bc42f4dcb9146027404d845b07521262444c09d01361244444849a9b4b100442f4d0b9b4a2b42570c5a71089016e3418c6700fe2b44317805b15892196232888e90c33694574405d9392236c502885a80b72bb404f809d01362b8455e805b00ba126424d888b07f620cc41887130ee6218450288db1392369457487430e921d3c56e8ad9156a2b241088d0a80bb0ed41d98ae90bde2ac202dcaed013e027404d805d00b62ae4432888b08aa20c456084370ee6100424d8863141636944698ae913860efc6e58ab490cb2b8455e8ab9062a2bb404e809b0932125c1c283fb10ca28146d288db15d225241df83c1111e2ad455887cf01f22b74108836e90cb027c04e8ddf10c92b8622d8ae1111d377e3b98ae1106136962f58ac895c31f245704c678ca23692040c83d04a2319c4f3407f9b4a020403f863d0cfd306e6078775183536be6d786f89bbb1ffc6edca131bb328544ee4dd78fde1da26eac32707e5374e071812c9ba334fc42f4dcf90b634fc43d4dcd983621226e5c09f013a213438987431062) (ReplayFast.packedGroup 6 0x6e410e4f178b4a168c09b8c1e9e2b2df41d48b4e9e2708cc00e81c518ed3c467528441070e0844787cdb11d9d3c363a486e29e1711046284f099de22d4a783c3c110a93c16220836c9e07285c43d4f018af613d277fcb9d14862b247734efd8d5a1cfc3834efb8b52134c25e4ef98d5a1b8256cca5315b23b9c5ec4ef7888a110c61d4ef594c62ba47738bee9de71d0c4274ef190a20ea41d78af89ddf0ebc4284eed827230c2775c90311c93ba6055860e9dcf3b8c32d86591ad330ac6b44ee5862e269a76cced902753b8e4368871085230aa484c90911a13b861e088509dbf3a9476ec9a7142d3b6e35089a69daf1a8c76b4ed9921a307276bc6a5183d3b564c385109da72c5c1ca8b329da33b441c78395165d3b46588838b16253b3e18e836a9d9b0a043b64ecb851e3462764c0e508460d72763cec716260e6457a4ec787220e3c5784ec58332054a761c39900860952760cbe10e622cb275fc7a900d613543734ebd85c60b9c0eb4ebb845a1c4275cc28f1ce21daa75bce710ed13ad604685751d671dc451182909d6315e42ba84bc9d5f3aac5b24ead88822d32755cea516993aa67528b5a9d4f06640a84e919d222fb2752c44110fd3a8e017802d06bd3a8635e832910893a7e409881b0ed13a762d486bb10893a6e0ce81089d3306740874e978d6e1c1a74ac72d0e6e2f72749c329108a072c1ad40998132012a748c77517b13a3e5318ae900d530062d386af09a614942e88769144618ac3c88c009bef2ca45bb8b45153a2f726b5cb5714ee2cba62cc03109a62a62556c5cf02f2172a554c32b18b129d602d864514e92a9604e82b705561daa550c4ad099e2a12538c019065629c254ec4010eea29dc687885c95330cdc01e803f07012a560338150952300bc0168362951b010401f87109513269c37b85e18bc20dba542c76914461ec2540c6e7142b071c50a4a7d8e6e212253dc6af0ed61b8c0e98a1494ef07846434a758c261924511806a94e30374536c35f06ba0ae40ff4a678b4e149428e861309b2172a513c5250979288e3b482b10ee1285615681fc9413305435784d50a4e1da2501c71b1bed280645a8d6a803f297c00f49fb949627ea4f9ca4713e527c651f89f093df28dc4f749ed94ce27b24f5ca6313d527a653589e893cf296c4f349e5948627924ebca3313ad26f651589bc9377295c4dd49b994a626e24dbca2f136d26ce51d89b29357293c4d5408f944e023a4b9ca2712e500ee015803a809700ac025404980560122011c093004501160498044804700cc011404580660112047ca23011d005e00b808e802b005404740138026023a00fcaa1003d27ee546801e93e72a2400f49f19502007a4f7ca7b003d27b6554801e93d72a9400f49e9955a007a4f3ca9d003d2796542801e93af29dc00f49bd94e2007a4ddca99003d26e654a801e936f29d400f49b394fa007a4d5ca91003d25ce536801e810b021400f40838106007a020c041003d00fe01f801e807700ec00f4087810e007a01ec03d003d01664b9805880fb26cc03e400b9366002a4d1c9b31345239e4eb88e6919b275c46648cb93ae232a464c9f31191245e4f98916921327cc484490393e6240a355ca030d55261e5018986925f280c49749019406240247dca0111f525ae500896a925b2804496498b93f6262a4d3ca0913d1269650489a692b728244ad4913942a244a47aca1511e925d650a89a4815f25d4057496192ea25820b3c9b702cd23ce4db88f2931f26dc4d5456993ca15a22a0c9e50a8120f64f8883c931b27bc41e498b93d620f2489c9e7107923f64f6883c8d5726ec35548fb93721aaa47cc9bd0d5515a64c7856891eb26342b44541931615020b3c91302cd02be47e80ae91e723ec05748eb91f202ba03ec8f500f9239e479807c80b323ac02c48e591ca0162466c8e700b1002e466800a9197232c00548c99192002a746c71d0e462e7a02ec71500b936ae3998daa9a6b1a8469a46bf817a1afa61ac71f186901fe2d7807e9abb22cc6ae48c1804e2302651c6a119450dde19783769c4f1d346674e0d865e389a6e1c3a71c1935c638d8dc298e71ae46b84101806a040217ac09505e931c635a8c7085ef025417b40d1804a0342179c09505e5079601381e483cf009c0f340ff806a03fa10dc0370435086601b8218843b00dc10e44f1807213c2266c0290999161e04b8586808f1ae463940238046011a022c0230089393e1da8d289acb0ec47274d63806235922c8c0311ac513d602084f489ef010427b44f9808213e226dc03109b5012e01d804a861f027c2c840e7805a039a075c02d01d503a601680e881db00b4076409d813a0c3a186c09d06190c4604e8310836b026c0da404980760122637c04118dd042601e8108821b00f4086410b807a042a11cc03f047108ce01f8232821f00f408744d78062135a077c02d01dd08160178204846f00fc11b423b807e08ea11ac03f0469137601884dc89b300c426c44df8062137a101c02f040507fe01781fe840300bc10041fd805e07f272fc02d1cbd37d62a28df4886700c421948c18d421a9c354800b03ce230450089149d170cb47164e8980d210e2743c5230c49392645c8e449387270c7244e8583661a72741cddb10f93a063c4886e9cff06b424d4e778afa15bc4194c0b905a15c441a49c39386))) (q (ReplayFast.packedGroup 6 0x2374011504f84aa094416282f49f2f0c5c1ff8f96986f0c5c78d8f5d068e30dc6c144cb89961ddc7a6504d9926412e2148a009eef2b647bb88d8a0932ec42f38bc0a087410c823cb8d208b2df42f58b80a08722d481d5041978a17ac5d1503f8b4e18f431286950a4640f628e830ea0772f145d185eb17f540e61ca8b8c9f3b0f647ce83d6a06f17bc5e05035837e09ea819c80707f60bb424850318bde2f12815c7bd05de40aa201c403205f1df442e4dbd9a0e1dd46de8c80a05b0bd415189db880621723e1c9db0f8540ae4f1887ca0530844767420b8d52082c37a50278b96409625690238a8a1362810c6470b95012e025812c9ccf1abc73386af0dce1b8c4098c1509ad3d260f08f49068d407e1638252a03b244449986af18661dbc28e901303b20d2406485b7027a262c03b901b838609ea80cc445088623b44c886370c723bdc802877d05e21ce42c388049f3707847cd8f86a02f18dc31c8ef70b7a3ec27d7c8e91266100418b8faea02b100449e8cb5194e284443d8da510ba1eec31b86390efa3bda62cc6af0b4e17342e5884501ae0cbc62c44e3888611142008317072636140658c87068a3c144d788e503b603142c188c909c63fba7cec56710fa076c0c282cf11dd166e661894a8b330c5c502895907ae0b3c1ec8a0b1282400c03e88e7183a24cc4888f9d0b36166409e81db1f2d404e26b86e6a023343c6d24d8187263602807cd0f06893f167ac8f049f5f321c7e28faea01b030c2c985cea01700140528fb104f540261228806a00f169c5a98bbf17761abc4228331065e27ec62c8a8118654016178877d1001400e0128027069140064cf85e29ee309e43d987bd04f624cc4748adf1ee22b6a7ffc8e903c2057e4e9878282af014c18b815f02ae3ebc1a44d858726361478d8c389ffb03e45e24fb1862e0ff47d84fe39fc618927fdc7870dc13fe66628da49fef1b9c7faca150edd3fce50a86e29fe316bc79d4fef9872360c60e88c30f76143c2b44fed8882314a7f5c32f1fd31af44224fe7865e3182298c6090a62183a7f2c5110c1d3f8e0cc862a9fc308c43884fdf82d602cc0734fdd82d617427edc3171fb53ebe7d783da9fb70ffc4fc4fd983b60d1a6c2c31707fe36127ebc3db04f21daa7eac00304f53f4e201885d053a0f5a782c4450886307276bc31d1e0930be3928211185e21221eaca0b140a25d4304860702720f542b08ed713152ae655c8013002e00544eb4a7b94f621127e8c50d0c0d3f3e4fb89f512b6329c1ec860110fd3f364ad8fc29f9734fc43f4fc9830202ac09e4fc78d421c6c3654fc583063e7a7e1c0a507b63f06166827a9f7f0c5c2008da510ba14fc64b89af02ba058c1ec8345128225724d7c63b119a26ba7dec015136d3eee00a89ea992f0c5c64b4eeb9dd603427dcc1bb053609ea7dbcc1910b93ed63a48c989f671abc3734fab91ce3eac482800501a13ec60ef834898032ecc2d38ae914c62f747d486af1802038406b85cb0ed627ac26a828500d53ebe0ed827a9f5b29fc7708a6e9f573d6460e4fa997663e9e2d385cc9f4b37bc78d8fa383b630c27d0c4d30b953e7e18b8f1b068a2334052891102793e7618b8a0b140a25044c5895907b20f5c0e1827b00a6077c09e8f9b81920d227cac31708023e642b38a19142e2504661895b1eba3c6c6d283d90c6e3e544858d829f330c5c20088e711da24447cc8da510ba18dc31c8d83192f3c6c14e8c9712793e6618b8a0b140a25044ac8f9507b13e5e06783489f2b0c5c7ae83451f27032409e4f91939e23f27c7cef115e93e3613d83da9e8b191c43688710b4e3d142394f8b96861ed459f4f8990e221bc3d28c42918f3e1c48986cb0642231a7c3c6a50d4623122ccc5990b3623127c2c6af0dc53c3e3da82111e1e21f27c1c1cd05213e062ca8bc69eff244c4df86c89efb0cbc19889e89ef7024c04a82549ef33b8c5f742d385920b4c126490986da284c48481009eef0fec4384f758d9a13245ce4f73925228da7b8c6b50ed53dbe26486cc9edb1ed45c34f6b970a3cc43a487b517153da637386af14b535663268d589ecf3bc45a64f6594a61e3c52d42478ffe091c4024f63947e30ac5c44f618d7a0a143b54f5f81f22bc27aec31707fe033c1a24f5b802e004c01f4f1f8dca1b840e28f1e9eb32434497827b07b63d5e052813c9ea31ab43c38f509eab1abc3c986e69ea71ab47a8c73d0dc53cae0f086a11ae21f0479548d983c21cc446c8dee9e9f05dc2e64f4d83c21b327a2c429196631942a9862b1e8a17427a5c941068a3d2606185cc88e721c443684730c4d35a6771864b0c9a35a27a3c5751be93cfe79f83d89c47191c438886d057a169c6f88e231e8605dc0358c650c563d160598ea69e87169c32385cc9e831f1c3834f3f92c2287a79ec3951e370c5c78d45b9906e16e43654f3b8662211279cc7b518493cde2cc859b11853cd642688511de23ccc1e08b0315ea1cfc7888b049e673cc47888b4c9e632e1439f8b869e5f03345784f2d8b4a2322795c6cb183a14f461c49d5947e2b145c4886f10e2196c61547858f0a01644ea4f2995b62a5c61d4c3d83c230f2793c73b173130f64e0893f0d9630f41a34f258b46269a791c20f0416307a654cca910913c8637286e11e3f0aec0fe4f1d9dfe2df278dc3fd03be0d0a78cc25504a6) (q (ReplayFast.packedGroup 6 0x21ec6d187b512bd3e9655185e7150d257e64381db1e362b9c83a8a7d043a27dc4af891a9b4721ec3dd8443088a321c0ed8f1b062e10041a28c951e0a257c4fb8a7d17663d7480b8f591b4a28264b08a1092bf0c5c20083451986256c6d28fdb1eb1235e200831707a224f465a8959194e28444ff887f10f6369442e840314fa1ecc3dd8bef0ee61dec5308aa315ce37dc3578ef702ba3f5a271c401062e0f4464a834501863bfc271887f1432285c6748cc312b629f46d2885d07ae0f645518ae71bee2f443178fdb0c661dcc13c81390c0617342e98bef1f4a262c41f85a909aa1a9c3b7876b17ce1f6c29344e3862e10041a28c8703b63c6c64a85b311ae286450b8a1b19d2330c53e8da515462b9c5e88fdb0c66360c466892d120a2e847e684e301a1235e2218441190e076c78d831708020d142d98a9d10f61ed43dd88d7141216744af891b043a41d47828039006a2a8c2f18da314f941d6049809515ce41ce39b8a7d1936094a4afc901125e09ec54783db12ba257c4c5898f0d5612a43074a8f827204cc0684a09990e076c78d831708020d145e88a8f14fa3f6c7fc48d790f61eec2218445190e076c78d831708020d1464a80cb018a2a3c2ce88d714162814674897514fa2a8c57388d11dee23243198fd091af0c5c06587bb0f6a1ecc221844508020d140618f1b192a2a746d2885d0c5e18cc3b987f50ff21fdc2e685d31e5220fc2d585a900622a3446b8a9315ae3bda46bc4bf1e36110c2228317192a3ca40888441087628246c28ef7123600e40198a831e32235c2844a0995be2aec5048e0d01160422547c443088a2f445478ad314fa3c144fb895b1eb1132e2658bc0a0e332d44ff8849145f1cec5cf44cb8bd62e7a04dc09b099628bc595506d8cc62c727fec1b30d2d28be5178b16956b22b432885d30d3a1a5c2b7854b061d28be4568a2f156a2b545924ae58b2a2c6a265c09b09962b945c788ad0cbe0f447fe906b9702198c5c15055979e411e3318bc09ffb190434b886d10e205cc77ac2bd085d2b965728bf71dea2f127bcc4ab09b13c3e60e8f0520553bd63318bd30cd619b445d8ef517be29945758aa70cbe0c5c4948b6108820e1c787893d185a329c1b690671ff93c3e39681e114ca2bac5538317068e030c77f8bb50b2a03347bc8b0d20d6307277fc5a70c7a173277ac92913062d845f48441070e3c3a572cae5117624a48238387117624a44238ef51dfe22ec02d8bbf14962b5247bc8f70cdd411e02d9043946e2b545ad4eff80b6197c3318eff1a02410c50c89411ee6293c0f083fb1bdd410e22086630cd619b418b90671ee607843968a4f07f637bc4a1893d11aa30b47bd906f06da3ff660e85df01f63e1c4894a4f949e36545e64a4f95aa21c43208a4e9ee7294c56a8bd89dff016c51b8b550c82355c43886930a9e32ca77ad0471176016c77f8663177d2b9645d8ae48997026c2658ef5171d3cce259857309e93bd651f88ad07a2016c77a8b8503c23ccc7788eaf169a28641c389411bde2e241fd8e6f1ec7195c4384f3397163bd45c281e1115a0c5c1e883931e6628644a08def068e0fec06689d516fd3cce1c9872d03c222b443d8b7d00863ccc5bf80cd09920d1c4a189c511aa3d343fc82549e67016c32889d510da38447b181731e2b1a5c34e856f061d3bd645686c11dea3ccc4264ef5915a319e1b288511de23c542f68b808997026c77a84cb11760c5c4948b6108820e1c7528a19129a0db442883c11ffa2c3261bc64f09b1132e8218d55099630dc50c894d099622ec5df8929062e2d6c220838706da214407c83c1160d30de45d89291d51132e45d8c671432132c02d8ad48997290c52981e1144a288401089411bca22ec494905d146e132c6418387186d319e45d887f1d4a319c7b98ad4a087413482388bb1252410a826c8bb1305411e45d904d0f1e2184436504397c63c445ad503b90f61ed45f14ef591762fdc572cae514be2b545f6409b81362c5c04d8b2b164a22d45178ab515ab3b8c32b90548137411c821905920763bd404d8ad5178541ae81581b30b021a6a7bcc1e1062e3c6c7ae8347187203242658f871eef271447e4ad595d2298c3318bd10c823de204dcad5072a1cdc53e89fd11aa026c83289f71eee41b4835506f806600dc54981e104a141b62f88ba6a0d70c5c49f8c9513822a0c5cc8b9303c2132c1a385b9186e269a7bbc3950ca23dda04dcad1013541a604b8095100d026e32f809b209a027e5ce85f1175d026e32890690136027c34c5069a09a2efa833c4431e8b1ef443e4cd38f46334a56acad50bd6290a56ac65f0cc62b542f58f44a0cb3dec0f08ad6a0c72bf4830c1b3074e12527a2c66307a22e5c7a285e717252b5604d809f15aa190434c4effa09a2f3452d8d5a9deb3bfc5e18eff17423bd42f28bb29dff0e5453e89f713fa27d44e0893f11aa329c43f887b0f763bfc5df805b209a4184773c5b320ba3b9a830cf3d072a0c5c64a8737174e3d7482f81e109963dec5458ef6a0bf17c45cc504da09a1abc3c7802f00621b9a829c5f7160d3bfe77f8e3b8bce38ea77fc5eb1dfd016e02d9052a0bb00b40188a470ca2174a02dc09b013e016c34e505b8bd62e7261bc6a30d4a30da82ccbc120af2e7c2f58bf4a0ab3b8c73784271c29414e04d809f0d354146328887091bb) (ReplayFast.packedGroup 6 0x24bc13d83db02b2029461c8f59118a18cc78b8fd0822b2b0c2718aba8067100442e877b1b4a100c22087f90fea110c18b80331dee233447288e90f76241448e893310f6286450b8a1b124a25044ad8c87068a3ebc0ed8fcd0c62232406885a30a1e262c25386a70ad208743fd87fd022a094a3fcca3509c628f23faca7f09c629e2019c4430882111418b8fdb02ba250c49e88d512b2329c1ed887b0f6a1eec3fc87f51ee209ec4998931006601f27b8c1db037e093278cc401062e29745718df710fe286450b8cc312b6369442e8fd307b23c64600c38718013c660ae853f11d2274c4a08a770f0537de2208c0196ba2e2c271c8bb125103fe04d80ff09c630046fb8f191f1a138c6008ae71546197c200831717a22f0c336866b1ee228144ac8ca707b221f40978599196e2eca7b8cbd120720e4c58581b315ce2a8c5308401062e369442e84030c5e1dec34a8bef0b023dc431c88cd1872244460e8f0f20ce092450c8a171282256c1a48f9307b13c666fb84e318022b9c5518a6108020c5c78c86670cd2287c5058a05128225646538c871e360f5c83381db11dd287e334866708020c5c6d284030c0218cc31a83d91872258460e8a1f20cd3c662718c0115ce2a8c5308401062e2f4478c8a0b140a2504747834517663cfe0618efe9e33138c6008ae7154629842008da510ba3efc3bd86391d1e24f478c866d17853c6620083171f2a3e7c79f90669d1f100418b8959194e0f648338567030a3e626fbc4e318023c646fb8a0b12822f0c33184e318020e4c5858df7140a2564506898514162e340d9887915ce2a8c530865f08020c5c5e88bc30cd63f5c7e1859512263a3c125877b0efa402677b8f9704924022747c59515462b9c7828bd11332110c22285810d2a190c31f8e8f05323fbc7fcc443088a23b44c885e50b0d3fbe486831700aa14d42e180c91eb204f40e183da84971ffc12588049f872ecc31e8fc29faf2e345738aa314c218bc80c8fc29f8b1dd43ff4fc39ee22fba6fbcae7154629846fb4f1989c630045738aa314c23c6465a8a111bef36942018df717a2199c4af4df797de18bc5c68ae71546298432f8f711bee3e927b8cbb31f5235ec7ef81b3207d3c666008401190e076c78c8a051ee23e363318bc29ee3256418b834501863c6c221844515ce2a8c5e88eff17663d745e1866b1f893c6678d8ae7154629842008da510ba3f6c3bd8ef71bef19ac5e14c0188020c5c1ca873714fa27dc4fe89f5198624fc4ad8985194e369442e840320060d0c8338fdb0ee61dec0ed8c0107ae21f43da8f7098033f6c18b8401200621e48348d831f5e24b43008f8c89c7138c5fa48d7862e10042de834489c70e548389049072a0c5c200834501863bfc82a40ff813603fc27147f79fb61aae29f815f91d2057a271d0391716235c5c68ac314fa27d4653887f09c621ea07fc09b08020c5c82c80ff0d5621fc50c8a17124a25046748cc312b6369442e840307ae0f643b9877b0fee057418b840120060f44643834514fa07640ed8ae71bee2fbc61c8d83119a1abc4c9892d120a1b8c13d871300ee01ec177902b05963e7c2c382530c62010c54746ab8d561fde1ca8bc28d571aac50c8ce914fa2f0a355c8d710f62b3c5e184e38f761ed478d8317192a110c22084010e6e29f44fb89fd198623546d2885d1fb61dec3fc88e51dee00ce48e80331e3103fe04d905908020c5c271839507260e1c5308aa315ce2c2c0d986ab10fe286450b899f1986256c6d2885d08060f5c1ec87730ef61dd413c815d1872360c5ee8bef120e242c49686af01fe26bc7e4876b0b2a178c3b785771316129c0e188fb04f61bac16087ee81ff267c2ce81370272262c07f81c30bc6129c46146ab89c60e541c98b0b15ce2a8c530840107a21aac49e8cb5202a329c508887b1b4a217420187b30f762fbc31787730eea257c6008bd08d57110c271839507262c2c5738aa315d229841c28401062e1fdc5d985950d56286450b8a1b133e330c4ad89851b4a100c7d886390c6e1eec46688e9122224cc2de863106920c5c12481db048a09ec40383db0ab63f242f146ab8b2a21ec3da87bb1fae1aaa7d8cda508063e92355cf0508020c5c7d8834903b607847d28da5141626644c585c309461aaa7d2c6390c6e3bda3fbc43b09c60e541c98b0b15ce2a8c5748a61070a100418b83d10b661fdc5e88fa5142e286c661895b130a369420186330c6a257c6c188cd0f7624b44828fef069203440028fc29fdf092412288070b062e827d2c59d10f61ed43dd8fa51faf030c0254fa59e0a100418b8fb10692076c0f0895f1b4a282c502898b12ea1aac254860692bf18cc31a8ef68fef0e541c38b5f07262c2c1c28eff0c7a030c1a481e117ba31645f744e388020c5c46b834509c61fdc43f8a19142e33a46618a7d1b4a16f45d947f79f4a257c2ce8fd70fee286450b8ce9198629f46d2863117653f5e5738acb14fa18c47fc47f790f61eec64381db1e360c5c2008345192a2a7478287f714fa2ecc7ae80c90c623bdc4628da50a1a368e50289750c0d1fde43d87bb1e0a24bc3da8443088a0c5c2008345192a27dc4fe8cc3134e369442e86ab094e3f6c31987f71f9a3fba4afc4431e360c5c64a895f1432285c6748cc312b629f46d28ae7176618e431b8fae92bf110c22084451f4a)))) (q (q (ReplayFast.packedGroup 6 0x256c4c283d707b215a4165813d000e23ec39088070df213ac2c341578496055c56187fd155d092e51e8a29094e28d20abc55b08020c5c1238a1720ce21f42b3815703c21cb43ba885d141628146f2894112b21b241a483d707b2070c3518185014a307a0abc1570f05091e20083171986256c6d2885d0806287c1ec877b02cf05744d741578ffa3dac429403582ce055c1238401062e092c01a8157048e143c49e84a28a1f369431c84030c6e23a449984010c620c5c4ac8ca71d1e0f5c8338fd48947055c46b8da4849701e403a807b0cce3e520abc24702ce055a123c8471a01059e54e8ad702ce2b6c4c1824591762b0a0b3c7210f6a3a0c834415788020c5c0ab8167006b282c5028941129a25646538c871e360f5c1ec906703b6061413d893300fa00d41b687f482cf3efc3318a8b143d055e33385671a7e3efa067c0330492128c18b84010a1e282c4a09003140a329c4ac8a0d130a283c12383930886110442387f5022a1e0c122877b0efa092c2ea86671e0a3bdc49780cf02ae04cc0b345d5908e091c2878a0b141a26145028959194e11043fa8115048a1df43bd831708022504801839310f217e433585d5201117e6220850c8497110408a87f510f2197c31790190cd615045c04245862e10044a09003072621e42218445049633d478288ed132226842ea86630bf2161c39c8e37200a09147cb8c388bf316142fd45d5888a110c46789b5062e10044a0900310f2406478289990cde16544c58ff900ae3fba123c879088611044238401062e1fe43fa81150a1e282c5068a05128226144ac8ca71b023d7464383451e36076c2ea82470ef63bdc3338fae8bab110c2228cf51e0a23b477b89a10b0a17ec3318f588a1f110408a87f50ff23ec43358b81117624a45a944a38882092401984a30726143c5618aaf094e2aea287c3930ab621e420083170a1e0784396877510ba38dc5058a0d140a0bc46f28941130a329c3648f4d20060d241258cf50a6a3c1461c80c71f0d143e22083930ab60e1443c865f08020c5c3c185fd1cf217545058a0d12822614286866311de3bfc31e80c30692091440385810a1e22ec34945d5888217f43fc865f0802369442e84030c5e1dec1ea863511de143c2a0c8bb1ff9143e21d83d1170a3ab462c8b88894700cc2218441088a09244238401062e2a743fc87f5022a17f42878a0b141a25044c28c87068a076c0618eff0baa23bc33386631e0a23b44d0850d1b0a1dec251450d970222ec78444a3818a231428685a3131617e425185850a8123be5c184e316a9175678d8c8710f23f6c1ea877b0a6e091a287c4410bfa04543fa87f90886100418b8da510ba100c3b9877b07aa18d47ed815d127a25641ed850f0cd63c14497827b0386175448947fd91763b823c1caf911763e3a2fecb7f09c62d42287c44108760f445c08bb916a60ea480343d5935e199c77b4249806637dc5718a5d153e09246008401062e0f5420083171b4a217431b8639192e23a461c89d30f0629dc49e8959194e0f5c1ec887d0ace06141678c1c8493300412444a791763bba124cae3153e100418b824907ab282c502894112b2329c6438f1b1f3909265718a5d208e3efa019c401062e3c64019887f1432285c50d89411b5a330c4ad89852006369442e840307ae0f643b9877b0eea057428788cd11d230e46c183d5122224cc4c983870fea092431884a70ad209ec79b80770f7a0b2c4c5813d000e23ec39086f91e1e13fc2c345699282076c0e183490b6e262a253c07900f6402c09e4249870e1fd40ae850f1b0636b418b84a7135e1c843da820b0491143e036806f00e22b0c08a8ad711763c444c18f2887ab250418b8401068a321c0ed81d902ba400c49288cd11d230e44828933132609ec03b807b0f7a0bbc1658f9f0c62180c547898b0d3e0f54389880704a6010c2c343d58dc6213445d8b848067110408a803284831dd440440339e3211043fa824107aa2814653887b0f760c5c2008a0b1282400c6f28443088a307401981e10e5a1dd47cd86c8806709045028ca710f61ed4253803287ab2814653887b0f761ed4506898500660e4c2218441088a1004253872d0eea156c1ea8097012a20221eaca0b1bca1cb40f086c90d4620dc7a68941062e0d248018a0512ea25645068985183a143c480898707aa2a3c29d8fe48ab729fc45d8fac8a1f379439681e10d921a8c3528f4d12820c5c1a49003124a307446889771f0e2474063821d1f56015c17884cd10121414127424180660e14221844108020c5c6d2885d08061dec3ba87f50ff20454120863512be23a46c187bb126621ec73c84a71432285c6d6895b041609ec1ed82498272180c46186a713150906220840110ba1dd408a87f90fea1dec2018da50066110c22282490c723e9480a88cd11d2244449987bb10f6286c4c28a1712b628646d68385062e39e4253820b04f60f6c09e80c90692090412286f90ab6201a124c1150ff21fd41c28317135e058c0ae8e79094e1ed443d8a19142e25046d6895b0692082c1ed824911dd129e1c98385094e3cd2124c24503b609241c98847062e1eec43d8a171436256c4c283db100e09ec2c18933134617f2253c85311763cc2019c4430882111420083170fea1fe408a8033141628144a0895912ea329c64383451e3621ec0ed87bb183a) (q (ReplayFast.packedGroup 6 0x22f42fd4861849617d42f98ba08fef2c2c5818783872a23621fec7c70e110f565638a8317363bdc1ea8d148497024420080350fe6092c81c8ac3171a28f446c8b7d0fea27dc661893f1b4a217478d87f6849700d445e80910802110421d824b0baa0ff43c188d90ff1175601a809108861fcc2ea839308020c5c4a1893d196a23544ac8a1113fe369442e853f10c229845738ba117ba010c0f087330f02094412a902d126a24dc4968c3902ba40d41ed4861880223643fa8b988bab0e4c53b8bdd0bde2eea125c035117a0244220843b0a6217542fd87830ff21fd44fb8cc3127e3694317824a8ff32d7c8308b0a8feb1cec4244783870a0e5424a81b31615092e18b8401087617e412588bd190e0d140ec80c30b9a20fc37185fd0366125c414869c8bfb2c2c2f58afe8bf72d3c8308afa8bf300b401885d28bab418c5a845318a6216662fb85988b7f2e845cd8725109116662f68bc28a632e841e9c5ef1729092e45e805b0f52194c12541c38d5e1fc2048c0350122070c45b844116c224a45c741c38a620f4c0e183fb116e110418b905d19f217f42cc8ead170e3bc442683930e922e14501877310d916967e384bf0b95166645b805b19910f4e22083d30a6322dc18b8cf90a623ab45c38ef1109a0e4c0668749170a2df40f084c90ad30d1c6568fc68a6322dc02d84411252410a1e9c3d30bf9141e26a88888387194432a8861148e32cc5bf409b8cc62eea048c0350122026c5fd8b8d11622ba45318ad517dd026e220843b07a2026c2fa81c315da2d845c78b0d117a012e0d983a709320ad421b81770095070e1ca83fb0bea236422081c31162016c5c28a531606109c28381b31c2a143e2c7869c838722c402d8317072a17d422083d10f32070c32a864102f6141c5c1842f0b2e0abc15c8f53170e1c9442489f7134e2e2434f8f550ede1dac2bb84ad1acd141e659802b005a28dc51584a383660e9c09641c38f3222c4436409b872a110421d81c311b217d425188b101360ff65c28b5720c22c0a0e1c4410876070c2fa84a2849722f412587a883871fcc220844307fa070c283424b8362092a0e1c395062e1b040f08731109227dc4fe89f5138224fc46a8c95068e41bc06485b9118e269c48d89370d4a1a840e145079162016c04d8f731709026e458879910dd024601a809114c62ba45fd8bb319922e32048c0350122026c283450d8b1e1a4a283cbb511622dfc5238acd15aa2eba04dc39501362364283850d10921cec5d1450d872a0c5c4fb893f0a1a0d1204dc4410876026a286c0c31dfe2f4c178c6631789026e1fd82f0812300d404d8a2501222bac5658cc91585129e4fb884881370e5421d8035013623642538bb5159a291c5bf8bab0f32412c45888751c2a0c2424b868f106220d43d987131951129e1ca88d9088210ec01a83d1094e141c5b08b8f117a40c458681b3074e126415a84370ca6038434e86971dfe049c2c681050cfd141e458865120ba016c4368cc90f322e12253c44108760bc617883d309472d845c78b0d117a4182178c3d320610456184883081370e54220843b062e0fec25184a7022a33a4424873b01363994178409b813619445d1409b81362e8a253c39514ca291464a88b10ca232d443a89ff0f3221243988a5089472a9c54383d391624142125c49710461a7208ac3fb072a110421d84a305e20454424873b0495045621d844107f6128c1788a1910f626a41e983fd07fe0e5418b89f7127e04542538f051dee240429885a50b4603447ec88c4894f0e542b0860f0c16164c2ce862f1e922f1445889d510ea1e6456c42f1976a2bf45a88b7f1162418208ac3fb05e22e9c08a8bc485e317ac17844a38bee0bc65c9824b974622c478e41c3843a0bd412641159162016c52789d4813722c44384035813600cc593811514e62acc2008317038600d459482f110fe419c43e85670f661ed45928b230946282c502894112b20f5c12583d889471ad4200885d0ee61dd4590876b0e7e3fca178c5b3145a2acc20083171432285c4a08cc312b6369442e840307ae0f6431886370c721dcc3ba8279163e23344748b21203a2c92125c185183a24344978fb906923e5c064906d0279091e62e8344806b00d40e1ca73145a2acc2008317163603fc59481c3048e285c833887d0ace1ecc3da8b251646092c5058a05128225641eb83d9030a01f44998fb9190e0e1442888bb162d092e35a8a73145a2acc200885d143e1dcc3ba8b1f1642169c39f8a7a838728b45598401062e21fc50c8a171282330c4ad8da510ba100c1eb83d902ba1dec3ba89af119a23a430189051232262c0e181e7190e0d2408b8a8e822b11045898b1709c60452124c7291641055e0de81e6822b2ca407fcb1d0bd62c62067cb1b006b179c58e4033813603fc0198249019e00d41c387f9022a00d41c28393070e055c200831704960784396877510ba282c6f289410d9a16fc1a4424b806a0e141c9838702ae211c20083170fea092c5058a0d140a24944c28959194e0f5c1ec906710fa159c0c287b50b32307447688d10cc6165c49789a1123a262c0e1827b043a077c3be82f10bf61ce4283824e849700d41c387f5070a0e4c0ab8401062e36942018a1f0c6e18e446680591872360c48889950a1a19b43358595183a1ef417790671432285c50d8dad1316) (ReplayFast.packedGroup 6 0x27ac4f68df720b92426006800f0022044c4f6905d001e003400881811a9226f20c0c3c10055044e51d808f146e044c51981811522298a0c0ca37011e044c5198a6b1d4606022ecc63710b5060602f8031005a0044007800d005e06044fa88490e260d7c2ec83b1107e26dc372873114a5176602f802d0022003c006802f06be38141d98e23148d0606220831d0022003c0068ca7185a3a941b685d913f5044e5358441063a28945108021080228ac0898345127a25046538c2d12b2282c43e8ea50ace0db450983d91fa6369442e818911da14fc0ae8d8282271004220831d144a28842fc8da51aee282c502894d194e25641b68ea50ace0f6405181130302176448445f98022003c006862f0b7a17e44f9402b805a00ac3fc4a2b805a00ac1c283891455023e7ae808f14b511ee1af847b06c1296e4548a5b111d3dae4a8836e811f117422f808e9ebb296c454888c9eb3120434b4f49878231fa6f8c5a71be13d06466896708153cd66af8a569e3b19f43124a5b94b63c6622f88a90cf22242548c05f005a00bc78c4a5b94b62a4266cc211071e336453e4f1b88aa10541f84ea380be0e141c58ea314653c661da835e9e2f103c1f84f1185ba0272787c89b11193c261f18290811f19dc0474eb388aa22a474cc67311213a3e1128457070128ae3fc8a2a9d07111c509887c9bb30a343b5405f8022003c006884300be376273cc73103c236666cc88489ccb067c0cc83f49c4717d44de405f8022003c006805f13d637de2f389fa9bb338144f94dbd8bce292a6c2c6a30d4a230a6b3c3c310a132d645d8a3e869b1ed471b405f8022003c0068a4b196a291c6b3805f078228fa031c77310b9017e007800d0022017c4eb806313da00b4015885118fe04b40948853116e29ac0d4801f021e0cb451d834d0069017e031802d00563614515805f07761fe26c2ccb5148e35262f48a4a928722ec679434d8e9a1d1c529805d1375018e4568851115a352443883fb10da1dcc4218df1148e292c1898011001e00341c2834d13ae018c52985e914560f0c42689b70e2607841a18943138a290c2648f4c9acf17a44de4d498022003c00689e50ca2291c2f28a4a80c721040088063005e1b047b2901294b71f8452d4d0789ea1c42548c08f0fbe296a030c4551146224202fc06100be0c9c1dd8435152133e64898a0499af15d43154cb590863812656c7930f2201aa650c2110d4e0dbc07d88c8992f0eec63dc0e306b9317603380650f5d316627684ef183d3136215842d00d53006437886d0dc605ec6a44aed883a107c70b806b0aa621b256cce230c8e21c4436841d083e154c0354acd94f62f1a55ac1470c552a9e2f68b0e951f17a45874a7b961e17b45d24a79989a252a533c3f3055e0fe2527c7ff19422122516c18d0d2928a66ea83f705c239a250fc1f90dc5283e6f2894113ab1b2441c834293a7169c77f863d1fbe189c533862a934719444368871057a268c035854f0d261a7424489b5832606d24d1c17302ee2ad24bec46507e125de7bb86c68a6b07e43c9879106b60d7c0bb806a848726944d386090c1a12a43338533048513ee35a8f4089e3101c3c0885c893b1a9418c89a680bb1dd435087150f6a268c24e86f31a6a01744e58dad005214ec4e08cc313c2320442e90690ffe0594152805919ea26542818586893b1ed44d1887b0e2a1a843ba84fb0ac614d44f089df1bca330c363885b093a25dc4be85d709e125de29d89770b7613324d0c3a306f5235e01c88d68a6b1ed44d1887b0ac613ec01c887d1342062c38a86a10eea41a43ff88ed132214d436389c5141a216c29b85868a6b158c29a858693471ed438a86a10eea286450b8a1b1bca36b4661898519021b1c64e8d071b7a216c42e906910020a9429d82c502ca238a27dc7b50e2a1a843ba89a310f6286450d8de5130a13ec36349a389d62b3c3da87150eea268c27f87fe934700e43da87150d421dd44f089df13ba37946618ca719021b1c64e885b10ba21f415284c702ca268446bcc3911ad26863da87150eea0b441638d071bb22002486c3b31a5123be3f1889491b31adc35c89e691af158c463c18b183922261b682d106dd218611483ad04e51fde062831b068917f645c8fb48bab17342e7817b19ad16fe7648c7a8a631b6c36e855687ab2104759424b8e622122048c015002e00f2025c03507a2024442b824b086222f420084410876016c1ea85310f06012c5af453187aa00d41e8809110ae092c21888bd00b61004220843b16ae012e298804b0fed14c62ea83d5806a0f440488857049610c445e805b088210ec29883d516be012c58543d58a6200d41e8809110ae092c21888bd088210ec1ea80990be22d3c2df8afa87ab0e54298803507a2024442b824b086222f4200844108760c5c04c85fd07aa282c4a08ce9068a1fd40618b4f09462bea3fcc1b3025917f62188b5115fa16fe1d381b3093204b415a85fc87ab100442e8773072a0f4442b843108820f5465a89ff0fea2d3c57d85bf074e06cc7a9812d057217f60bb843687ab3694200885d0a7e1dcc3178395117a0c5c8018c871e360d147ed81d901863d4c2e6883f0b561b8c389884913ea329c1ea85fd03661a5c0968125074e3a622fdc6671a29092e1258441087600d443085fb171a22f43fc45fb888210ec01a85f116fa))) (q (ReplayFast.packedGroup 6 0x1aa808c333066a27ba805c4670fc22252804c28d07e20ba43b54f45858e3d12657c747195d401e42d885f0ef610146c14a1d931e2872802c6b30dcd400e2d785ad13dd3fe62aa817b00d53cb62d18f2c9fe70c9c63d4fef82d2054a7eccfd70cae3854678841d10dd3b6630786070306057476c4fd790e221b420f8cf0885b30ac21688709fab089c3844d898efe36227e8c45f11212af655e80150026005c4f74fcd861620d27e1c32b0d6a0ca45468325064e0f542a484ad09661c1c388823311b63efe3a287b09f6b00a401386cc9a971104612836b0f66352a66bc5a719ae35ea74dc0bb1d352ac65588015002e004c4de4fb190860dec1bf819b02113eb605b80ea9f3f3e7c1b5836d042203e45824f9f977a40a45b54ad986be02dc707400d801a2b62576c00d15d916fe00685be989b00346264091801a0242669c00d19a532b60068cac9cdf00347374535801a14d2600c00d1801175600685d4934700344d14473801a11ca7c4c00d1f1135a60068d689aaf00346ab4f5b801a3d6a75fc00d1d7d3b8e0068ee29d73003475c4ecb801a3b2a042c00d01093ade0068eb694eb003453a4083801a020a01ec00d00792a660068a98810f0034043403f801a00fa020c00d00812a360068a8c9c2f003470b47a9801a1ea270ac00d1c2934660068d189ce300347384e0f801a383a6bcc00d1af133c60068cf0999300346644d5b801a356a500c00d140132ce0068cb29abb00346ae4c43801a310a635c00d18d531e60068c78988b0034622406b801a01aa61fc00d187d30ae0068c2a988300346204f8d82f605bc1fa49738aa61362433cfad1086219c2e5855309b23e347d6486b8cc621ea433c00d1f5a25cc433886b0cb63e7a7d6c65110e621b47d689f09f5f15142934f09855e3c227d6c00d084a11fc245841515313eae0b681509f4b0ab41484f93801a3e4a7d1c42502ea21c27cfce6f13cd3e760b884969c3305bc0a94dcb87160c5470c8848918f0ec46e5455d8aba231a7cdc6b50e213e664f589fb1f2b17ac4f24f938f661ed454689ba9f1f0d741b083b903fd2b560068ad49f1b1e3c4f34f77837e086a7b9c89b10d91c2e35a87c70e152b5645a8ad49d170e942278e8a9c8b003401f803d06260c5418b89ef1bda26ca65ac1dd06320d1a531c3a5070128fe1d68e44945728ac4f540218bca27ea006c021001a298c65a83a9147d32d665a88509ee31d3c6454f69a022321a7b2c6b50fba37627aec7d9111d3cd60ca81089d4706540a9480f901e1a62740c7451a09388e334887e9c0b19ac68a4df180ba007a282c23505ce14126dec4c10d461b2a6a4c58d105529ae331887e90c31d1c4304a5f8d4e1aa44644a578c4a294e2be876894971f7c33d8894948722544098890947706d434d4a3785ca08d2008c3a703661242007c1ab0d290036007800d0022290c519c5eb13f524e648e8938945728ac4de4a258c62217a510c7450e1126ae14683f89323245c0f349638ac61bca282c2df0ed5095648e821a84870ba423b4181851a119c1fc411383be3e8a057c18f021d023e1e189cc8043008451f405f8e9e0f1202bc851109a1d341e24031915a21c2017c5e913f500860108a630022003c0068181137a292c2f68a42805b403c42e40218226017c016802f004228cc2078360805708cc3884021822628dc0478a6b0022003c006802b136e015c52980af13da0e2c18a8a25144200c4008800f004200340178243109227dc4fe89f5198626146538c2d0312095452b8d5f0d5a1cf43738a43003e1dcc523885b10ba18bc2048a3b0f76284c60e8c390c6618dc4d58df113e509561c58243109227d46168ca713fa273c4fb8cc3062a28940188011001e0084006802f04220dac22389e70d5e1b9c3b9878710b6217400f8409080e1ed4527887b0df214dc46b4243806200bc38987251e6902be008800f001a26dc02b8a531eca00c40178f6880af0f44008800f001a02bc4f68415048626444b1800d001e00444f681e10e620e2c18a884913ee27f44fa89c1127e261446a8ca7068e0d0c0b0840d00ae0a8415482551e9a279c008800f001a22d4740801f101233d4282858693ff15cc3884243801a003c00889ed03c21cc41c583151442008442489f7127e0d1c1a182431cf21a9435188c301924172250c5610c1d090e0b0800d001e00444f68a2500421dcc154840d12d223a43bb8a5f116621ba057c1e10e620e2c18a83d1144a008442489f713fa27d44ff89c1198624fc46a8ca7185a13c41a3834308122a4461c8d8311ca24dc48589790312090c06680c5027602bc41b8e790d961dd425084cd1d86398c17a418988920db40c4887e95231dfc7a685f98a76216a121c38b03c20c54398884913ee24fc1a18409068e0f4448585f90486296e052813a84870e2c42489f7198613c40108315127e0d0c2048a2510b61dfc4728903068e36f45128031005a00440078021001a27cc06880a9048626ac31e89668bf30e2c0f083150e6221244fb893f0bf20d1a057c315144200844d3849d0d46230c07980c5015d291e203902e81ef112407b836c94771cd45128a21004221ec43e87ff0316111c2c18585187500ae008800f001a00ac4de8011001e0034515c5ef13f500ae1de802a92cf169c2e84909881a23344b3411382262424008800f001a) (q (ReplayFast.packedGroup 6 0x3f5a80bc05b202d2b5602d8ad4801b016c0064aed80b62bb22dfc05b0b7d313602d8c4c8123016c0484cd380b6334a656c05b195939be02d8e6e9dcf016c773453580b614d2600c05b1801175602d85d49347016c4d1447380b611ca7c4c05b1f11355e02d8d569d7f016c75f4ee380b63b8a75cc05b1d713b2e02d8eca9d6f016c75b401580b60052009c05b0025005e02d80169c2f016c70b47a980b61ea270ac05b1c29346602d8d189ce3016c7384df380b637ca6bcc05b1af133c602d8cf09993016c6644d5b80b6356a500c05b140132ce02d8cb29abb016c6ae4c4380b6310a635c05b18d531e602d8c788093016c0244c6f80b631ba035c05b00d530fe02d8c3e9857016c6154c4180b631028bac2a91e8138661fb83f1032e38628b9c05b1eb6004c00b801500821c3a8b8c6a10e2e1b1a8b7c05b0c921914035516d908616a42d5835f03d600f28b5c0e302e605d463d88430b9904c6472813111a145a615c8202a2cf016c626886f22cb0aec1b04fbb80b6005c7dd4dfd80b619ec33e8dfca2c7223c8368382a2c320fc8afc5530aaa17428aec05b03f2287c37285532029456e2f38bc6a2b31a5c34d854d061d406602d9018a2af0ae40bd8434a2ab0af415d8362a2a7016c615876a901f20344074fbd80b6005c7de50dd80b60dfc38690dd0e11454671987fea29f05bc87a4e75833e39d28a6c8410e1a3a5c8a5c2e70465452602d864f0ca601aa8a3c3310032323c1d180b114d94516322862a9b331ca46cc51438ede1da41718290a283016c00a8013002e26ca89fc7690eda1af41708290885b016c216886c9ad3016c4578d68a27b084439386f69c930efc724513b8ae612cc2935139803a1484149513780b6147403586430282189a89ac3350666275a899c01b021144c63f28894a1eb065487a48218d2e208434a512f82e206d2896c73d0e1144ae318885aa253051c1fb5127850e1daa892c5ef1671448e88e8b44a24317ac59a511f917a40ba88ecb350bd62ce20f2c211042a079288dc1b30d35296e4968d82830b1834303818514b544663ea888ca22f066c0605115942e3092889c441063a0dc2888c30f0d25443e0d58696a21b01745a1510b80b61a240d88e71106144261128d6ea20f088c13950fd899243f2882c2310e11440e15c83f0a20319b443f81870bc51586653897510fe21ec30382d50ac235fa87fc4c909d643f638c8d34a1f72cc418e8b2ea1f3151c2944cf999f2216a6b5cd6b162543de5ba877516dd43d605c8150a1e71c6438a8b9ea1e32d0c59b8b3f186a2cd2877c05b00260242876c22506f543ae0bb8438a1d30eb4873c3f9039a08d2872c46b21c1438e3ef888ca1c31f8444750df85d21faa53cca7918a527b602d8015002e004c4f650dd833631ba86dc8a1111943663ef8bbea0db0b9c7adc05b1eb540fe3ba8bbf0f922f026a5c31d1a95012e19c804a806708f4019403590ee00d2794c6bb1e511fa602d816b00d51f9e3f3808d0fd1012e11e804a806721dc0194cd98e4a336262cc03918b100d619c80349ccf1e1c7334f23806e3c8a794c513207d39e61ca8e78954312c4550479b94aa3ca2283c79b0a0d3ad62be8eb49d871cec761455d812e157275dc6b91d7540a635e90289f371f647cd4e8f874a3a3a4bec32d12f9406e14e901a9df71ac477d4f8385be3e0a36ac6d520d93c260e98f089f4b071c7d248d98d6a236286bc05b002a004c00b89baa1ab016c00a8013002e27c279ac0b91e69434e02d8013002e00545464cfd80b633f27adc0151eb5434620a8870a19f110476750cd803207cc70750cb86662112864c0c5068d2b167a28ac4a18f0cb4232837a924f010c4938db6a18b006c0a84c918e923242016c4010059430e06683890689430607183b706bd42fe200885ca17b07e41d8835aa1770a94150824c9ed7073c11949d19ed6274285cc8b91e0d42de0e381fea16b0a3c3b550b381c60d82858ca0b10b9251e4e28946a15f16ac08750ad84420dea4eac9c1127e2752855c3b910a142a618a836ea14f1a940dc86c8a14b116c6b750a391da33be3e0887d05a22b42128c36f19de0942726c3151c9942867708cf301cd427e00d80e695d3374443e4ad18d421bd24d0c32513411de63bc8d8295931e244364ac58f7a201a02dcac900b62b1445d8ae90bd62b4284ec6350c6630e2550c4d31541426e3f7876aa13300640a850978c72217a84ac3af10a54216303885b0a164212849c73f109d424623b81cd07f1423e2d68844a11b1ef4223887ca1170e947164c558b5e3152844c1f306c1421e3e0887ca10b1dcc3b4508381d20d82840c5250c4930463a08c10a0ff0e0c12f837ca0fb053c1fb507b90820e941be50758eea41d436350798962137283bc14f0c5541d64e28a0d10b541c625884d8a0df0e1c501506d896225ca831c9a720c3252c629505d8b3a3b7453550599cba08ca440c4470f7a220282ac5a91f41412e096812b0162043a823c0e30b99410e3658839068d40fe3c884d10ed215ec25e5035889e40d40b58c26a06b0e741ae502f861620b27dfc7411f7d40b62148c2a8bc320ec2f05023982a408a51bc37f146e0df2815c1791ac6006c0745029851e1dba80ac35f06b605dc80a501d864e0d6c80cc417083201aa80bc3290d660d7c1ad86e30dca05dc2a99015857a) (ReplayFast.packedGroup 6 0x27ec22c801514222f0485d8bc50e762dac68c8b39072e369457f862f117a39062c68e849a3330345a98b8106ee115c2d585a913f6116400a838514222f0485d8bc51086343c7d88c7b07f6384c23e85bf10be162c317869c9a1f30345a983850b5616a44fd8843038a08841af8b1d01c60e6457f4377981a2d4c1c285ab0b5227ec4218376942343645e390bb178a1cec5b585a717722b3c5458a491a32257c4248a111701257e4fb89f51986329c8338d0f12be1eec333887a92bf1114201895f11da401a687c9f5194e419c4fb8cc3080621fc2b3866911da307484e900694231fcc86c8bc721762f142d38bb90e762dac2d585a913f62b3c5458a49108620fc1c28c0d16a639041bd8fb10876116422b80150ab245b459c8401062e00d40d98a1107ae09e40eb81d903da460c5dd812d0eea030c42e8d0f069128464ad8961142e2844833887f0806217c33486330c6a30ea8c1c1ed04d22eec86e805d177945b6421837b06fe16ac7d887f321b22f1c85d8bc5108e16a44fd883f01c60d7c8b681f3177601745de875b21b939066068b53070a43645e3873b16d616ac2d489fb108607141108b1d006a0e647208b3886ef0dec1be8221163a0e541cc8b3915fe038c1bb4c0d870a16ac2d489fb10860e2c1c8838f16722bfc58e80e3181943665c085ab0b5227ec8c7845d08be005445490d92305463e5c085ab0b5227ec4549183112215f433c8015230f1f845df5185851600528c1c88d111e067c33b845d002942ee5c08ad5177d3b1645a8d169cc3210c0f7842b06c139061af80e315fd37263f2888e9a5308bc11087588e7720fc8c189f713ea330c6538e4117761cec7308bc721760fec694843b07be21f47ec87b3178a21743b9876b177d34a68c189f5194e39045dd873b1cc242ec2d585a913f6210c694816d230e0fe2694d18313ee24fc4fa8ca71c822eec39d8e6121760fec2d38cc31a5216ac2d489fb108646141fc8fd902a63b145e28195031a217c317918f03b207140f98383167237245a9518f907e31e48c5c695104a1a5a8c2c83f231542ee2d585a913f6169c421883f217646141f8918b838e0a0c75f5185a30e0fdc0cb8152a1772f1c2d585a913f6210c0329185087621fc32f9149230e0fdc0cb8169217600542288b80a30b16ac2d489fb1086462a85dc58d0d2939862d585a913f6210c730918f23153a8e42180e506c139868c783fb1c822eec39d8e61230627dc66185ab0b5227ec2d38843107e3a8c20f817b02da05cc5e283f910ba071c3b986e3114a223c40a869c9d4727ec3d491969cc316ac2d489fb0b4e210c41f806700d2141c75f8bbd03b207140e381f3230a466459c83fb1b962d4c23283831d460fe239dce411776460c4fb8cc30b5616a44fd85a710861cec7308bc521761dcc42e83fb233646443c88bbea3231eb41479190a3370194141919987e20fdc2348152a177210c2d385ab0b5227ec7208bbb17821cec85d883f0dce13548cbcbbf051e1dac81487df0a4d464e209841100d5462e8c383f0a17707640e281c703da07cc58e8b390e6e2e0422a83f107f20fec20981531b9606541c18b529cc31cec7208e6117753fbe20f841d00d5398644d865110e221b420f8cd28e771cec5df4d198e6a2e5239dcbc70b4e2ee45e08e411776460c4fa8ca713fa23544fb8cc31a5216ac2d489fb159e2a2c5248843107e0a3c68c843b10fa159c43f87b30f6a1ef43348c750ed62ef44768773195a1e3c3c88155178a44ec42e885b0e2218cc10382230e76360c85d8b1c9a3327ec14783f107f234641fd816d02a632b40458089032a40a43f78faf1c1a1b9c3708b5303b207cc3898dcb167139068c189f5194e27dc66186c1231639847f78bc123260fec5c084151c822f128cac83f18ea1dac62082bd0a921ec28c9cbc10b4e2f1c2d585a913f6210c41f83f707e2065c21d815310fa019c03287b30f6a2efc5de8c750ed644ec3d887111d762b5411784769fdf39845e385a71772462c8c189f5194e27f44e789f7198616ac421883f1fb22f1485183fb1c320fdc1f8819708763fbc43e887f0f66197c5df883f10421daa851cacf1516292442e885f177e1dcc3c0877f0c6a1dac6c187b30f8e21f443d8bbd0316199c38b90a29e37030c2e94e61a316210c7308bc51e362e02730d18b230627dc66185ab0b5227ec2d388431cc22f043ba885d07f646461f8918f88aa2e0281fc4bf0ba53986421918f0faa1f5c81f801510ba11a4730518f907e2efc3b5878b18ea149c2ba918d914a22328c5c5ab0b52461c4fd43cd86b60f341b04fd991623f628c1d18323131c4c8c28bbd107e1cec38685a91e021c2239dd185177a16ac2d489fb04462c7439d8b94a30f0a3c5df51858e462e528c1cd2910913fce41f87e3112a15e438848ef8cee23ba694cd2916a60e2c7f98b389a530e142d585a913f6210c6948b39072a2c745c082212303113c1bd4d29870a16ac2d489fb108634a41bd844f170134a61c281c51a522e027f9c38507222e0457f840f1fe535fe43e85671afd45fe50b895b1c5545f614183f0a2f71f2c3e68012a2f345e435d86bd136d45e63b4876f05c61f2c7de5177a2ee2c843928bd6a2ef1c5c3988b22a05b2f7c3988b2a80b7016c8164ff980b63fe280ac05b2029407602d901c9fb3016c7ec4fd780b6))))) (q (q (q (ReplayFast.packedGroup 6 0x497645f8692a4a3221c928525b85d20b843b55259965a2ff45a48395165a2fac5fe8c2f16c548865f9887f2442286281dcca720762fca92bc8bd10614956653887f22b7456c5db5251803a136c26b86b30dba019c2a2925124a7067c0cb8628a4a3006400a8cfd02a20b84315884303ad493e236846b002949362e6923f82d60542443d23f110e022c00c8cd702a205ac7d34d25862e3492925c711039e211291fc01d24361acc36e923f0a2a404a924cbaf17de491e2f38bbea48b2ec42ca8bc0a47f221c338923ea48742ec920c39d06b548fe045801d003248f6314922382a2019c26b4c618cf618a2443c333110e169c6309222a4433794910523997e621fc50c8de517b248be6fc86cb1682078459252238ce2488a916ced1109148961d98c7aa44748b444352218d962f62443c671110e488400e84d70a9648944098692a44319c400e84332441221e199922f0b4e3184199922f0b4e48dc66b83e110e6221c25f92390cbe15d4814871324462fc2508c3b91421488e6fc8e9117da2fcc911903aa4770ee41ad5239a45e48b62d3801d245a189291bc6b9108948be90d8671245d48d62758b9ca4672f942758b9ea46308e40eb4df99bf22f62911ca191bca488a917c6dd0d66221c199801d09ae48942a290290c521f9c1f686ff03ad48b628a84d8a45719c431252298442075a90ec35b06c20edc074521b803a136a443c333243a1acc570921d0cf6221c67f801d09ae152c90d888c910f19ec4439224a44f0c5461752258dba1acc199801d09ae15142a586290afe0fb427b870103ad488e3638bd8a43b19ec00e921d2443189490fc5a709b5487622a85231711486e17491bf0d2a1a4c0c88887002a1f9c29190289f273e4c3da88d9137548661c2838b06fe2af2519c08714663eea90bc8010ffe217442d858502ca0a844d752158a6e26ba909c14702ee0fda6f8cdf113714846035851d1d6d44a680c9128a41f066c0ca83f8a41b0b9423b520b832a02e4087520997d218c45e5520780ce01a421b5205825a395404c5203917a446a840c33507f110fe2d69080887b10f421f8c1ca40307e41d883629ec70ca41998b4908022dea500c8b51ec628028e0c0152381143e45e850ea3ff152c2a8869c8f43115c24c442b88561e8443751fd8b4e335c6fa862a9e7f2ff41c583fb174a1cd442489f7127e3cfc1a251fb8c8e169c7c4886d0f1e334c0b6817719ae18ac6fa85d0a3f320c441582d705561d2c18651f795ea17bc5a951f58e964572191c323122547ce3ec8894a3e32114194832b008147be420835ea3971ab411191caa3db1ab438387110e8208ca8f5c1ed18ed47a60fa8362a3cf1ab43a087089ddb04cc77651e582060f3a8f1c03f0705478620090bf14120f628efc32f010547761d38380a3b7012413651d988d611b400b51d78b9e2ab407351d5820a0e02510c7cf1441474e00b89e6a3a317d42f88afaa39f0eac04c8124a38746fc8e151cda0da1c32608c6ad1821472e3a0870ca393113c1f951c7861e1a728e2c2db1061470e0cf857d05d24706009801713d146fe2be819f05d200528dec45919fa0c941ce845721de0dfa8ddc7dd0fb643ba8dcc7d10fa643ba8dbc91711c946d63e788a7112546ce2929142a3630c941cf8e2c93f7005c009801513f546be1bb85cca1db0c941cf90eca35b01ac26a85caa357019c0b891a9861e1a528d3c6b90d6e00f28d2c2b30139468e2b684f4a34345242e6519f83e60d7a8cec0990255466e2328894a26f19d489b5199877a465e0d98126a3230cac19489e8a31f0b6404e5189877e124c24a830502ea01aa8c1c76d0ed20754148516d874e3372892c22906fd4366413881b057d42ee211842100d5427684e8626a147169c6bd909d8c4a051c28e806a91a725344c586a711a53c0641f877114463e0a736c41d1cd934661d6885287232be41c88b4c936b1a744da86929a1f3ec4110803e8e7735e439d886f10da19646264c0d915e3b9a508c1eb06b51e7e438886d0e771e7c62646ef8e123c0438645c5870a16fe45d88508a1b07cc37343778b4e2ee439d8b6b21762f1486c8bc71a321434606837717022d4c21d912522da343c59c450d9a3227d465389fd139e27dc6618a11178243645e390bb178a1cec5b588470b5616a44fd85a71772210c41f8b810dde07340e2850d08822d4c1108b1d00962ce41ce835b1d920fec21090a31d7e2eea286c5ab0b5227ec2d38bb90e762dac85d8bc521b22f1c68c89f5194e2e0437781c5040e30b45088bc1108621fc8b68ecf0cbe2ce45a988bd073a0d6c1af85bf0b8a1432377cd1913ea30b465389f7142243645e3873b16d62b3c54588430b2642748928b53063a11040c4836b1426269c3778d7ea24b34644fa8ca714222f0486c8bc721762f142d38bb90e762dac42385ab0b5227ec42191250876115c22c887f002a197c2c688bd22da2ce41ce911b1f6145b64fb8cc308020c5c7e78da4a24b27dc6618bc706f635bc1ce8b1d1672100418b8da500963f3a84ecbc7108e21f4612843b16a60dec6b7839d163a012c59c4d199a3246244244d19981a2d4c5c0837708ae16ac2d489fb08b2005421d838514222f0486c8bc7108634645028ca710fe197c45e858d0d261a6c2e281b308fa2bfc1ae8397224934666068b5317020ddc22b85ab0b52) (q (ReplayFast.packedGroup 6 0x2a5423d91c30da21b7421f92510a3a404a971d01906c1470e97892e3152a4bac979847b07221c4c93792810cbe169c21d902525d218ac3d9857d23860fb400b876f13ca1a7c35a90d7110628646d68d2f13f54bc654a92eb08f6222c97852f3952a11ec17492f1a04a4ba2977cbc725db17bc58752eba5c6169c8128624a5c72a5423d83910866494c83b925125c64ba42be801709b54ba63b4876d107e0fb431552e385d2305404252518c4a18a441f83ed0edd2a5654a925109a60e44937847b0da2496c89f8eb500262794971847508f2138c973c01314654b8e928926f25bb19cc89f4dbb8e9236ea928c47b152a1b4492d839124a2067c75a801720454a3600992e11f75494623d8a950da20e4421f90229d0f16bc7438012a41b065c04185af0c4d408e96b928d09ad2a56811839108f62a5493785a7241a004c94a8cd6a41b0e4423d8a9524de169c812862b02a2019c0329071228544fe2d392950c4d408e23d82e92046483283ccbdd17fa2fec9288be6952b10cc929920d152a4a143128eb50afa41e4034913e952b10cc54a80170c56137441f928d80d2450a906c2e91d9a44fa23dc391241a11ec94684d323fa053c4f3528d8722483423d86d125ae41dc4f385ad25194abe62a92ad0c494a06009857520ed49564f390778b5e41da91cc9eb1bef37dc4f9447ba55e4a7c23d4f3b97fa4a9c4244dc597c61ed45f64cf3a1760cac6e2447ba4723cec90686dd07224a0423d87490e9a48b49578479011a37d493b83b525ca11fc679522da5262fca749c31723c1231e91692b688f748e4940920d072210ec96e865f08f61c4c5a08bf310fe28646748bef2546212223dc391241a3cec91c928125ba4abc23c808d1bea0b9417492e31d2649dc16d82e50dba1d641d888c725ca012485d84d1010a0cac06a847a9d2748e4957928108f202346fa839124ee3cec90686dd08761c4c74992e5070a4952972c363247e18aa971c6d125321c4296ed2af08f249dc3689220a5033cec2718f3b08ae4abc1c8928125b94b863388017002627ec2f389f2a5bf1fb486952dd9e760e4496e88430b5a16bc4f589f3007e00f41bf85f5074e26f296ed20d0da20e4491052dba4f238f296cd2c1176d3d662418f58a5af151425684d6a56f2ddc5fe8035168948e679d920d0722117436892b724714b4685d8360a4734abc910867b24fd3cee957920d0da20e4491c847108ea023493b8df525a221cc315816d1e76054296aced310914b4e5bb8b45062e0f62968d2af247211d41c8927705b60b8490686dd258a134c26a80850b9a4b3e06e80db08620afc03552cd96f22ffc01a8b46a5972ebc96092c7259317945ce52c796d600d459c52c5975e4b0e5ce85e5177d4b065d285e5178d4afe9418beea4ab197c5f7884924aa27d291cd20d0da20e4491c85a70ce6488291cc67324714af65b592bb96ce4ae62f68af6a56f16b495ac5af13cd4ace5b592b18bde2bda957c08b1bea494a949cb41006a2dca91cc39124724a4c2d685af24ee020c23752938c4e18940cb8df5247b02342375239a41a1b441c8846d244216b42d792ad2479488642286270c4a02f4956520d872248e42d3926f252647f40a792ad0c4a483422892aea41b48e42d39293072247f40a792ad0c4a197c1f0814707da49bc21d84bf25624acc23b8243241a0b6c04284ab099e12c403582bf0e2207643899220a567119c94391d2a5631184957c67123a54ab66fa84ad010d4aae91f8f42a5530c941af529b8b4e4a6a953cb6307162d2269ac4eb1a694a961ce8a6ca5470e2c5ad52a1917224a294fc5a70b9a48fc8fe529da47e3bfa94dd2950c514a6625584f4a52f02e40845295a47e1732949d23923fa065c948d23f1f4d4a3e10082be80571d1c0155239a47210cc26d85ad09624a36315928b87d62112944cc0717194a0e5bf92798bce17c45ca5239872249e491c5273864a353a91cc43324a64a0c23c84752472486c219862b108616b42d7803d007e49cc1bf528388664a1c54a9282a50f19ec31292858b5a16bc043528398c249fa54ac01700262a5426e52818ce249fe00b801313cd49f64598830a4f73eac4395279811210cc1c89277247218aa939c48324e548fe059923ea4ef16b42d78084a4eb2144939c4810d3949a6748885ca4a301745fa524d976a179c5e2523989b6137c00d8a94a437152c26f4e9385b60ba485d847f180b152c418488780ce01a421a4391910e486c9378015249a30149288390980b1acc36e926887234934443921b24de005423391fd07c221cc2d38df50c4a197c199845105b60ba421d84bf072248dc6028df90e2648e43a78e9317e149c66f286c69d273a445f9887f143237943638b84980b48dc00e8c0519ca28443aa41ef83de0afa672c8310a961362602c84b1d250e46926921b0b4e221c6fa86250cbe49bc00a846108ce114421d871317de0e44823871317de197c5f9887f143230246748c0510910e465f98ce507214936443921b24de493400a526f833e065c6bd52219bf24882936cba524d717ac5e3524da49a494635e925aa49b022490d85a7003249348fe521b910e0074928921b0d661b749348015029a067c3148df50a3a135a934c33305ca499e14481d6a4cb119c2348014a4c73a445f85261978617a458543918722212292fc05d17d9) (ReplayFast.packedGroup 6 0x40c8ed53aba45619d49bd86269adf42ec21083250a8a1dbc8a181cd1add4ea67be832f066226cc01a89d6a457148c9155399a60246141579398a6031dac83693010fdd003e33a800ea73f13744438431273e369c2d384d6a73f10c419288871e3a137436e86d109ae1d642d3930526ae05dc06e8523086a0abc9c0909aa4c30f5c0c1813c879301241e4826ca447210c1c18f5b273e00fa151c80705461ffa78ed2231e3a169c2d793a8a3a34984723d1d11c8d3f061ed8fc107b14ea626b92d700ce152c9b852dd89d61be278ed2230cfa189c78e854525ba063404591a8a5bb19f41c88a42a4474b749115377802605149bb806aa74f1f2444953a5a6b2173254ccd9306620e9454c4e7b82da39ea9d1c3c702454e86275913ca44719cc9d085af24464b5c31453a18ce64b5c312539f908608ac1c1539d90863af493b4f9d82ee3e729cdc065028a4e660428290a72f06b40925395a5ae408c9c58014a51b19ec946521f863a2d7a90dd0d31d762a32123c247109145fe058803c9d533aa45b94eb596b62dcc8bf8ea889bb3ad490f883f0b4e16bc2c884dd243610cc03380690ed21dbc8a1939126e319d49b8539387620d7a9c8c151230a15f4314538fa70e4e3659c85ef15e54d669c5851d26c61dac1409358a7171da4171876ea7134d642e6538787160e5c57a537396de30945ab521f9d6a487c9b98750a70b4e0c3da8b5d1d4a2dd29c1cb711d4a2d626f8c01313da435c00a8df123814e061408085043e075a9bfc01313da435c00a89b9003e1dd48b8537d83d2075a9bdc0890fde3d829bcc0890fdd4dde3f082810ed5477e19891dea6eb1dd485f537393921ad49b9902509b24be43b4914500ce1f740cc91c29ebb47cc35a89c91eba19f44428f9b0ed60b7c86953738d6a27242c884dd086601a43b78fe3230a450a9b8c6290d2a06340a8409181224a5e112837b07060eac94b536f83ea0d6a9b6c5eb17494dae5ab805d16b94a7602e8b8a989f4a7462753698aee37d29aac2af06c1487e90f9354a6cf40947f1536588020f6a617c441185d4d8e35e91850ed54d569379354a6c31af4142876ea6ab4d5499b854509b64d7e9ab85cc9ec305040a58f6100d54d760ca814b0706073404151e587060dec8f2803ca6ab4d5475a535b98be3f1a9acc06b0522036c04253578c4a4d343155355a04a1d5c3e38da89ec33d8404150fba47e0d826ffcdff21f53ad690f8eb4a6a70df41bd803d045643ba9a8c44116a14d3e8fe8f43269b066491f4eb5a5f23ad494e84daa6972bfc99fc5eb15f54a763388df50cea4a74315531b84620e0a048c01301223d6c1c14ec79d8e2122538cb7908822d82057c12d14e202bc09452fd8c521a540c6929aa5f3409426c85510c494a2e0f08b46a4a30c0c41851c38026054275ac63d0b21313e312913f011637d21c8c71308760e442a88eb526364bf42d684ad095612c497c925123861b743a4873f1b1e4a2c3f39319189e005c23b84110ce218b42bf83ed0b020afc176933f17e54d265cf8bc10bda2c2299fcdc510fa286c4c2880717d9313e317843b267e0fec1f0841d0c5a197c5f88c4f10bd4d1e1da835ca67b19c42bf528b8b5a4cf49455345802a279a9a1c33313cd4cd61939334a6831d2426c533f85c20b6c15f531b9d6a4bf498d92f9896212b42d6876f24b630541f6862d033e4be299ec4670cf6005a945d28b0c594cee5ab838b16794ce6143876ea66f1d2c26c5251833e494292ccb6316920c5492c533586660802999cbc5168e2d847268b0c9c8b391461752e3864e4b8a998c28313cd4cbe92d8287265b1dac3b7932b8a461fba974cc43083a3e2275ac39123861b44974925b25fa007423d8eb5033e005a994d2c7178d4c9e30987690afa1fba992c63d1ac54c8e5bb8da516894c860098ab10bd227ca98fc35b06c60cac07453178da227243a08c4b0fb24a647b5871088f716b423d5313908a3a84195808288f7006c292847aa5d3470c36e83910aa24ba40cf92fd09a64c5c98d87490e9a19c43218683002e01ac17082db057e4c4c67b90bb08e1356e4578d5aa63b2cb45a48d81161d4c6e8e192fd09a6492298cc64300d54c5e33992e8a62b4bfc95b85e7258e456a946c08525194ba61c892fd003616b49745313a5fe4b6496385e516ce00d459a53118bca2cd2987cbb3178617945d0530d96d22d9c2f28b6aa6172ed4984cba30bca2f12983c17902f60d8297ec3910c7a4bf2975c08b25d54c161cf92a8a60742ec90052fda3861b7436892fd0721120e24084830d35490e1929242a603075c04252ff96d22edc01a8b36a5fb1544809511b9152446a930d26117654bee1d092a8a5f315f400b52a5864a4a9297bc4011665470e1c8863d23854bd685d835ca38b0ba48e252f384521c42978c8b902294bae0468478a5d312b423d526f8aa21362928c08b032e37d431651c387223f2e2a884de9b770c744bb4c4f9f962fca23dc47b0c592a5634d848110a111ee0b7819702a10e461c8847b152a470c368925b1b76134c2d3926f25d24944940808713ca4b9c3a4873f0fde313a974c5a724a2222c627cc4f0ed549462d38d7b07d634b26ddd251033e2a5423d91c30da2496c94092eb07224b5c974857d002e27946dd92e6a5d7470c3688a9508f6494444592e90ed618741f48d2ca4a3))) (q (ReplayFast.packedGroup 6 0x1ac070932917223df495d529f801e250c91685a7001e1cfc3a486d123224b946eb929ea5370c3c045856f25354a7e2d38fe3253d375e9c58a571bad4b96368922d0b4e4e7c6fa808b0aea15ac2e6904701ca06d434a522d801e1cfc3a486dd0da246448098d6327224b5c6b1874d0e921b74972894324594b96033874d0e92221c9168f8120460d842d79356a557169c9af525d8ec62112910c5a7204a13642a8935ea3e30c941d192a9108a072c536519187223a64007502386c20d6c1dd80e89f03210c3158fe31b393a664508e989ec3137442f4f3f8766474278ecf6116d1137697b8b64801f4c940074281820a43ba007c28117de0a04007886d116a4a0c2d391fd269e18946fa808b25550a0614084dd0e821cf478e800f0da221cc43688b51f0213546268f3f16ca3df601a8b329e7f169c5bd8bf916920c5c79f8b631efa21127c0c9c925ae135c811939500ce152c00c93708503137478e800f10e61b7436883910e263e043a5939109aa32cc5c6926d050245ee5b385eb16d50a062d3887319664eac626917b05022e1a8bdd289109221144fa93b1194e189c32f8eaa8503169c52b828110920f4c1c28f4301c2035c6a5806b26f64e02140ccb3189a295c11e83fb13ee27f44fa893f139e329c891865f0c4e3eac0b691c3276e02840358281070a0a648a987b3170229fc5be8b331a5e23046f751239eda21ea7c0c86d10e61b74368875910263a7c3b592d7055e3afc0bb8f429ec3179c5b54f4b9052126270ec65f0d2d0f4e9a5859907a5352e7ad90ef07011bf61d091d0801f1bf40078d4a985f4b941c2884913ea329c757865f0c5230bc87d4d4ba53e4922679c38b168130be1949220958330945ad49ed96ea00d45a140b9817200f237ec00f011637d437e808b1bea135c2a58675145a18a237ec5a71fc50f360ce81950c510f267c08bb682334e1443d400f9e3a137436e86d10722003c39e874b0232169c26a8a5713da0f241e68c2f0ed64d8c37e8d7b117a2b02617c7cd22f62af400a90d7228247047de8c2f13d50f361e484dd0da204641e6800e93db1374368811909aa3c74007874b0dba0e441e485a714ae0f3445e924313da1dac9b186fd1af62b069c48115055e0c24344849693db1ecc3e6917b002a45048e089ed1f7a2ae44f58317072a10040258f4b1c390f362d38a57079a4d8c2e693591367004c463d2e713c91bf69cd8ebf0502470a1e6c7cd21a90f2626e811909aa003c0b3c6751af63d840c68813102a1a6208cc4dd001e1b4496b84d720461da43b78e9f0a961f2c7b19184801f3c7426e86dd0da2059c08c83c91392448c2d384d5001e2114389874113920c3c1e685a71366231c95b89f51da2329c61686fd274a434a37ec7dd0dfa2af48a08d4b238126ce6798ea1232247c490d89b313d626dc4f787b3071e2b046124a3394662792007c71309ba1b4436e8f1d02ce04641e487411392448c26a830f079a2724187800e879b169c1e688c713ea329c92e92918cbe4eba1e6d3990799448e96b84d7272a152c00788bf1ec719d4314818d0d310f2678e811902ce137436e86d107221c4c3ac939109aa169c1e493b9252235ec42291230b4e211432f8a57277e0cdc9b180150f660b749d6806b03624ea424880c301c20e147b193b597422f0c2f68b0a9ec70c4c65493b51ec62ffa9dfcea113ca021451943c9a772169c91588452732448c2d3833721aa074c0e7936305ba0afc1e4806b277703848d053b98b4e4eaa52bc52314ad4eb6140935d85f60afa617c31d071e30ba694d1852601046678e84dd0dba1b441c8935d272204642d384d50eb248ac9d593ad27720cbc694918503ad4ee601e803f14c54d7678e84dd0da20e443a0935d0b4e369c6b7535d93924b5c81193950ede0cbc706935d033a18a2529c52314a54ede1128381017200f41978ebd26c54dee19780849edb3db45c551dfa6f648fa08ccf1d117e13743688391276e27249dc85a709aa211418791df02314ee64e484d720464e542a58e0d0cea063c34c53b79e3a22fc26e86d107224e442d384d524564eac1878118a7534e2c310817d00d60a0417c82be8233173434e912f0242035c08c83811a5200fa54cc325073e0d6a0b3cf1d09ba1b443898a992752059c3a089c92772169c26a90bb061e231c95b89f5194e4eec6bd865f276e17329dec2b5086d4eee4e4816d086e0abc3b587dd001e470a9dcc4d7272a152c0074167a7522a6478e84dd0da21c4c9c884d502cd4ede6ff83fb018605dc21b82af0ed61ecc9da887b254d4ed665482471691485e01b86f882cf42ec2d393ab108a059c891c0b50b99059e9d88d7b0cbe169c91585b307f617fc19b93630f66448c5308ae716ee2e845fd8bfd17ea2d7c43d84411aee285c50d8cc312b62614201921725a614fc0b351239bfe0fec2e680c31812448c1c58246a7673f6c4d75391a5ae135c81187690ede4e2c03380192722022c3f753b182da36729d7ceaf17214e66194832b26264e629d4c431110e137436884d7273f169c570832906564c4c0439399810a435254ccf1d09ba1b441c8939f15321d049cc90bb064a0e742a2837b0dfe1da29ccd20709ae169c6b7d3a910892a669cf8f1d09ba1b7436883910eb235bc90384d70b4e48ac9d593ad27320cbc54c53ad874a004c1128e8f05fe) (q (ReplayFast.packedGroup 6 0x19cc519c65f243a18841f98335226a27ac00f89e907023e4a3a9c6dd0da202449ca8a2b1ade0d5c1c887130ea6301c5198f4f86660a3c72e81d6946719cc32f8f4f0c420fcc1fa8335051a020c5194f4fa0ee3f8c3b4917913d6275c4f487b327091d4e3688091272a28ac6b7835707221c4c603875318be151431092d70866197c7a78f99866a0cb41f189eb13d23b448ef876a9e9f317c31083f9050e3ace7a7806a98bf18ac1f3876e8ea728ac3688a571ade1f2433e87530ed64d8c0428f091a59301e4de875888670ccc2194817833a03023a9c67d066a053c0c0928081234e544de8a2b1ade0d5c1c884bf18aa1894313909d24321514291814d050e3acc3a9933701220fc4199913513d602144dd801f0702205a048c287029a315463184110572024498086bd232102460a6900b002a3eec86b8091003e301c40bd37f18be304a3a9ceb306ae4e546b78a2b213a0a1c313814d0c4a148c4de8391097e1c4c3a98f9907e2348c99a8817057d3e6662a8c6308220ae47cc86bd1d963af400a4f9993d6275c4dc89bb136e4b540f0935a9d674e546b78a2b213a0a1c62a83910da21b74759939b07e20ccc7cc539b8c4a148c313814d213a0a1c3b5906d18aa318c9c0937d118d3ace6b793951456427414386d10ed61b743128523137a4e6c15f881705ba1fbc7598310a7374e546b78a2b0c4a148c313814d213a0a1c368876b20da1b7462a8c6308224ad44f8421f843e0baa9ccc8bd24ae1ecc6548385093206cc1e952518fae229c928539597de4e4682d8bbea4ab18943138545028e01aa7aecf4724a90e0601e803f070a0e2c1c089ee937b35bc1c889bd13923d947ae8333051e005498bc14d07f148665158d6f213a10744394f5d937a3d7498b8d6f1eca1ad44e48a2b06ae1c4c26d902509b24be48a290771fc61da43b7865f13d6275c01f803d13d21ecc1f7921919514e2619a8844a70b0e546544f5d93920e4427a8f5ca62f26f45158d6f262e0ccc6965317945626f46b78f650d6a363c98b87410e7a0d5c38993850cbe34b419a89eb003e27a47688f939f2632a29c2cd6f18aa3e629bdcbef17b22d045928b5b03c2372a9b8c387008603e412849bd945635bc4de91fd029e4d644f3535f8af215f438853598d72432a4dec9bd09b54d3e19991fb8d72499c1168014937b28ac6b786d1137a47ec8fe52b58506075a8fdc14f268621124decd6f14561b4439e92d720ee3f8c31291fb256900be4de802f13e54ad6422928d866639628fdc84506664a32515c5a709b6169c2d78d6f25ae28ac8148020945728ac53d883f1456169c36e90130a9601a4033932509ee4b5c3a48d6f06ae0e4495a8e990fce169c421883f23f64cf400a9267051239741fc84390c3e22ec34c934b83664d165d79331977e17a458353258e7e136a96fc25b05d54a2e9458b2a9cb30214043808325bd347645e8692945716bc2d38a2b004327cc01089e49457169c96b8d6f20524922219c28f07f10d5e6b78391064e10cc1ab85510b9245bc80c8e5925c50d5e6b784330b4e0c9c77f80dd06ae23644224357886628ac77f80dd01ca0e4474c85a7208e35bc9928d1d204a136497c8fe300d2152c338835723221d3c45b81ff1c9e26d21abc0491a3a0c9c3899029002a0a241f883fb081e0d641ab89b5116e21143aa8bf124c607441368bed05da2fcc6e28e36a64b0c9c973c6d110894ab6193840f2449477e3d98ca8945710cc2d385cd01ba411c6b7839123be4b9c81292f91fc628ac33892aca5cf169c2e691df01ba411c97390250eae012497c8fe30ce23e6419381eb002a0a2410f830107e20d5c13652e78ea2477e06e80e5064e135480c806b23be0fc2219cd630866136a956c3270d72005414483f90c3e21128fdc14d0cea18a274fcbad0bce2ef2477d05f175510ce6b7839108661b4436e88ef0e921cfc72790771d3248b45c4490da4ee0a4a477c6dd1ade0e4421990771a3a0c9c74f84d700ce152c48688ef0dba3d4c45f86d11ade41dc3498f630ce24a648fd92ad1089499e9338014a55b486c9ce92dea3f74e2c86a48efa0ee19cc477862923e644c40a693449d3f35bc1c8843323f641dc36e84d700ce24342a580690da23a7c924529f9736420e2f58bbc9d3f484474f938b0f963d8c86a490d864e103c4869082a4431f2490851fb9ade3474368839108661d6426b8d650a9647ec910522da052021c90e5221917e1a4c3389249243b1da49c587eea3f735bc26b8067072210cc83b87590dba0c9c90e86d10ce618a41f3876f2491477e143933088670c9c2a2843320321b741f88dd525c6053c3f4828705064ab26b7cd6f001e48828c8c085010e020c6f8517f80ba2dba81dc23106f528de8bf8a369adf003c26d443197e22fb4934903b1409003e00784311ade22b48fd4d6f8862003c6b18a7b915a21b2218d22d0c7a48b426a85a7001e1d3439f87490dba1b448c8929f0862313c2d38d6f0b9a169c52b91df1af6197c061830f11764eac34e81b1036601ac073801326b24eb43d983fb1bfe4ca453d887b143225049738035068a2c541c38b4aa5cf2cd4972c5ed15e510c694f922d09aa003c3a6873f0e921b74368919108622e447be8b72a577169c9ab91fd1bea022c91f44318b4e35bc52b84310b9a2b8405a833703a61dac3f782dd057e) (ReplayFast.packedGroup 6 0x43ea12dc091095a16b400d825b04be18ac7f1927a904f2d446c38afc84bf19cc12f42958ce2471a12fc3910122096c2d684ad09620d5c315801b1d4e097c0338c4f09bd097e00e801b095a16b43158ea700ca0a540b480671fc63eac32f84b10e261b74413825f0e82278c5f98fe32526369c6178bee93c718ac9ab8bf301324a4c6d38bef1d52482c50c939719d23b1a12fc7e70eb219c400b830f04be22fc34e425f85fe124412f82ea904f134c00e801b095a16b43158ea700ca0a540b48fe31f5619c400b92bf0e961cf418184970922204c175823706e64b9a17ecb3703c22c6a12dc673012212b425883570b5a18ac7f1825b05fa209c924492ba0320fc2413c4cf104e464c5c44827828e133c03588270eb60e44389892b17e62fbc32f8671002e089c13f82f905d60fc43d9832d19520c9c944492b860a19c400b875304ce395c24948278dba134c268806b17de2e2441384110ea5209e00e92e08ea709fc9ae42fd84b61d4404884ad09620d5c12d87e70b5a18ac0a38fe3072213443ac867100d6005c17c87531255096e04884ad09620d5c2d68fe30c56096c17e83e510890bf617e87450e7a209c4098147096212ac00e839113c60c9c1f88a5700d20a4c16f871094af295c03549e393c63012603c5ef15f1301600e820100d60afc52bc27f0ce2005a17ec14705fa2e244f191929457089417542fd904e204c1c882fd0ce2005c49589e300d5271e9518b40925709fc96f82be85fb0bf43ab454b83c22ca217ec6dd09a219c4035801704fe436212dc091095a12c41ab85ad0c56051c7f184ab0722096c3a282fd064e24ac80c8417081e152c52b89c693d32d341c78b16938f005c18689d6925712c41f8892b05ae271a495c01d13d20a4a17ec25b012216b42568fe30e2618ac0a384b106ae24ac3a2839105fa0fec25885ad1b1e4dea17ec01d040212c425582fd00d6152c6c78a2b14af1f4c41882d90e2128ae00e801704664d7a17ec4b113d20bf44e382be93d3005c4eb82ab07e20cb47b5935e84b7024425685ad0c563f8c25883571256051c12d832707221d5c33880170602271c1f8901913c72fbc267809e93af15bc2be883084b7024425685ad0c563f8c495865f0ce2005c04884ad09620d5c2d6862b028e0e4438987570602096c4e383f117de2fcc5c493990a96464a4e3c27f05c63014035425b8eae0c0438983e5065a0fbc5f9825b057e01ac2a588310f662fbc65493992511096e389825b04ce0bac24987b317de4a24654492b828e16b436e84d100d619c400b827f05fa0afc3a9c3e525cd0d5e2d68fe314ae4e2c00b4091812228ac6b7875312560d5c3128627255e49546318df507ce48dc15c808d25f21b443a689c686af024453d83568863278c43d43579ade24ac51587531e8e18ac1f281471fc602441ab8f5d246e10c433d8015137a4b9c42281cb03a213643aa806908723d2417f83bf23b526f644f8e06886335bc515892b0ea63d1c31583e507f63d7491b865f137a4b9c21849bd8ea635bc1ab8a2b012224ac7a3862b028e41dc3a4934109b601a44de8438938f363c91849bd91723b844ddc0e70b9924ae3a98a2b1ade0e4449592af24aa0ccc8be492b9e8e3f8c7ae833307e20a2433880148ea702445158d6f072224ac3a98c550c4a189c84e921918c605341f382b91376497444a49bb8a8a4d042918d6f13761af48fd8d28937715149a08523010a26f43b586d113ad1d4e0488a7b072235bc96a87531256024474c83911ade4b5451589bb138e41dc62f89d78d6a46424e3d02513770e446b792d5012228ac368873f14ae426c6964753925602445158d6f0e92409431583e70eda1f243a9492b812228ac6b783911ca224ac43989bb18aa189484e8085010e0a1c6918e99137b1fbc39f902493770e440488e9912560e446b78e51145626ec81290770c56464435a8de70edd26ee49583911ade39440488a2b0da21cfc3a68a571bae4b5c2a2862107e60fd419a8287051a020c035809d21aa3bfc45d8f9c92570e446b78e5101221d4c44f8c488ea702443a48d6f204a41dc4dc874f136e1d0c4dd84bf06ae275c0f08fc7138e24ac4df8ca7010e021401e803f14564be432f8fe3268201a403383910e2627a48ef887b10821ecc1c189ef21aa08441c388b9049a0bb46724091a72a26f45158d6f06ae0e4425f871301221d4c96a8f4f180e45e46ef90770c563f8c4f589d7010a26ec00f808707ce0e04609876d13ee1fbc4e0888510da4dfa603c9bd1e9e0e446b7939501224b5432f83570e26301c6ef90770ce644d2603d3951456295c4de8f4f072235bc04892d506ae1c4c6034f4f872235bc9ca809125aa197c51583570e2648847a793370a8a41dc31589eb13ae0f9c1c0876d0f661f2465489e8a5ab40a431084329bbf21043108ddea443024432f9395145635bc1ab83910e2639447a7933700ce01a42a2854b20ee3f8c4f589d7010a021c1c0884913ea329c8ef884107e21d944f8830b24ad477e910921123821ecc43d4e51866639427a7c9bd0eae1d4e0489395137a28ac1ab8d6f07221c4c36886dd14ae1d4c3a58f4f22f3317c2a28673102f317c310843314ae197c84d83f9050e0a340358177226a205c940513593d6275c4dd801f13d20e043da8ca8a1370cd41f18f93810a426a7a7cf4f180f)))) (q (q (ReplayFast.packedGroup 6 0x294c90e851d0c4214944f583351f32205c80c83f29f33496c0cf927a9ccf1abc1999029051e486428e85230ed607c403587ef028e496c2194a33946616b42d789ea9467496473389ea918f26dc3578611012247044db86af0c221c4c7cc8a53243a184c292881724b6067c9408015118d205e529921d0a4a188430e86130a3a10cc40b8a329f3326dc35786111f6616b42d7922d0a46188c92e8f989f6718444db86af01224964733922d0a463ecc7cc81f124613e660418f98a4bb0a3c219876b24b61fba733c335029e32ac62a862d265e496c28e852300d6399c00952598a4a12f43b4857b24394866814828f03ae148c3b582e70fdd48466a1887ca3831b9c0fc8758a02745bc2e849b7812226dc5f78f5d24f2270c5c44f99810a3e52732c5ad0c4e18940a3851900d532ae0a78c5514ce49524dbc6110eb126ce2088e5d2569249e349848d0d291846048874b2026184435792351bb2470490c86af246a37648e0814d124e10cc4db49278876118c92c4611a0261abc6ec92350e96024449389b324f605340cf843319560c9c6ea8a670c2132ae0cf89b78dce0e4650a839103f926ce49390130d5e1d2c0488713136e0c9c37381fb03e626cc73a861188324064908851d102a155c308884493671abc6ec9235002e26ca4dbc6af1bb248d4540865f18661dac3b787b30c4226dc0cf8e6508663e641fc49b78cbe00540098ab9270a26da493d0130d5e376491a874b01221c4c655927b124e486619386e703e64972733c19b2431249e35792351bb249ec373814d0d5e076450a8c330ede4a4c28e81fd00d64a8c19984332426428c907846308a606447338926a547285494981fd00d60ccc0bd83f6a5270ae40f883f7066a27aa93dc0131f7532ae80986af012232ac37381f3064e1abc6ec92351f2a497669685ad0b5e020a90cc179018132ae80986af1bb248d43a580910e2632aa7cac015002e004c7ca89fa99571abc3738f5d19564862918d255213932ae4fe89cf142a30cc3b5876f0f6632ac21d925d2462053442183f8a4632854918925d942a435c00a801313f607f44db89e509d60ae437c83f10422404619690109bb31f346ec52558c7e4c62881d10303f948d629187cb0ed148c60a68391226d489e7ef83f8a3bb113c8ee4c6388a2318a910d2db1ebb169c7ae5219819e212493c8395166d47e6533916ea2f323b449a82f4a02749247e5c5a701223d7631e85ca9e7f147c0434e578a3e005a70dc6b10d66279a6d3ce1b23f135be6ea83f705c20a4a493cbe717662ca45d08b4516be2c2c1c383150422249a6b1c11500d5313e15c84388b230e3c913439185720fd212dc6b10d6600f2048c00f04b602442a8863d1eb9096e04885511cae0e44007825b189e47cc44a93690fc6224489880910b2235bc2698bef11524a0a2c8c55100fe342c6b185a70b21342e2d68017029a18b2627c0910aa2395c048863d001e1cf43a086d104b602442a8839125ae135c00d801d0b5a12ac316816f00d645e40a8808b011206346278c33055e0aac90c84911e7e4c52627c7ed2596369c8f6400f989e003c7e58090801f342c1c88e990122154412d8c4f2026003c2d684ad1a163d3c00d86d10c5a05bc0a8808b031a48745c488bb22b147ee7568b909ccf02649d14d0ba026003c25685ad0036313c12d80910aa20e44316816f02a201ac0458089031a342c73391fb18660abc15592191152125a90cd283261d47ee3f588949a17404c00784ad0b5a096c316801b012205bc0a8818d0112022c2a8806b21ea313c00e86dd0da20e447338759243a0a5c5f79283060a0afc85d8d0b01da298c1d2826102464742733d013001e12b42d6825b0c5a006c048816f02a20634627801d0dba1b441c891fb1cce305440a869aa3f718b40b78151031a02242a8806b052e4afc45e830909320afc85d8d0b074e474230cc8430c32299a809c6dd0da2313c12d80910aa2404c96b85ad0c5a05bc03593392589477e6e28bf2a2fb2c6c1088b50a2f301ac99c9248a26b48d437c50fb8b1a4cf286cc1f506bd24ae9718327055a24aa850c6a11a5d426e1849193057d3d7639f84de9e9f1d2426f4f47855e1dba753d19307e9096e12d83911d323a9a763c8af1aad3aa624b884b09213a9e7548ea701213aa612d874d0e7e1b4475480910c2615441c8863d0c8619c433a86830d0a135c035921d002e00743f38b8905f624a424b8237055e0baa754c09104b61d24753c5511caf18f426f4de7a5722daa12dcc4f04b64922627c63d0121096e12d80910c2612c49c58d8684b702441c88d6f04b6154426b861522de313c533833513cd313e199828307f116469a192e684b702441c88d6f0c264b5412d8841066a1dbc9c589eb01060a1c8b792e084b7185430883f925ce0a1c8b78590812302442d684ad0c4a096c04884ad09620d5c96285ad189d361e3388675002d1d4e5d88bc10bd22c22268c327081e0ed43a9425b812216b42568fe30ce2005c258835704b618ac0a384d1171134a65ec8ce59a522d02268cce509a134a67a68b248ea70fc416b849289a3134426f88bb269647fa268c6dd09a2464c3a9806a99cb22ec00d90a10b99318e181849698bf3014624c5e5185f17a457d4c05972a295e2f98afe93c72e645d585f31605096e04884ad0b5a096c312425f9f56) (q (ReplayFast.packedGroup 6 0xc5c59c400f801e2fbc007939082cf0cbc856400fa6d20a2c0b38be723922f74350821f001e2ddc0f48a191bca27aa0f4c87b10fe3a943d9843b171a07a45af428ba3920a2c4e2cb990bd62eea145c21f051628646f2863d253e1a846dc428b801e059c145936910fe10ec43d87b30bd62dac7528b8103d23022007c21f2392169c31e8c61001e409455a8e708517087c0b3936905162e6c350863d138a28646f28db99b7231824e2cb6710f621fc75287b308762df40f48b4e85174da410f828b17361a8438981a7138a21244fb89c113d736e47ae49c5a4322df4196844f1377464c98c428b8b4e26ec8b7828b0f164d72145d16f266e44a403583ed20063914007421fa5b64c3a0f4c3a50616069c45e8499092606c40d581b300d64d0402482b90b1a09b41128f5a834f163c99a4167834e2fbc0d38bfb0cbe4da44e285a726b62d140f48b77062e059c8b78825087e1894097851d0a4601ac0a0814524f627ac3e683010516087c8e9843b0ee647820b3c65f02cd07a632f90a30f1a0c1c9cd81e908222e329adc9c50b4e197c8e4938522de10fc31292f90a3a4d6a9c2d3690cbe27149c281678f1a059a9c2c9bb214527160d3930e93771e349c241e9850e205c0f489ea834f47240d38bd9034e2fc44dd81a70b4e47246fc865f1eba003c4b98db9204a1dcc40e801d138a283442d862f255e4bf24edc78113b526ee04f81a7834e1e3440e881b0cbe4b7a0d3c9bb0122197c0d385a7273f45bc41286250a3a1fa44b3531589e2360a8e9c6bd246a46ce9d280149bef007435d91b2834f26ec048865f262a495403581a70b5e474a0d3c65f24aa10fc048931500d637dc9cf86bd246a4d8c0d3918aa74b1f349b15295917a32ea4ddc65f13764b6c0b3c5a700d218f465b843f02ce4a529d1cb350be22cda0f4c1e9050a0afa9cfc813102a1a4a9cbc3bd0366126a4ddc65f1376206c40e8da78f1a39c40a392551b4e05cc34c509b8a3a40a24ddd36925b6169c32f939b0c7a32dc9158c55213a051c0a6939713e218f42d39385060e0a1c0489315117a104484d8267093606cc4dd511788760fe2655c3351956445c009539da25214743b7539b8d76149491a8dd91a154e660a3862ca2530c9c894806aa72f1af46ec80148c2f20fc30b9338a62b163c98a5385882e0c1c14381f5057d391619390191c893b2e35e83331d954dfe8148e510a3a464a9bdc335195513be3df84ef0de54da68e48756a14745bc85141ef850a07ba9aec0910b954d6e801806aa697313443953439a2a3bdc43f53419ce2358a99bd019064e4c661f983f1028e4c62163c2d310fa0b1c168824ca66b1e2c0489314944f1aec5134ad1841e1f04568532d8a7e1b1a98cc28700d54c563c5851d0c7e155a2fcccc313821dfc2fc9170806f00e401b86f6a60319044588ac8a5d314742ab50978812425a6dcc713097e36e400750b7855a42da970c16903694b7e92a86929e571efc79552d5a37a0df2965c0dd12cd40862d3902095832b0442452bf96ea30945ae52b9811619d46fd52a39a5e2efa949cba524d749ac5fe52878bce2eda910c6390c6e360a8e4d22117423ecc8e48bc2a50318b40b78cac8a6b07e435785350dcd49e6081803c946f0c94373835f0d621acc51b525d8bce2da292cc6db0f224052924c0df06c548e635386f2a38314148e0822b265948867d99220958337144fa8ca71581486659a838b169d404e59b838b16a1400e2d3901293df400c47089eea027039480951d3828a189a8e4c5e51eba2eca355c1630d5547060e68504a03f100418b83d699431aa46504fbd872a0e645794fbb841e407a7d9c6d9001d3cfe2008d769ccf464c6274e4587ee1d8483b862b108616b42d383f7051e48e26d3d09d0c52210c3b083f69a97371443e4cdb88220ac41f84c618b4e172a627c32d239120968b78d7a8c23290c35986b1108220fc308814f14ce20942e59248904b45bc92446118cfa19ec04291d28b23336c30880910dce16440f9882508ce11a4627928118a9313e55c91d2904b0244373859103e607ec1938cdb0c22313c80c840f06aa352c412855718c20fe414992771089318680c851503e6053c0a683e70c46364c6304d4b8c22352c1fc82931b4e49dc2a1862a9a97053c0a683e7157231847038d4a98c31d2c11b91d30fae02141758519105214c2627c3271ade0fc40a7814705262ae40359277010a14647d9459181221b9c66d874b0c22285479f81fd1c8a22940fe8019142a313c233846508aa0f842c8830d18c21f542b58830989f071419983f9028e05346278fbb002a19ec7334fbb8fae0c0c1754e458666024472283f7104a051c422806b0c46155a79fc74b142a184415c81f1102e25f455c91c10b2310ec23384690b212ae679f92868b232af486b8fbb1f7a164455c51c18ce6290a88cc67b2231336e30888a519b541f65d184eb17893ece27c84bc99b7336c5f74f998faa20c2733c7d51125336e04886e719b607ec92a4cdb99b61842722c33307ee0fc40a3846708aa4994035830d0faa162c4184cdb8e962854339925505660ae40f8881712fa3b44521843b08ce11a466d8fbd21ae2ae455e80171c89294e974886c936f118c2308014918f0cd42d78844902f0cd483e461181221c4c30889b70d5e399c4638816946716b492c48179466) (ReplayFast.packedGroup 6 0x2e4206cc5c122fe097ca05871301b21a84a07877500ba2edc1e48ba516c613246dd540f97822ec42f28b9e81b322ec1dc83251dde343c75088450d764644a06924325ea07d406c806aa81b019c034851d0c7e290c6d05151a2a2216aa05c5c10ea945fe8bf8b7aa8134a745c853e391462244446845d08be1f7c00993e2a80f0c745a7523f914635428bfd17f16e9170691f85c128072e6c5d685e51779170691f85c1176a097c3a48bdf0d422e8c5bc874f0e262f142ca940312862e3aa01cb4725160c5ca0145c1a47e1702057c0e3077602baa02c5ed15e1170612f87490b82462e5cc8bab0bca2eea2e0c5c114af2df45c085e516fd170698686a104be1d3c389894314ae2c645c991d3166a26fc502893d062e10040f08da50b820d2252bd18b1e96295a9b8cb1b16a245f459b82fd26e22bf27a5c8b70e9e02641e081b302561a6c825819b1e95462e350874f23164ffc58e8ba715fe2ce418b84011b570e4c6d55403922626fc641518b87521d3c04c81b3025604b48c581032803190c0764a57a7fe295c5d353ff8bca17b457e53fd836604ac825819b09294fee0e2803ea7f317945b34ae595ca2c72917c4c9245d48fe2d3863d196e462c91f85cca6a34d445b452c9a5922eba9fbc1910d354fae15982b9092d4ede2d3864708e51e8e3d193b69d0f3a1c4494751870e2d1212fc25f0ea22fba8a7c625229e18b29cfc38d06dd4da60fb82be8ea31d447d99369273e097c9874f7388ba117c93d4f0f83f61b9a2c8c5770a51097e12f800f0b223dcc787532d977e314c583530583f24c12787c89b0c823c3c3f593eb0b5e36544488fab265a437a9f5c641113611ca996c5770c5149362ca8bbaa47b022c91e41518116006c28f81510c593dce12f800f1136190434b8f0f0fbe1f848e186290eba3dca44cc53b2659097e2c8825f249a1fac44c53a38af615dc25e80868fd7022c04487ea9133097c3a88fb31132027a940c8a91aa14936007888d001e22a412f8b889d0f18f44b34e4791523f426feccad0eba190c723425f8b22097c3ac4a43a4aa44dc312425f801e1d443578fb327ee495421f85912502097c52185af1bfa1f847ca808303da1b9c656875d1c8f05043144dfd801e1d447d993f724aa1644940825f112a37f49f58791061e391c0d786949487003c3a88fb327ee49542c8928104be1894313851d061e290c035425f9f66022c04687df2456148c6ec8e87108618a444a87730db604bc21d825f249a3c7474993a2a5033ecc9cf87589bef149421f92811bed4e7e2d3939f27ef07dc7aa4dd98d5e37629bbd36326ee021229ac3b10a694fd60f98082a7e719248b78cad1eaa0ab43b553f18a46288a9f5ccad1bf91d462c88750a7c30ba422f914121ae005c00a89fb00262af44f989b9063a16543508912a7a3148c54253cf987e0abc21a53cd8322066c09553cb970a216c3ba8b8aa78f0ec40f58362a5eb0ec497a539b8c7a44fa805c3050921290e0b486949133169c31e93d09037019c2aa8da08c232ed42f48bc48b23003c9e7881b1486003c9e5881b0c224f3c9e6900b0b221abc3e487871131402e00793cd22312266805939b0ed649ec1478a529037003c33993cf27963ecc00793cd10362e343cc927b27c24f1a40dc7d511264fac5f747998fae117444946118f3222622c8c6110b22202c44646118c22003c35886b31c0e294c93f4611801e3ecc40d85910d621acc3088a5308ce49fa529c46926f6020a44cc89914a54fbe3138699238706340b491c2a47f063491f53ed8a8e18b2767cb6922fa3b3c5a853eb8f921e1c6fe49679af6259c0cb923e9bfb1abc92d8dd98ed63e943734a439bfa2fbc521881b1c0d290e14687d708ce3764521876ca147148c85153e98fae223a837c31d080241ba91ace7124694f863e48beea797003c452867327c24f2c5f74a8993ea30b44fe89cf13ee0e3c108831d15114f9e21d8892a79f4f3c9c853e5872a29da9f1c015002e26e29f0d3e1279e027a9f0c00f13d7169c339863d13d547e630a91f8a3a72e4c5ca8b350b2a474a9efcbad174e42845c953dd88d6223a2e0c5c10d954f6e339864327b306c434c53d788ce3b2c04253d5a5ee21729e9c5a727a3189c91f85d0a79f003c339800f27964f36452800ea7971f2444643578d7614941ab53c98ed621041fc4a439bbe290a801c06520054f1e22f867d1125289e2d68a26a78b4d5c4b3464d985619346208870a7873f7c8fe53c1850e205a325c64b1fde21ba9dfc2df039a08ea781cee51e054ee60a78086a76f192c43653af8a4a02129d6c51d1fdd4eae0708efea753179c59c53a5985621ca98fc3b1084a191c621864d03ea4c7a851ca2321454e763179046a70b2c142f78bbca6bb160434a535b88ae4a5a687c5ad0b5e343a8e4c28f03ad003e00791c90ea14d060b8817306b94cd65d8805d17694c665e0805d17894a4e05480d0801f003c94943239e6e0c8c46141cb83fe072c0e3939ca56b0ccc95a530186660fda8f0c2e107e5474e18b8912a15b14548568556a2530c0c3e6910a9b4318946d08628a15b202c2bf4df38c8e35e4564886d19e237cc0b68ecda3fa259a722c59516a136e673887cd1d990a2e8c98451092d09b61d881f504d9003e1458bef0516003c96d8cc9171127ae813862485174c0400741e996d6))) (q (q (ReplayFast.packedGroup 6 0x33ae4a6831d1c56262c1eb8fc92036085c8894715a29e036438a8b71240a45fa38acb7f04c2453c38a88a128111c565bf914f01b21c5442a83c307762e2c6aa90f11b3e33aa38ad34900ba1c54566888d0f664f82919d24500ba0f22902c8a11099477e6248bbca3a717a4582518b977617a4581514f916e44fe06c884c9b5736ac58e50fd87122be286dd33517553ec615c806a9c1f0c942d785ad1f624fec7075015816605ac0744f6396fa17cc57c48358aaa153441a4e478e4e2c826fdcb371bd34c4459c4da1803616bc2c8862c946f05b40b98dfb0c5215ac34c425f9f121e8c62640d984be036451b88ad0c82365443682bd1a6a10bc6acc1730d2d34d66ca86411ab232cc632854f1ec63682621c317168128de06c825f103722b43208d9510da31342a4854f1ec6206a508cec7115e0ed46ac84251a2e310c69c82bb22aa28dc1ad45c1915610ac621879e81b3036450885c101b218f47ae90250122154c94d92fc946f02d407440d981b2500a130cbbd0bca2e6a06cc2611f663d742e0825f04c203647d98de9114234d451b8f49268934d612f88a1111a3ecc3ef84f9144e3a64450888d0fbe0ba47238d34a0070e1c1c98af49c8f391c7a48f9193f600549904de991423bbc9a288a1111a3a642368c6f05d21f7c51389fb249e4c8206cc2611f663d7406c4d8d917606cc1e091590116412a06cc5c101b2097c130874d25fe4ca498893f90e9a00d496c49b99f2234ba130c9b904c130d627b857e9373169c31e8f5d26ce44fa130d30b0b8226e4130825f186a2f649f18e99114248f444687e11a6b11bc687c19122b130d6130825f01b217043898c351bd21dd46878b6b16d22d9c2648d8d1a69343e6878b7e9bd3400c6c6c7b321b530d6130825f01b2170438988a3111a1ecc8018775186a2dac80a8b68986b1c4c2e080d904c2097c451888d0f66400c3ba889108be11744dc8dff003e15dc2b893db1b4218bc87e8de916722e542008d8d186937a635085950bca262c6f48b34a1fb2cdc9ef84011396330c43149b984c2097c06c85c10e2648fc74c88a113722232878cb810b2a4bdc3ba86a127aa38dc5058de51b5a262c67386f5062e08fc58849b9a61611b423590f117b21f7c8ec924f002626e2878c7b316fe400c3ba8d0f16d6405687f8b66a0071a845ba8bc1248a2e7c5a190a1062e3e42687c7750d424f545058a051bca30d48e94261a006170413090f126150986a0585c11a1e098480a9254a1e3498c5f98dc517b2436698c805d266a2e7c91990fc84c3502c687940d09be0982801c0d90b824c2c6ff8713281e36ee8c586a100ba1dd45db8ba5079213244bb4d0f887e097c2e090d91a1e4c2ca078dbb2315343e1d688bb1dde343ca06862724560c3c9f7808926b533ae2df92cd22fe33ac5c845bf93da2fe2130c0d90b8218bc13092630b7e37fc9858df910b633e450292450792329c8ef805d26e516fe31785c124c637e406c825f09c62ebc984917f16820c5c67c85bf249933ae02e82f9806a2cf2130c62f01b2170412f940b04c233ac1df82610b82036431782f919d5379e172823a99d733ac6f394091ec32fdc3da8bfe9bcf2f6c3da8be099d74c2c8bf8f61140a329c4f78e290ec736ec5fc4691824e1a4442845bf8d4236ec9228cf888eb022c9bc42f98b7e097a130c25f281618bc06c85c1075a400c92a8643202a379c86c88450d3e1af48c8826101de11d4291861b0ec61d9c06081071be2089417c82eb08764c2c8bf8f61141628146f28ca71c3e0c5c4c5924519d60f2223ad14f0c5a0df41bf814b044a11d2130c3ad02063bbc1bf869104c204aa86cc32f0662464280ac83f108616bc2d6919104420a149be500384be502c1d685be9c3f43c459e46118c222c326fec5550f61234e5db8a8f178d036606c88d314233ecc7ae48d3a816234c12f83b918fd234ea0580d90b82234c12f83b90b4e1704508902525f2024431284cf0f6217248aa4a1184be0ee42d385c12006379c6fe91910d7a0ca40f58a110b9619148b790bb202a4e049b0932b279d37f6965832b01ba43648b74de7944e054427c4a379122223491e90de93df4dcc5f046d38da61b3c51b48d38f4e3f2a06cc8d304be17044f780d91d32228444690df128648f206cc9ef11a6097c06c8fb30d5e3a64450888d0fc21f7c27c8a271bce11bc6fe93130dce16bc9fa4de79e92391c00a8dd9802627ec55885ed13c927be469825f074631fa469c8d3258923862a1830e91a7097c2e080d91f6623846568dd9159a097c8e08fb311c232b46ec93490f6a1e4c92a843f0ee61abc38988d316ce2d3c70f8b7d0b0206c434a48d39bb2379c3da8dd90e9a1c4c4f78441063a387c61280970b02160c50c869503622e0458b8b7f147a29fc57c8595071a234a4f7cb4d13de0ed4866c329219937661dd80df035e4812519c10d0181238635786e7146607ec0f991430a46376493b88e1010937663f78dd8a3831abc3a68fb307460c946c992590b5e16b437391c103e600f464750ab85660ad41b040d9a616170406c90ab24be2f62855c25f114242ac3aa525f81b2170492f8bf281b303648c55413977650462f28b9881b3097ca0583b918fe03629f0cb7d0eea132469a8b80803f391c9f08017002a004c4df801f13ca30d44f940d98b820364a078dbb80ba) (ReplayFast.packedGroup 6 0x28646d69349174e2ec465f8b928ec722dc3a48d468d7f007c3398bb7266a2f1a2e0d1c11b264254707442d970e37ec00f86730cbe2dfc3b185c10c8222b42168df917e6371435f8cd5177d1afe456864110e23134632842d003e19d41d18eef1c1e1afa66ac5950bca47ec4418a19280e262a3b1cb810ec61a845c2476396fe33543b185e51746355e94e8b848ec7007c3398bff0ec62f8266acb7f003e19cc32f88b719ee2e4456dc5951aae2b2618e8ede952f07e46bb827704e60b6411d4a418d5e3fea4f9c3b91ca9227e19881088e2b11ac44f442fa00e290498686730ce219d432f842f28064cac34f83390d4227cc96c871514aa4c2420080350e9a367c3a993310f6a21ec50b8cc310ba1dcc8bf921c94ab1a84a094715867236aca0987490e2a4cc2217c6710672295432088ad1b2a21b415e8e11085e05cc8e38cfb159237e252acb870cbe19cc5bf88390d3e0ce43508a5525b200d4a09874d2612448c50b8cc31432250419c84011b4a4f543b986e303b216f41a44a55a8261d2438a92c29483401c33986710cea197c5208b8714aa461c5f44a55975a2ef42ca833914aa36ac8e94a5596e210045f58317122628147728a1715b6295454b8be5217e3c0c42f9097148e21fc29f87bb1ded333e3a7924c948329049864cbf8f6a333a520d0070ce2290465f8d69258932fe456864110da21c415e83391c2210bc0b98cbf238d333e38f8d2e997f22b4320886d0f124b12520d0070ce619c433a833914ae27cc98483390cea19c4339865f14ae27cc5208cbf199e33545dd874d265133562ca85e525b23e8c5cf4ccf9176367c6678401062e0ce401a83c919aa4c7265fc3172466244c4d38a05142e369484b90bf09e218dc3ba8a9f14ba2b8c9a18bf89483100419c8a5713e636ac5208c49062e2f1c57f8bbb0bfa2d4c7528cbf218536ae45d8d9f03660f043a78099209604b4095810321de03b418184571f392906200831714822bfc5ca8e491b55290618b85950bca244c4d38a05142e369484b84f10c6e2e945638a4115064d0a4f9c9f3176e2e9c45d935b21b64bfc3a68c991b3e36c29adc303117638fc6cf81b307821d3c24c809908ae412a9a4cb81266b17945be532b9ab635a46fc51879ad22f8a870c9fb08ba461a7d5c45d21c11afe31586bf1f554a3669f8ea493e7004c00b89f2913f227c9f449e58026005c00a89e4a30f461c44749f3802a27ca6abc5e5169d33ee4558cfa9a6b34d46ab50a183521a5a803c01f261d3e8e3da8f029e571c6c7954a798806401a4d1c8ad13451b4e18a8a788da31b443694d6d866a4a32458c71921411e7e20c8fa2885722c42158e150f3d280645a8a011ada32ca990c7d91142223433986b50cee223c0cf8cfd0e22434c170877124b6152489d53138e324dc2544c725151132ae0a78caa9c633ed4718404b90ee012a369c6ad0da53d2e7a58d9ea2f302548bc528d90824a326b7c3271add26ce19989b2a52f022494b4df1802e37c2925c6b9249546561479194a35705e48d5510b8d16442a8b3c06922cd4c4638b8cee94530c9c5144033867200ca109c6a9042544a63459128a5fb1abc9f944d188a21342568c71b15a124ae034892aa577172495d520d833e4832933c33324cd473e8e78126a29b00748a6402d862e00b297bc8a927b536e60328db8a5c31f849eb426d860a09b28a2c31726c911ee23d843e9b2f1ae46cb50358b4e45127d1c3252069121e2438fa29d731af475c4799914e1e62965c339251149ce1ce927287a7211c1e9519f8652467a89cc08d227140ae2e4902a8a0f1ab42834ff987ca4ec27d7c4ad1f5d1ee615e8ff884271ee410986f4a53702947e0401f81b223c400f523fa1e21b8a8a7c83f0b5a31da51bc5490f55206e320881b1b2a21b415e8d351c2228dc2174e5b9cb62e9a80bd0170e4e1c7c5935017973e1c8458c4ff59176215271fcba71c7e2bf27c8c3b510a5311e2d08c469b271abc6c94d7783e6405a00fcd77003d36c65d68bb7166e2d445d8935115fa1ed47268db110f935de06c8cc094f303341c48a7899d71ed4220887d142e256c6618a19080235dc31c863719d537de00b8f90803f007c5c74a8f974617b45864715a47e3fd200fc0d9151e347c5b280d9003e2a3c38a914f170e2e2c5c08b4d17223db46128a19129a36b45c48df7162e1c84108911324bf176c37c4df7877237da8a7c0d9116e351e6a38e2997022be42f68b7c951f0364714909517022a3c57b85e916d12a3e38a80d91c5242545c0914f151e2cdc756c5e915e52a3e84a8ead151e2eda756cd19006938a68a7871516ca17fc97b8b8717162dfc51e8ac317022d345998b911eda16547568e291aee286450b86390c6e330c4ad8ceb948e42fc6c1890b125a33aa927c69925c218a27fac6af0f0e1b8437192d71fe949361e188549bef1abc6fb523f8d5e1e1c37086e325ae07dc0f69142a2ff4b5c37050f383e631da6fbc1f922ba287c63b88430f2637da878d2d71e0f4e2c7d2876e9b7748f444a401f803e4c2a38ac0d92409007e8a780d90e2a22ec00f8bd719322e645ed871f16de2d5c18e8dbb27c62f6200fc01f175a1c545de80d91892367e45d8f06803f1c5445d80d919321c5445d914f01b243cc42a83b5078237fc9a48dbb1d32223422e84830ae2007a38ac7151709)) (q (ReplayFast.packedGroup 6 0x4c249608a55197e17a487f83bb064e19d466a84db1a721a1c345885320961d54134923b203a0fec974877313e1295656d86bf224632fc50c85951bca387c18a898b14aa2e1a1e6c541079a2fcc6228d4ba59232fa622c3cd115a3bbc9a243cd865a150412d867119aa193498c83cd1bbe1af483b91908c9b22b432649f1a246285c661885d261515065c4825b0cea1abc1e685411a5a3fa46eb83350a4a27c22a0c5ad0b5e187c30e89f118ea090c21943cd84b619d4338832d1b1e3fc466a861f26d5096e32583cd1176311412d86bf24c62fcc9848dc50a8218bc31f919310b628146538d4b087646243aa8bd91b3e43648ef45418c96096c35f8c4517e60f342a08c49197d465e6b387549f270efc3a6830503ee367c686c04904ed1f9e92986e10a9201aa30bc3c1232d096e62283cd1176389c04c87e70c2e49541e688bb1c4e0264622937b0c32096c6864e459c8a2d4a30bc3cd1176389c04c8c450c2e1f9e2278d0c8c2f0f3445d8e27188a1f9c30b80991a1b36349a2461798aa0cb41d4825b0c2e435c66e85ad010607349074c45879a192c7c991e30d7e4c24317863f24aa464c9e0922308a611446f88c45107e1af46864c4588761afc99793d10ee61ecc9088c44a44749549e08e510c3234328f1c64b1f261afc98483cd1176315421f91910d7a478c22984511be2148c9168c750ee61ecc2b88c450d3206cc87f85e9197f32fc5de51e398aa10fc8c8833313764dfc728854f124d430e18a90c2a1ff2c14584805d16053e4e1e688bb21d2355c7c9852322213e4e21f8c550d5e48b491a86289aaf43a4357864324aa32b4143932f2672186c75343cd8c960f3495c4d0da3221aec292843f0c7e137c5428a27274613e2622cbeb178e2e9487f8be0921b355c5c343cd879a2e2230bc5ad09ee210c62a8617028e188c4868c45267a162403584d7050607c41f882bd20093116421935324460ebc79a490d8b5a4a149b24617908631543148a6707f2243414481cd002a343486b856b0212047434a425ba1960cb46c786b104b6478a1e6c6af079a190c92a8cad0c2e4ce4143932f2196148c30d852527924dec04287ee879b1abc62a843f1f260f340a38623195a48b21e6cf93108643a421f84d718aa1abc1e686290a460c3c9b58c4508ee496c8f08cad02e61a52622c6af08664cdc53383f90ec231129b5d36b136e27c29b5c43326cb00f49114f93887e3154357922b0c4e42748658d2d07de1e4c7c952538dca0aec37043cd8c960f3495c503d8322022c929903d0d294ae69a486be95b72d8c56d8b58951f2a3c5e251ab9c3605349bd84330105386e044808b1b610f36714808b03524d949b38099079a4f340cd83bb024a46ac0768c550c7e01fa1e6c08b035245640a6937b0342386c9b5884314ce49541e686950a864ae29b5d3670132189c31688452196190c96b832701da3c84425812ca6cf0f0c72a5365811602243f7814d0d5e43a418786950c8649546568287265e4f22325c8ad0c8236543258fef0a9e1a4a9b0cbf90eea2f82886cb3f16922d1c8868b3ca6b7019c03287b0a687296454d8adf18754cd65288a9315ae30ea995c5550f5936de1c48db6a64f0c041128274a1971acc86551e1a3c20fda7f4c3331fd1405e76b8b64952f1d341dc8a968e73405c5f28b230e722e6a721c3ad1c8543e631690f90c4d4c760bb80eea63311842318df0a5c30ae410252c385760812926cdd1224548e615e843898d30af4634464d8c9a192a6ebc6af1bae48d43154db39b6621f2807d00f10bd48ce29192850c5543a691990e8a46b051c65650e98d5e1e4428e90e9250a4872919c7912135474e85b81ff0572205a35fc6bf175931a63d88dfd18d1470603380650f59461e357832703e647228bfc06503f631e2889c3bb01bd43a635787910a3a4e2c90e8dd7264e3ca4316814f245940463a683b922b9037e1939019203a0d740fd80df00d537b637380910dc52af67ad801721de2af48088dec94a706045258a5321a9436e5338292a1af0cb41bd508f89da48e2803c3ad1ca93fee33e8fa388d2224276fc8971f121e8c7f7464b8c9621b26c9c46914a506066c98335029e0602529c14d0866022433e8db114a5383e233846921a936c62928d0a9b271f8414692e10d76351e29287709a1b0cb41be90e90705342643f887b08761ecc7654cd58d76423a564c523273248d22e0c01f0cea19c42718a11076a22ec339865f0b8237c45648bad177a2fac5eb8be917ca1dd49c18a17198617a442e8b0507f606cc24d82db09292b2650892d9159232fe98c8bba95932b6c35f859514aa2b2256dd36b16c11afe86d8bb68b83007c33a8671076a22ec2e090d70ec62f8a2e0c01f09c619cc2e0801f0ce20ed445d86750d7e27ec5df876386061f34894849b2176069c68646bf803e19cc32f92d915b61a84a0845c189c62eac5c98bb7174e197c5a884eb0e323a9450c8dad1a1239248be442da61a37ec21686bf0b822e1a35fc8ad04bd170600f86730ec61afc1d18cbf16fa17942e08bbe997f2e9c5c98baf238242549ff46bf997e1d8c00f86bf16fe2e043398b8f23f6197c8918a1712b6330c50c899f129a20e47e986a90d4e28f453f8ac3169a2e2c66a80fb1186232453c86370c72239266ac8370bc61bc48894cbf8d7e007c32f87632246) (ReplayFast.packedGroup 6 0x7dc3718773056e216c13b8a0b070a25347b18827174d1b4e6d585230fb64fc494292550c49008600f8c8d00411a46143878d0ed5185e5d78f7517b1008601092c483970f0c3484021803e008400c801d09ea072c00a87dd2435072e00f80211bf64d6439f87470c96185c4db828f0666007400c814d08a60fdc1fd91950f661bfc36981d71a7e105c0e54dfb803e192c0108617051e0ccc6a9846308a605341fb83fb1bf61ecc7018e1b1a7e426c80c4e1b803e354c00e80190da706440cd843b003e00bc04c86d3207a500409246d38c222e4443e8a171716330c42e877517562eec59e8b570da62c0a701c01f003a00640304dfb803a322e27a87068c2f46ac64840218c2e16b42d780208f5f13446fb4617803e322c39f864b0f5e48c44a480651bf6387c0768e031c361f748dd86171bed387e62a93c100261ee47b24e1b9c061f7486a4e03951a14945424c8b8c96007c6ab87af2462380c6a9937b1916352c3c98525002e1f745424e03803e355c6fdce1b2712020a03fc14f00fe31526f8c0671d110dd6387837510a536ae2918daa9baf0ccc91b801e9b571f6c63a4da78aee15cc6cb4d6d8ae600aa6b2c4f3097901fe9f6807e9aaf16b42d78d4a9aa7011c67e8c6f0e1132ae8f08caa9a9700fc020870c984713cc6114d1b967a0c545ab4c8ba6f646ac7b28017002a01046454c919d961f7400a4c8ba39a486a622c709045a073498b917295931c4490d81cd262d011e386906d0e0d00be3a384f5008e00ba030c6ad09ea018463b4a3b8aee15cc383457b8e1215ec3864a119ada2112030d3fb0e1900be27a803f0e19007e0178673003e228474c846908ce018488c8d411377499493f4061805e19cc00f89bb11423a6403083cd0ce622342348e0f0aee15c450849f1877631fa4ddc02f0ce626ec00f442d8c5a053c1f5842d108926ee3398e9908ca119c03088a1111a21343a68fb30472383c2b8869324aa26ec41f928503e24ad24ddc577219618b40a7842d2745205e8c984948fdf22dc66747af80d218fc84e4763a1fe2c32309c2111b6517068f08817066602122a0d29d170d13de18a8edc891f4c748f0442f9d5a2ce2216c6b10d66021a12dc3351a35069e3da8db2805f211c01788b7034e10bc00f842d1bf619c433a83b5192217048a0876316e5069e01788b714ae069c1938e4f081e0ed41ae825b089e3244247901507ee392485b448f9b3e15043a7809884b7103c6138495036640520d3ca57005e22dc0d38453089e114412d8e49013226ec6fb88230f5e163499887cb1b4e13dc247425b916e1d243098df70b1a19c4247825b18161e743d492550362203a247c58d0ce220cc184848524aa1a620d3c02f14ae069c04680891b560bec72484e30f5e1fbc3d987cd091e26e66a98c451731123e6fc8b9d091e477c91789bf190a4a8a3f7c02f14ae069c17d808d011236ac27c8c8b14764d12247cbbb0b2a2eec5eb8b3d091e2d5a3d7cb51166e0c544f8448f862a26e20d3c02f034e295c45b8e490f5e02644dd88230fde37dc3e5934484b722dc18492550d32123c42741a7805e295c45b8e490132096c3d781a713764d124f8cba7175a2e4c9898baa89ef163445b92f101224954732869909ee06c4856806a93773d2c33a84d0834f392404c81a7232626ec2a088411086208c56491ab1bed1ebe19683a91dde33741bd8f3521cd096e12d8fd9116e367c64c882326f6352c0858e4b1bee1634419882b061249543d78e650a2a27c26a5c823235637dc2c68da71055208e33886751bed096e45b87491c92352c2c79193104620b412d8309142a07f419983f09047163c8c9879d0f52208c92a81b1028e3e740be425b8e92380c12d86e29a9720cc41583090f5249540d8869c9a7f40641f087b90a9218a2622ce4717ad2b6e1fd8aa590fe2a5e69f885c94770a340d38a971e9e4f240a78a3a952f1e2c73884df028e420451d4a559e6a0fe251dcecb144e0212508d24f0c8628ea4f8c4f721f51fbe04591ab0fe11a2e15d82028d0b2d4c6248b508c2b007479042fb8e92322a12dc4b109ad00be423802f085e10b46fd84e304b61704508826996de2dc45bd8b7500ba2de212dc847085e10b46fd83b51176007c33a86710c2601248668a97258a1abc12d826905f60b6c92d849b036232b217dc6af092a124c0d882dd05ae32b43b5426988f21fbc552849284b71abc85d84210a3a1e448a1402f84b619c433a82691176138c01786850c7e190492a82fb1be2355c30a42fb85f60a2a017c25b0ce219d413484e3117643440178df10d7e114498492c1197e1a2c2f490fe8d1722ec6cf83c10366412c3aa826b093100be134825b0cea138c0178615a68a184e6cf83c10366412c3a6809889a30f040d9904a805f09a445d90e9232600bc1938e4f076a359426881fb234a0d740358171093500be13488bb21d2464c357825b09c6389c04c85410c261874292884521960cd40174613a1d2464c357867120ee375c90e80eb0c3e32b40d8817c8a8322ec1e093fc84d3096c33a86710cbe09a431786150c8249542a08df10d7e4c249608613249a29541fd832723c1184e196931914cd1506134925504b6190c3098b8909b71abc1438cad0edd09a62a0826917e6352c1348541115a4d141e6cd670eaa2132134c25b0cbe15041e6864d0d7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28cc35688450e7e4d6476f8949066a352c26992530dca1b84790916f04b24d9c2e88a212382039a006ca331c12096c7ae8c7f002628cc2d3800d06e6363497c801b003a1adc422914d07720cda1b9cf5d04b64094519867b0cfa4a641b992aa84b728cc7048f5d204a31fc51985a7001a1c541ba92f90d6e096c685471598fe3d7400685a714664d64812867b0cfa4a641b990770e2900364258091001a1e9a38ac84d008e221435b803f0e1d0dce322864720e21e9c0488046862322540cb90f90c5a0a5e2598e9682a31f8c6dd40b18d6e2112009ca330b4e375c00986b50fb2312c7f88d8f151a14941ea8a2321ca1c548b7889715424f12009c5a71466375c63f83af0746004c356873f1fe231146a5401398fe28cc2d38013204a02c40a8867b25320a5c32292aa852f136483880170fca3f820a8d0251b1a4be435b815123b22114448837310961c32058d0250b4e28cc6eb83651b1e1adc83892f90c8a19ec33e9077010a2af2009c3a3075a0ebc6ec85a71466375c10090210b96173c8eb86451fbe0cc405882970cf619f4009846b26350a5e00d8ac90b4e43e46d0808d18da0a5c18887a7259d37661d183af08ca0cb42d385cb23ae47e49bd4dd7865e48da6e8c6fb06fd36ae79a83829467228451940178cf619f400b4d8d89564be26b6c5a70cf61f7c29190a30c5a1aec9dc4d69960a2ef42f68b9a9a832c1c69fcbbf1a3317b45ce4c738e5a41d2529c5ed15f1292e06b85ce9467294c63985a71fd206047fd8a4b1ace19cc44687df1465294e339913e949731cc5258ac914a63464339888c9a331f7c7074a4b98e62b24525884d01b23464639888b0b4e21343aa8fb325fa172a525c891111e292c33e87e121a934c681286d50ed9346663986731a811b5681286d50ee131ce2d38c730cf622342bb863d0c4933965c38af917022df458b89d11699324636a809098e7169c31e8f5d0ce637d43124c69801a4082622c4d323ad30be33d8cfe984711746e44ac98c7a19cc74c8f5918fd28ce00b8dd893a313ac108838d01f2274489e4a11914619f47e849bb8fba3f52463c4f5008d206e11483ad21ba38b23d7c8ad10351b4e51d84b3008d19363a38d188c433d8c5bf461f8fba1dc20a8c62d0c4a05bc0a8407f807601fc2348e988b83007400a84f50fca3aea2b9c4f50e1d137e35c8333002a49943f28c44891f119c6e4437588ce44c212dc7e309e61c1a03fc03b003e4c8445086731d3233fc23389ba8077007c010803b0d6e1ae435a807f029a067c12d407f80fe007c01d86ad0d72210441f80210ce222ec2718cd10132134408688d9029e474c00980c11c9e123a03fc01f00761ad45c4403b803e01fc6f0803a84b7022404183350c2d00ee0108675007501066e8887a807701fc01080410c3e16bc2d68843003e19c427186d324ee00ec3d7404180fe096c010801f1ad219c402087470e7e170404c8f5b21de37dc8ee84d0808319c46a98047192219c4020857284b7008400f825b108616b42d7861f1cb219c4369425b80fe007c12d8747013221141968a1084b7330403fc021003e01fc3a1861104b631cc33a801484b7007c03f80210cea1d0c3088d5306ea352c00981cb04b50dd63a18611002e1f4c26f88b706ea20ca308c5790afa1c1a03fc021003e01fc4638611003a0ccc91b861f0da602240cf84330fda13d45644611803e184446386210b5a193472c46218c22008433a864d003e231c4228e59115a19046ca8fef1ff21464315461180fe008400f8611108616b430f86210da602240cf83f9086607343f68d068da7005414483f905d21a1e27a8eba8c43184403f802124ee1a1a308c01f26b2007c308873f00fe00845c486870b833d943ee828d0ee218842928c690b811a1e33a90d48c970b7c17187108c331dd45c24617a1b60fe2308c01f00fe008433a80471aa615cc5c480418fba0a343b8825b0a4a01022b9c6751b0e004c6a544df85ba0b6438443758d0e21320e5c2df05c61c2203fc021003e02349af85790afa1c1c3a3807f108a363c7b5407f811a022c42192850c3e08bc8484021803e323400f80210d6a1ab435c86b7108220fc0e588bb19a201fc0458087029e4dec62a91d3089e190c72780991b1a03bc51941cb803e008435a883f039601fe03f88d88397192c00f80210d6a1ab435c86b7107e022c0468087029e4dec62a862d08ee18bc2bb857306ea1c4c3a386fb228e18445a04021803e00840e58743116e1f442c6883310560adc96f41cb803e0084369808b0c96072c00e84df0c2e22ec6688cc10e7e4c943d380990c32113c508c4d12689209e59e8bbb16ae393458146198c3228448c988268c33186492a4a118a2a34c2413c33307e20fcc14181470c4634c40354617803e00843698b8889bf375c0e5442d899230bc5ca41cb803e0084369808d0c964a140e5842d0e7e1e9c0488c231cb2053c9bd862d089e15dc6b6442da50a023400f857b14761894316863f24aa053c8c9808709e612f426f842d1f26363c82c41cb803e008494286d30c96072c39f87a70122308c508461197b22ebc9318bf110b6282c6f28ce50c2e13240f08b188397192c00f8021250a2524046808b0af628ec312862d0c7e49540a78e5f010e13cc25e81cb1b1e08ca0e5c62f040e08a4087884503960c4c308804909be) (q (ReplayFast.packedGroup 6 0x158c37c48dd90720c6418d88c91e4623443e086f484171e3c3578ff681f327d46168211071e27f44e787250dea20e41b7836b030e1a9c37c820b11aa17ac07c80fb18b2230c46e8fba93f71d04356870c928b251472c470b8e8a1c2a4a2cc411d1123ce479894493cb3ecc7ba89e513f617b45588ee121a93ece7ba88bb21a93e5607081af02493e4e32885cc9eeb3e5493d44318cc61ed42184f6b8f26449a63ec19d02123a6c63e465d82f619727adc32522b93d3e3568efd22961c327a3c1750369331e66388489e871ee40bd86bb0aa212b47a3806a9c7316a426985d10f721b9a048c0911eb9306642d8c191e99283e50790b099170a5c19b8a3b19150cde35c83370296021c8b943c9879200342cace390b2a2e9a77ad1fb16c93b7e31892109c73165471c4edd955a01aa75dcb8f1d5b18c45bf4225844a429274cc02d16c93a5653390eb07e5054632881509d1b216c42f853302b645d2525d36f00d51de62d58a4a8eef1ddc3bc4e8990e21e5c70a4e8783f601aa732c1c50ddd397e27384e9183d3966437886d083a385272bc747109d206e3a3881a8a5328ec2944c6f8d5a3414608845918dd393642088430979392e1a98844801f003400745958b2e16545dc4275844e0bfc13a4e47a17647a40354e27997e2f1a70fc01b021d386e1cb831b2191383e4268e0991762e42701c86d0a9e1a726fac5710afa1a6a566cdf5159937ee07283a31a3e4aa41ae86dd02f6174a6fbc3b51d9137d69b380991bc303941dd916b02593136456886f10da19546264dd9939a007a6ddc32706ba407407282bb00d524e60dc82c5053e086c49c82f294671ab439f857b1465366e42092f2985f210c7d041cf969642fc5974015839e210c420857b0e121f743ae8fe3002928462a3806a8ce72ae45d9400d9b76366c33988a1001a007c6178d5314223d246fb4dbb801a366c00f8db1a6422e226cdcd9b001a4c3a6d0c1fb0dc5366e00692da943f1d0450f4d9388ca22426c6cb1707322be22ecc77b0bb135b62f38c449aa71f944464d0b8e8e366a65bd307204532c625984f498ff1e744174a79827a06ec1ed44038806488453c4c6d914e4e9a630c1cd046531165a9838b167130a609e83da95db1ae45364ac983e6355a156c2ad052519ee192867a957b08a48f3467b820a19ea44dc7350e6e2c62124c24917ea226c5ed42499d2a09245944373869e2fd45ed872f173d0d3e1b9834f17412ae65d084c917b929d6356912c86e71ca41b94a4398f207dc0354a338d5a341a023c73f0d5a011a516c4930932464c85d82bd02e610da515c573173628863978bd693ff0c4c18a838316b1096e438825b10d927ae7468b9b0e6a2f924f3c3091059259e8bb884888d70a4c4be422b88d608ac197838291c32adc8328ab286030c04515489b8e622c9a38ac7b922c91b6695d8f428c971fac0cb889484b307cc8024181996221220a5c6b70d720212006c64b001a1f2412c401785ae3e92006c6730c96169c0a5940d0c7a30a41878cb7145a192c33985a70296503431e8c29061e003400b8cb7087e49ec3f081810d5e4ddc65692f71719060600680170b4e192c31e8673087e052c97c8e8711522e320a5c0170c9600340c086d91b2649ea00bc6730c96005c3e4918c802f1c5432586730c7a10fc65b80170b4e226c06c88e11486052c3c985c101052386339939b113719cc325863d0b4e30a465b8181029a3e5238ac5a70c9618f461486730c4a14741878cb7145a19cc2d3863d11361c54325489b8c9618f42d38c2903023e52442cfa526a91c5621f92f927a51b663ef852318ea35b233ec89d1dcd19ee1d0837c8c9700349ca4307860e07d413b45c18d6607c437145738e2e1c8c5cc44df99a601ac43982b90dc511ee071836288df0c1c13b82bb105d0de65f18bbf173a4e845924375876e4572188c495277a126212dce251de905465768870817b2f7c5a38e791655005e2d380170c7a19cc65b8c29087e47cc0cb84f519fa3e6a00bc0170b4e19cc12d83750d5a21140a8863d017a11bc31241518f9e223444a83110e12229c1bc815088df1ab451d8df50dc247043f343758ce6005c2d3863d196e18948128967112244c444a88a50fc6470c470869486e71cd45cc4151912a05441b986b71aa50dce44a846f02a20b942b9431181160c421a7c72b17b90cde35b86b90105096e31e89eb18c2024636c8090817b226c9db4017802e02f43e782598ce6463205ec5a70ce602f4865863d0b4e4abc2e540bd817a00343ad867306ea169c31e8cb70c4a31540a688d91cae279c2e082230fc627fa073c6ad09a6432c0738844817b19cc1ba85a70c7a02f465b40e7866a352a05ec62518aa053472b80bd14761ae455c40bd89be279a017c72f0e622c62015c22723cd004e8c983f0801b28cc56485a70026003435a87d9005e00ac33d867d017a434c94c864b1dfa1b543b5402b8fb21ad48f9815108f613d47cd870724960b9401540bd801a00bc51985a718961f6435a867b0cfa29d42e090d30ba24d5c05a93ae805f28cc00bc5a718961f6435a8fe903020cd46b68a8d002e36c2006c01314662b242d38c7f001a1ab439f884501ce0964269825b02a243e494c88c7017a1c34044802f1ed5096e33d867d118d09662d392530dca45bc1a781c90ba202d419b40e78b4e) (ReplayFast.packedGroup 6 0x20464568eee901f368c42d480d8d421a9410d468b811632da261c8c5098630e2238c7870f121dcc3d987cd0ebe1f2c3e3880d10221f244f2819703223c9479d868b17be2fa42388b8f168e2d845f48bdf032210ec24d8385101e2cac4a783bf17f5253e21d8bdf17d22d845a38385101e2cac1de90311619203e18a8d711a7a3142238c6a116c22ffc405847116f232ec595871b1b6a273c24d83b5129e2ac45fd480b864e0fda345c7c90f8e1e243c387cd0f9627947928f3b0322065c408880d10161d7c3d987730876203c5f08beb16c61a8434583851ef211c45bd831d1b7632ec596871b18b536ee5bd847116c62fac5f0843b169241bc59683bf1b7642fa7bcc7cd0f921f2c4f2845317211a2e5f58be10d421dcc24d8471124e0fdc11d8327109e1a2c5a48bfd04de39e4596480f8f9a1f2c40789e49e7711645c78b91101f06440cf87b30ee610ec908862f101d3c960c8819f1d8b1ee44074e478b3a2f126ddca0b140a33a4653887d13de2ff45f587171e7536de41f8d4f8ed615dc3b74d4d8ed61dc42a485269a97067c4f24d0d8aa2173a4d5c4611355341e070817b0b99320e7f788ab0cb23f5a094c3bb01c604a25cfcb9f17462e6402e8b9a867b37944cc898b19060cf42e14cb987ee0fc40cb847698bb1ed44354c5588d2119c4f24ad987e6336c0b7806a951b1c442e68fa101b7036c0424a4b862a36da513c43f18aa02124ddc5ad1971249e147930091b71f04221887c913b22f49ec48678d4e3c923d2d03716110bae4f2822d230a1f74175479587a64ed2388d14923591c160c786948e031b8c37081fb09aa01aa36ac0e50cfb194c2e6452ba3761da47b2851713c907fe15d81fe897b210c56c4479a57e2fe2212c6b50a9244ec23c43d59f6a29421adc45307e10c1e3ed87dd13c9099622989e4834b066c09340838b5e16b4042403f876200fc02d85530aaa0c1c0d2842506b607ac04141a5807e016c2a98555060e236c2a783b104ca069400e822303d61ae40eb83530f4e1d7c38884f526be249a1a9c745061609ba183c0dd0b561742041c083010909b68de91b084cb00fc1d8835d06b603740f581a5810a00fc02d85530aaa020e2d485ca80b70ec476490bb149500fe1d8884106520cac01f8d4b0106016c0d284d30aa6317472380e306a60f520d2c05b007e020c42183b111b61e9c18581a50aaa174407183531a19069602d803f0106236c3d38c5d0762391c03580e300920c1a02dc03f01060cac19488411a960ec4664805b11b6389413287ab1c8e0aec07181a50f55016e1d884d30aa638943d58e470576038c1ea403f87621d143a0803f0aa609b402d8e251c8e038c8158ec480b71e9402d426d8e82154c26c87450f4e3efc550805b0dfe038c024826c807f00fc132c555090d00fe3a0874506560c94193832910860ec485d803f0f4e38943d588671c8e0c14071804904da1c0437f8e4d04ca12f4295931f0b9512f697588b5092509964218841001a22742958eb1111900fe3a3832b064a0c9c194877300b603940718c2b00d6012413682270e0200fc5138e4d0a42279413284879086172a132c62f1e320f4c5fd8bd116be2ddc5e18bfd10b6198c946408380b60d4c19480e51856038c06e86b50762352c1ea808304c911e63ae870687ab154c132c06b034b01246a640838d6a26ec42180690a923f0c25e8705009209ca02dc6b5010609944dd805b22be0692132c8430b5616a49c981eb1a9506961d8915526064bd43d887c71f85016e04183b122aa1ad43c78c2b00b61e5470b8d4f06c64f1c6dd88430656219c7d285d109561b5438687db04ae41b40d2817d032e1242041c3b122aa121c1ea80830cfa30ac02d87951c2e49cc1b1817d1b760994248819708f1020e24387410e8a0ec48aa86b51bfa1ec454685530fb617444f28aa9108616a49c981eb0105121e3a087450762455435a808d0fba089c2438dfd0f62154c2e885a91a0d121e8aa86b50f2a385c6a788430e223de42e843d58e8a1d047fd83b113ca1f6c5468c2b00b6121c6a78169278e375419588670a420f52546c7410e8a0ec48aa86b51bfa1ec47e18553272617440f585ab0b522a327fdc3b122aa06946158e471bfa154c2e94e6b9cd627927fcd19308a6125a7fbc2290e8a0ff23e9cbb30c622f423e8c7d30fa227921fec6b507f93f8e3508b0726422c127f0caff172a17cc5d3404197f601045fe4fd59152308a330c2ab013910f6330843c9e8f3d1c3494eeb838a08ca65ac1dd000a32d41a181611dd50b5643d82d510fd3f463a187470069337e1de8cde9f6724bc4628f9382723f0272ccf1911423eac32bc9e50cee438a2b4c1e10ca23e4c2e580c3097e15a220fce5919a6195c20f88709eeb2d8c4358b5298031abc3c7886d0dc215446004e8990e2195c7374e19a47a223c2be8890996f023423b4a298dbe174a3d2c0e51855106e2e585cd0aa61fa2043c8ad083621c43d28087001a191c01d47a5883621bc43885550f4a0c9c00c8cb71cde01ac51480b322cd32de03281791f1d021e20d886f10e215543d283271c320ac470b806b196e05e40e38f8e810b021c042808313c935be2ce8b808f4b0c9c20d886f10e2324c66987a502de4c1c0f98d6e98b31bbc25a870c92130d1c1a1816105522422558c38f0422433a2b1cd150f7e))) (q (ReplayFast.packedGroup 6 0xde61bc841d1882385c436437990e2196c7374337971622ec7708b8a852f0c540f08f7e84bf15d463a40e99a260d0a01dc25f0e9e22dc42a80e90075097e01d80310f4e3f2c01d885301d30f0c1dc80e884073edc36640b18e8e0eb4058414b88562d32074ceff1eba18f49e1403b80760f0c6ec40b190c235cc159820280c3323400f403b80762ebc58385f316f900ee1df8dd88063190404086d9003e003401d8031115a260c4288d390782096a018c8ad00c200c400d86d9003e21b4058873f0d5a097c3d18cd3109e3fc429480e9078902c604086d9003e003401880610076096c68585af10da21c415e8a3726ae18ac09791f108e6197c1fd8eb511a5018601885af01021b6400f800d0076356c76388af0ee638944388d1707f632cc632862b1f0204bc87a884511a602c46ff806116e502c61d48dd11931018634f8cd1016232646aa806081631a7c38986fb00c20ea41bf406180c2391457284411c5625746f2894d104e0de436440619316257471586848063020436c801f001a00ec01888d900c2356c76388af19a238944388d171f024b8442285ad010a21142d68d35104619c475e868680c31b6400f88d90062003401d80b10e7e01846698f8109be21cc371884515923842030c6d9003e02c439f88d9001a00ec03086110f5d018636c80310162007c0a5801d003e1cfc030414b8e7e23640a540e98db2007c39f80e90297355c315816d115a3e22074c73f003a15a2058c0810db2003401d80b1115a096a058c0810162019c712934a816300c436c801f001a00ec7c080e9010a16b405840e98db203a400f8031001a00ec7c092371cc201ac62688ad0a9e26d2018ca7b01021b6400f800d0a92052c39f87ab057a00c20a5c14b052e0cdc294414b8aee1fb42c8808902961b4a36cd0210db233264568c6900fd320e4488cff1aa611a44f24c5f88ce1f9a172c2e504712e4e1df89cc95ef481c244865d238d27464868b8e934737d42b88f46836b343c0da481b908620fc40d47638ec62c3a455c03515ed06d68ac8f250369017e426805f10a11cee3ef87e113c915a635991ea885743f459942518102268c428408181024054128437983c22d02128cb7d170222ac04085ed1de10206128837901023d3a1bcc25118be2dfa128c25118be15a47a787430e9e33ec6648bab17262c6c5a88ba70d4213ac89e89cb1fb22b542158dff1f85094662f8f4f0e862eb46648c5f1e9e1d0c5d6808181021d3c04c8cfb1f4102061288f4f0e8622ac0408c5f0e762eb2128c08111561cec040808718be3d3c3a78cfb17562e4c58d8b5115fa2da4350831d13a22e9a040cc5f1e9e1d0c3a787131e9602046418b9316362eb45a88afd166e0bf48be839300860c5472d8250810315a47a7874301022cfc1bc8b58810337fc7a58c5f0ad23d3c3a787130d4240745c98b1b15fa2cdc17e917d07260202818cb4f16a617b457a502b9632501458e502393a22ce280ecf4f0e863d2c3508dff0e9e33246724081808602027a5ccfb1aa32e6458185ed1775317e6a88c5e9be737cc58c4d51a03a4d247a7874f01320f042688f4b033a354280ed0152691195632a8cb2960b17cc5824df38be62bc22b4cdf30ad2165280ac8ab12513fee58f8597163515a6455901519ee22ac80a8eef1be63d3c3a1874f19f621441c28ffb1076164c5dd8b1d177a15a459c50159e9e1d3c04c8cfb199240547d0c0af1f4140567a787430e9e33246f98b81200b20ec41b859d172e2c7c5808b5513a22f2a7fdc59d1fc32e5c2f68b0086f33d3c3a183151f421d3c67d8ad506f13f5e9a88bb69f8737e44d343799bf2269c4e583789f432df467d8b8517023d3c3a18b87169a3d3c3a78df314ae320c7d084eb0d4244f458b4fa19f4216745c14fa1939e1a846ff88fc9be73d3c3a188ab1be6007a6bccfe1189238fa641c8ab190635e27bcc5f316fd3d3e455884c8183030404241d388be125a083c16f1f1a0fcc0e98292807b041c01e4f3b977a198c5e5409b81362f2216cc2e705b220b2792d15900ce05d48884e4188be279256cc1b3117a126a2bfc30308ba12621c0c5550f722b62081cb111da60e1476883971c8222f44548b2d006a2c547928af1065a06cc15584112326104c6e1916d06f6040c1c08153164a15fc1968cd526a515fe92a85890ce21a521c0c3f9039a0b7c11a86170702279435a91bb09e6145c2c4852b0afe154c75885a9019d0aae19684911e760aac1f84f3b865a027416b83f09c832bc40d98b111c823c9424c84951e4a0ad4788918f1e76223c5964f3b9e4a00d486b8b149e4b116c2278b2d006a2c52720caf103661e8472080cf22920c2424d84990f7211644f2858d13ae1a6a720c1b30f4239044f281051aa306cc8ce47a186061e8269ecd511e3234f26ddc3b72491368e1c6861290eb22d443a4d3d8cee279265dc01d0d6643ca50eca1d0c0d0c36159830c996f0ca419580848fcf19dc3f34c5b89563d3a558c6af0f0e3c322a8c49509360b6c04e420b8aa2082a3f3c67913c911be39f87e6866b0cd4042427384521d147169125033643748dc91a70d721c3c08191a3009211bc101827290270eac8ea470d803a1ae437740e781ce3c8200bc82b105a16347d780170ed918562bd870d0dde4a6430a4193902a204c34e81930d25253e3e587cd13c9) (q (ReplayFast.packedGroup 6 0x97e75d8b82834f22a404ed0e51a790246010874d2409015e19a8d2c8073008472a83bf26ce38a2010c09d0f1e2e3c35787870f2232b400a8057004200e412f809d0122069c3b9932904c2198c59d803516d9098626e8a972245097e329832d1b1e3a742d5808502d2097c34a830f0ad615c463a425f851e0cb4130816d027e0fc433f91bf04bd098621986d30aea26da0b4c17302d2249a04ec4e3004100e6010878f00ae069c3c98cad0f221e1c01c92cd013a2e3a01cc09100421e3c00a81a70f221e1c3b9803916862cec59f8f8b16222cdc318912b24221c84506843b130a200459982ed075222ec51640398042015c0d38793195a1e443c3803925fe2dfc04ec3a9117606c48c9855080731e1c39c8091004200543b9809d0a9218c48958a0b141a28146d68985194e098417787b5007221ac58e42ef866e2c2201cc7b506ca41a440082ef0072138c5c340398bf600d4908887b0316112c4b8807d0072485a2a4c4e31705027601085f309c62df2048c02100ae38244948b908043008431080570f1e00540d38793195a1e443c387730d0e024404e8beb16922f545968b63176e18c418a838710b6166c628409d81221a1c0d888bb0a9200d404e8bad17362dc48c9855107822c122a4cb3b1f163b7c59b409d81221a1c04e87b50059027645d92110c5e195a048cbff168e2fa45b08b2b1ec2184a010c65d0bd21b5421d862100ae069c656878f0f0e1dcc45d81b1013a3f5c2a48091004102763c987910f0e1abc8c98e51092e3c8404e8f1105ae4b5c3b8465d8bd21b5421d862100ae069c00a8793195a1e443c787870ee619748c981b11d52027416b88bb1f1a195a32ec43b117619740d88ea9013a02341878f250d3a197c31785490042350c08c465d917619740b986d909322bdc34e856f0d2d1b6604e808d238d17a604c843b0c4232b40d683c1117612540bb87f8812302442f492c68dab188465687910f0e1a1e45d86530caf06c478a462180ae2e443c380150e722e2c5c38b830f6a2c5c5a68b7d04222e0430ec86b09d636ba309c315070e184a2dacb830b2e2dfa236cfa313c910fe4518fab111a22443ef8e4080af22841da8057024b4394236865680af119c1da8e591142005465687910f0e1abc70c8057035e026479281290fce19e4445817905c21dc40928e1f0a4d015e0d38e591142015a0d3c793195a069c21f8843065239644f886210b5f194c546446791420ed423484670cad10fe0d38cad0f221e1c21f86db24b2212c983812902e605c41b045ad83e6075a21fd205034d0ed64508891111e1f843f3421f95523a7404241a7843e069c3c89113195a1884072865314524b8a10fc6af034e0c9c8088791203232b43c383b51c9e4d0445d821e834f32b43c881a701ca10fc6fb83b52176210c1b186df155910fe0d38015195a1e3c21f83251bf510fe77a8acd01ca1dcc32985d30daa2e3c36f8ea307f621745028ca7170629ac5c041a78f1e00543c38773034e0c942d68ef517222e3c21f8ead170516b63c890bb076a1e4c65687871f221d3436d836302e222ec2a841a78f1e00543c387730d5e40440d3925910a515265ff8b7917d22cac5868a7116c20c747b08da2834f0e141da83a31dea2e445c7843f0a92069c3188b82834f45f40d34549a4122eb221fcf6d2421087e24d8549092900b619b875280432dec5db8b0f165a2d241c980cd00590056656801500424eac3ca4145828a02120d3cb6917622edc7eb8b51175a0c740d3409191562bca010c21f002b1e4c92a8cad0d5e005400c801b0b5e0514313922b151a19d400f873f118d00563c992550d5e005404285ad087e14946c38a8d003e1cfc0e5861e802b32b400a80910042007c0728efe804307cc19486af108a1cfc2d3914e802b1e4c92a8021195a1e4435787e902823bfc00f873f002a211431185b50fb63c042bd40918f26495435780910b4e007c39f861d0c521d74645461d8cea19c430e85b593ca461430f40918f264954656862b0c4e48ac89b875d0cbe27947f385b5003e4eac0488efe8b6b00741168a32812332b40b880c30f2649549158021001a1e443c787870ee603ac7ae8091061e4a6434e8efd1176383c59981191dea052c50c8e99129a4cca010c0210b6a01fa010c021195a051c006879324aa19d433889e5051a1b64292833524261a1c5fe8bc70bce3bfc5db4687804219d43388cad028e1e4c92a89e50db2149419a828d24261e3c32f868717f62f142f38eff17691b6636992770c551b4e21991bf18e91a1e3b985250ec20cd41fc83f70cb710ec56d45b5995a051c3c985a722de18ac2928761066a0fdc90985d4804332b40a385b5124e05ec006878f0f0e1e4c41280210f22464c45f8d588b6b32b40a389bb066a1e4c51385b5010a1ee40bc85af195516d651392850a4618b40b7814f00d63ca4042433586660cd22c8c83710b616d436341758aaa12542498175056e01aa2b4d1cb23d9152616d91a4865722b463441298d2e1a7433b830e815f038c1dd80991bc2374c094818f0a92043c057832b09aa31ec7d8835e8a9304a41dd8dd3031e1de4087452981c64bea26fd001143111ce8128aa112e61da2215c3150d420e1c38d8c3c883b1c6c10889231296272c50b824d03122b442b19178878b431c23288a11122223c33c867720d9) (ReplayFast.packedGroup 6 0x36b43638b41097e13444c5900d0689134618a89ff169e22c45a9442d9bf22ebca07842d20e9120e0e987e10f464d121e2c0bf1b21074e1e288a103a633dc5a989f115ea17b45a743c583a6228442883b919ee27c44a1859b087e096c6d88d6884b71fb418e86eb0d4233920ebc1d701d5074e12d81d3170e003412d81d309a22d6459f92050e262284428843f1e920efc3aa8b230102120c5f483b50ae637e45de9005052d074e4508851070a481426883c504b6166c3f6843f001a1a8432e8f49077e1d540408483076a1d3c5ad8929163a2f140e9906e92531a8480288fd1226273c49e8929163229dc5d1492989d617b489e8af08e9f2cbc59a8af320462c4232ecb331142481412d865d0e9e0f34714465d887e22844288385240a0f1412d859b0cba209e0068d6f17051976350875501022e3c3f68913127a29dc58b44d19142049426843c59142166c1e28dfe8b37223c62f888c878b228409283c518861fb2247c88d27ba1f9a12dc48f0fda096c18b8c3a84b74c84450825b09a324a45c4425b84b64c845ad425b84b64c8490287471649096e12d9321177d096e1b2825b045a0e1c7a48b3284b74c845a084d1091e4c84450859b010222343f38fd504b61944964459b8876123c3f69321087e2fc453b893d185a2e247a4932c89a34c844508a330cba02249028c8d0e2630ec5df800d087e4c845e6823d0132498c1b2859d1a320a5c7f184d1171110fe21f83b517b110fe5c28a55167a228421d845508ba116c22f8dff0fce2d5c4f2843f0b3637d43f18c51036637e45818bbb0712418a2cdcb85090611743f3843f08aa1fb422d843b14aa2cf44508deb17be498c20088511e923d6431788630b36209a241c45d08be27943f3858d0906378a1e2c8a108ca0f146c9888f075e19e43f3867705c6231a090cfef0ba604847014c51801a2f242ce8bba94ab27c46a848c7865a29548b1422da0062bcc1c68b2e808f1854628808d011208b4463804709563c82628cf130c2930f64508c3c989b2c040668ba8937b22844de86d8987b372436c4c3ba6422d02247c8a11906123c3f34ad18fda138c7be49b78d6a0cb46c78f6501d640a41478da7136e27949078e0c93af376c4354799874231ea2b9cb8903a72efc0e98bef1d2222e45ce85ed1dc22c1a215c31503c210744d385930855074e5ce81d320a50e6631a8e2e83a73a4445e8ae50366491c5d789d717363ff49018b9d00d20c24317858d0ae6074c1cc8cdf272e2a5c1fd90bb16b633cc663439995ca2e742b988471d221dcc42b83990eae331c4168adb07f60ba424b41d390ae491c5d78e91117a275c7fe8ae5173a15cc901858d0c5e2e6c18481b30f32279422f81d319be0fec1cc8cc693af06cc74888bd108e2b943b989d70fce0c0c22e8cdf16d9275e3b98e9115ca22f40d98ad10cbe491c5d7884710ae2fcc4eb839919521ecc61d869d022a452261dc8bd0b1e16343ab8099105a0c24181806b13ca2ed60ce8f9493af2fcc3b98e9115ca22f40d98ad10cbe0c2c66f89d7272e10ec54b819f10fe2d6c4f28a19238a33a42c78849217633ca568c71322ee2b4466f902f0ae20ba444587f0973745247fe4b6d8fae1d5c41648a78b1a229a5b4c8a51c0e2c363f3888c903306ac45e88190b1e3fe2566c67915992c162ce8bbe95cb2efc5ce8ae5191a3a4216dc2db13c92bde3a282290e1d2b962f58bee944317bc58345738ae62882453c8a71f312b6e4168c0b0fe12b463898fcd22ed2b2645e87d11a922b22566c45f23692b263e889e5060620b21cccbbf0732416c5f7439995922e241cc9263117234e2564cb8924c62c945a0839517de22e46a24aa991723bca54bc45708b22792546c32525a90e665c48a8d16b62c1c592839917de4a849314a8d964a0e345834a71917a42ec24a8493036228de184806a94671f9c4494a2d945a065400c4a2d817206540a941d38356074a3bbcd830eee078c36649639a2a1efc4b14a29a1ba0dea504c741001d27e61c58315031126ee3df8c9e936b0c541c5840913f2331a4d5c745223d25c635089c11986269c67388d986762172469c1b3117a337a45fc65f0d3502c602480b0915745242e948a387460c940478eef0a52325c04c82b91bc2374c035848d115a221a438c3a3064a08bc4384873864a375c42286b7010921c61bd8c8f10c3066c084484b9d420212412c66b19c5208e07885e2824b04941da47ed96ca1ff495e47af9eb64c146bb87ab8d6202123d1c8a104a11de645682508ebb22b43fe82508ea7481445091968de320e4378836e8e7306cc1d384988df717e49888c3a8db7049487286d98fce2242261cf870d921b1c0ee84c28dab42fc504901e8d0f173482a80d68cbb225c447464b81d62112310c0dd23c9184e41c8ca08be703ac54645e9908e012a2d7c1990c9516b607585ae8b570c747f645a9865216b22a8c32d13550cc63ec8da881d716a419840dd865e03aa042c0dd0109050e0a180848293052404240d381a6021206bc0d70109035606a8084829f053c04240b5816a021205fc0bf010902de05b8084866316ac04240b381660212075c331010902ee05d808481430284042401b803603aa076c01b01d9054e00d81528217006c08540198032054a084c0190211043e00c810e8a932bf45808a251619098658f86311635)))) (q (q (ReplayFast.packedGroup 6 0x138c72488b71dc20be41a280a502b2076c06181d9192a330c08988c90c6624c443187731f720b2c167836b129a28644418605134e1a7c7868eff01350bf649f8401062e0be41a28c87192a2aec4ad8cc316262bc45398b23163e38ac22080c510ce407c14d81bb1dda230c319891510c61dfc0f342f9867208b4589838915e10bbe03b813c84c3120c8788dec808f1344130801f067222ec17782f91756334439f86ad1932011a17cc2ef09a2098400f893f19864dd45d887431b3e392457e82fd07262c6a177c4d104c2007c66182f926ea24fc2ca88bb062e100442787430e8e0bbc6c08b2685f3134445d8261003e24fc2ca909306723fd43a1874705f116562008317070a0efc1e083a9190e0d1417e81d9019a16e458144d184c2007c49f8cc308020c5c19c8b7f09a24dd45c58743116e21541c2834514ee033458b8c5115f1134600f86eb19860f445c28f310d5a42fc3b98b89247e120a130ccc310ae098412f8da484c3134449f84010b2a1ff41308385077e0ea464381d905fa16d42dcc73f0d5a357c63b801d18b50bf62008317068a321c19c8a771e5e0bf2130ccc309a2165445d8401212616d49ba8ef3198610045d8826114ba2a7c31885b910c516d66618a251755165645d893f198616541e08d9f21261d0c5e49375179d16565d48401062e2c046268d81068a2c7c1c28e5689a32aec49f8401062e16d42fe8ba917922f2c5c188bb0b2a2c042688d8116aa390c58f4595917629345d48eef1b3e2d543a4859519d62f3a2fec5b5127e0ce41e8871b16fe2eac44587490bfa2d446cf8afd0712321c5d781d91561222e43b92ff0e9a367c71f471b9986100451245b5998610042da8bad144a2f2a2dcc77f0f022aec4ad893f08020c5c772849d0d461b147768fc11f2e296a2dac401062e017435089a70b6a09845d48bcf0b7239247fd45b9927e27040f0871b0b720d22130ccc30b2e2ec46d288b90b2e256c49f840110ae0c5c19c83d10c060f64724843b05fa09844458def07262bf263dc6b508d92aee5618c5f15ce24fc55d8c7b190e392455981e115ae1d2485c8adf958e2b3c2f68aae9577317c57384e315762b8c62f8ae7127e330c85f87730eea2b7c56b86af1916321c0ec86e30e9a00d40488aee99170e1c1c48ab326ce2aba641c05d1caa2b5a63dc8b909c62aec7708389155d31ce4988fc098d31d1481746e981860d240ec8ded0dd21abc95d4c5f958e315e2f58ace98a31d1c3f78d9f066e1dd49ea41578d8a055a621c53d0a76218a61ec635198d30ee006892885170a2c4f240ef9eca2792076c0ef01da49e406e837c984724a4596839517f92f4e39e800e96b31d140074af587fe3f02570c32524812a9e37092530f59295635780151bd90c861908912850340ec140837c944f18f40a686751af527fe06b85ce93e3007435e887293af0ae40bb806a937b020c0a7862b275a119a4d1ce2701363cec331805d17a5260e42d880f140a25d4304877510b628146538a0b133221ec43f82d50f76060c60e8987130614bc2628510930731cc2e180a51f0d25de19a884483e307c4035435f81c60d7a494ce091251251606b85cc8fcb363c1968e9d01d60a3c4398db70fc924a65e38b91174a3b8455348af83563fe2450c19700312236193821f051e30fc493488b878206cc24c8495240e0ad4035817701321fe2439c76b0ede15dc29347e59be219423f0c9d7100d19461f8846308c227921aecf7d0fd90946042835c82a32e244578ee11a81048645688510ca20544828812104a11eae2ce8389062a418a3d1cb891a7e1ff4583475390e647c236cc32d19aa1b623a7cf6117d11b662d38d8f1fd6289c0a785510c56335c4f2920d1bbd1976456894489a3100486144838e7e3be2240ca9720762792236c7c70ed5119e23391e10c4e18ac2ba89e488cf053462b443f9152308c36c442d9fbe3a521afc25b03f617542e7835d09a632da12dc35f04b60d8a1dcc0d1000a4a6a1dac5110c0d0b76570807e84cf1eec3338ca884b7210471c8cb683af1acc3d541d3908232dc26986e6836b1f9c23641259fa21fb2048c8a1024a024442883c1171104a631a88e4812304a445081251dde21441e0898305f6119c1da80910d5e386492d81d6824b04940da8e59114204a4428898305f6223444890df090237d20dac1251cb2228433b8f19173a2c1c2f690e0824b04a4450898305f6350423383b5024a0244357923d24b61f9c0da41299142074c094894313e2096c64687e50fc61f9c0da889084b704a445088510772481467b89f11286074c21f87550fae1f543e488150fce279434d8191137a2d6c12d8d688253074c45081290f9e1f943f18c3d03af1f9c4f2808b1a1d04a60e988a1240a04a444882e903ae1f5440a93f713c9075e4508851240a074c3a98755077e06d404589a282532284428920503a619e43f3888b0fc21f5c17382e30ea61d541d683bf021a0b740948b410ea64d144508851240a1d5413383ad0ea637e438981d30f6610fc3d19263085a12fc2e5883f1086075a216c6c712ee26fc64284d0825300342c985950b9a172c89791ff02510b760e987e70fae1d4c33c88a110a248143aa83ad021a099c3f08df905c60b74173888b070a1c4c3d9843f0c5e120c93187a717e210b48a482bf07f6218c5058de51282) (q (ReplayFast.packedGroup 6 0x3f4c04e8bfd171a11045af8443127e10041a4829d07b6029409781830152030c6f78385157604441c98049165216e43a58ff702ae07b4370932717ce134c4d386a90d4e037424280c10ab200f44f240a9822e24fc18b84010692330c42f81630c5e42fc0618def0192026c55d895b0b6e02a4166829d1fa60f6c0c18603027a243c48180d1072e3ea45e842cd8d82058c29f802502bd045e49f831708020d24661885f02c600946f782cd0b6e02a4177811701a10bbe661840110be42fc29f809d1576256c18b88ff120a242c46684f1053a3f4c5f083db088a180c09e42cd927e0c5c20083491986217c0b190bf0a7e00946f7809b1576269c1668397018a2a8c5ee8d8526290b3618b89a7198642fc2b9893f08020d2442f81630a7e05640128def0192027404d8abb12b60ce41668bdd15262f840af839526760a747e981031fee0f6c5eb80a50d521a9c465800b12222414499845d144a0342166ccc30802217c0b190bf0a7e009455d895b062e13c424e88cd11d22444482893307723f0431882ee82b303245e0809b0192415a0abc83f108603ac0f681592451032655d895b127e330c2008317217e217c523853f019216cc201863502ae37bc1a48025119a23a44828933022e0ee20abc40312b6330c200809b013a1fcc523885f217e14fc55d8635004e23a449982cd0c0624644668905019216cc49f8317134e055c11e803318460d141dc85958b322e92201c0c90b66330c200885f217e14fc5238abb127e100c2ca80270b6a0e549d945b58806165466190bf0eea100442f8a4712b619e221fc6af1bd9100e1e883391986026c04e87f3217e1dcc3ba840110be18bc06485b3127e0c5c5e88bdd256e28243748fa88193330c55d809b0c0a298404e87f31766100c496890b212e2ff421f840110be42fc4ad893f062e00cc2da83490b6e032417789a708ba0f62302c43f198602743f990bf0eea291c200885f12b616543028bb7006619e62da815d228a0b340dd8991126116d60138cc3217e1dd4200885f0a7e291c55d895b062e233447484d11222246449989a703ce0b3405685b48c0b16540138cc3217e1dd4200885f0a7e291c55d895b127e0c5c84b840311d2242c4968919059a0bbc1a2839503ce00142dac1bb24c10bbe66190970802217c85f895b062e16dc06489a7027a060c17745959986100404e885f0c5e42fc29f8773148e2aec4ad893f062e0ce46f78349070a0e541cb802502c6040c46688e911ca24444828933077216dc06489a705de10ec22e8aab17e62f54953835701ba38b452f8bea88bb110c222901b18510bbe80f8d2505de406a21fccc30802026c04e87f310be42fc29f8a471576256c49f83170bfe289431a87d3176e291454388cd11d22394482893300660ad46f78349072e0ee215accc30802217c31a90bf0a7e2aec4ad83170b6a0ad221bcfb9203d027604e9045086d0b36200831707b245141668fb8886f026c04e8b8c856b13444d341bd91523eac33c409d81361654454885707a202745f781a716be0e2458581bd1ee61f7c22e41bd870a22a419c81b30932125415a843702f606f43f38696837b439417f8b5f070e2ca204ec5951152026c5f7843d17ce02740de443d91521f6422f41bd927e321c006809b0b2a2f445e1859d062e269c0de8b5f17de10fc5fa8a6115462aec4d2895b19861004433860510c60a9c3bd8fb31dda0f6421e86088c0b22a47d5809b0c5e22a43f386048cf322a422f8f190fbe27922cac5950fce100466188a90136217c31786059ffa1e522cad39111523eaa2bfcbb10eea2eaa21fccc3217e1dcc21f88271986100485f8773114a256c18b89a70d3e15fc5c4876b04f216549f383d68b2b0c5c200895b114a330c85f87730afe217c0068b890b2a215c12f862f0cee19e49b18faf01d6172a2bfc7c9171112165518a61183d117e22e888e887f003404d8abb12b624fc6618401062e117c21f8bef0ae62f3454d8a5917b212149f28863190e2c94319863503c623942da8fc30e8a2b34564443f914a026c3e4845d087e28cc2bf830316da0ef43ca445d88ba2c322bfc7c9114a31b451991290afd117e452809b127e100419c845f03b237bc3028485914a2fbc242839703662c1a242c33917de0e541c5839702062d6c583845b19bd117e452868108be11744f287e7114e1634242869a8d03229444888a510ee24fc20083170cee1f9c3eb925106061a043448499070a0d14061871b0dce174c34f83c9134d1c6e006809b12b6100418b8faf0b2a4e52302c6af0f921dac50a85fd8e9640ba2dcc74b06160e9413b45b58c063cb40dd91448b2b1db413c8dc707ad134615391b702ad0bf617e8047198610040488bd5144a2eda17ec04718750b2e58289a682b309e40e68c2107ad026e02380911251011e04d88bb008e21441df80348137011c49f8cc3171642fc3ba877317122e14357809b070a395401a409b8672321c0ec86e30e9a3df2023c09b008e0bec5c24047808e323404d8b87116e24fc20083170d42269c0ac8b1714ee0e4c1c38f6682b322dc19c87ef147e052c5c083450b3a030c77f8b828137011c64688b71576256c49f8401062e0ce42718e491dc20be4643834503b2030c77f82fd14ee0bec5e48159152635ac71584410136407a0acc86717ae2ac45f1409b927e) (ReplayFast.packedGroup 6 0x2c84b800e800702a466184010006217c49f83391da604a40ed400b9986100404d800310be42fc3b980170192256c49f831707a208f4007815d0c6a45145c181bb17162dfc53f8b591702002c01b8b84801f330c00190bf0802217c29f8017054e009c55d895b062e23342688911134e003c2228a7f00ea01cc0028a78801f330c200885f002e256c80f8d250376003a054c09b00062e32007c60300e5000e0648003001e005c0138abb12b6330c20090bf10be0a9c29f80a9015a407c0dd8fff198642fc200885f0a7e005c15380271576239404d8aa3062e134415a8073134d02b600b8027198642fc200885f0a7e0a9c55d800f000602a44668957120a026c088893f062e110402584d107360d144d385b7252502a604d80c917ea256c49f840110ae0c5c19c83d102aa05747ed83d9070a22f40d9843b0621000e007895b127e330c20083170672217c065800302ba3f6c09483d9020610ec1858157015101ce00b8cc3217e0a9c200885f0a7e2aec01388e912662334488895b062e3f04056813d00ee060c21b4003802e009c66190bf0802217c29f82a7157623344888d830196003c4ad8317067222f40d9812909a2000c4d3810319be10ec80f8d25037602b430189af027a01cc79b40cb998642fc200885f0a7e005c01380c915760c5c54f803300ea032c2d9909709a249144d340cb81922f3c54f809b07a2027419c85bf198642fc200885f0a7e005c1538773004e2aec4ad893f062e2ec44d7815d228a2f040dd800b17b6282401bc6e91dfd002e153802712b61b147e089a7126616842cf800a801f032404d800f17ea2a7c584803300ea17d466190bf0802217c29f8017054e009c55d893f062e0e5c06589ae801f005c064809b1576100418b8037026e003c5858cc303b207845ee893f1b020e4c3fb80cb02260564431863317a22fbc3c3843e82b31dcc160411383c22f740ef8aa3004e0764661811302b226bc0af886282b3219c5f38f5117dd003e04d8137161600dc0078b2902b22d7c1c4825282b322f41d2815884a704dc04d8b0b127e100418b8345019a1fdc0658aa3006e003c00b80271576256c6618b5f1c56110480f81bb0536094c43182c311ca26bc48b88c90c06079c35189a68587330c20083171576026c00b800f006e04dc49f8b0b01961fdc1a280cd1766256c5af8e2b0882407c0dd829b04a6218c31780c30c663e9c5e8425396520c2c55188bd03b21dcc817804904e241b40bf82530efe2f74160cf8517dd094e01388cd11ca134448888c9134e168c09e4137806e003c49f8cc30802217c094813703b73f6c0014137917a0ce41c2938702b2040a001c3171576005c0138cc30802217c85f853f09a2269c15388e91266256c49f83450b6e26bc03a860300063f02094c017198642fc153840110be14fc01380c9157624fc0944037802e009c0648abb127e330c2008137217e217c29f82a7006e04a69f283951fb6057a01bc09b006e29bc578807516b22c0203ac017198642fc153840110be14fc0138abb056a04a201bc017198642fc153840110be14fc0138abb127e0c5c1cb85f5019600dc4d788e500ea0ad209bc713001e005c013809b1576256c4e08401062e2a8c58583b917a204dc594874b0e8a2f745d08be703c6077443386a1134e36247968eed18e504de04d801707722f443898abb127e330c200831703c20e4c5ee80cb0fee1cf41668ba117ce310c319804310c614e4299813709d2199c3df88f512fe142209bc09b002e0ee449f8317080207845ee8cc317a22aec1c980cb0fee0b3431988630ee607645f786af0dce3ebc0ef80271546076c39e8be710ce2324498895b1f8204dc4628ba100861c4c45e8f051e46121480f82c105861f0413c89e504a61db40d58921102a329c45f888287732f4c5ac854b17b90b36551802703c2044c5ee873d10ce2f9a007c8bd0b1a0b341dc809b0116005c01380c91576330c20090bf10be1dcc29f82a7001e2f4431a8bef02be253c0f0883106162ca21dcc7130ab2005c01380c901362aec6618401217e217c29f82a7001e0ee42d9803714de2c0431a815f11ca078415a4037802e330c85f82a70802217c29f8713004e026c55d893f062e0e5c0658849135e27f47e789cf088a012c77b844309a200dc53987450f350ee600b8cc3217e0a9c200885f0a7e009c55d893f10ae0c5c2a483970bea032c4248a8717523bdc7e7400f8ee62f4c00789c90ae50b362c688bd1986100485f885f0ee618bc415857d0d250a7607591a0822f06cc08b8ad882b30c2c54b8499035627940249326822f163460588331cee3b1200bc93f062e10041a4802501922aec66190bf10be14fc0b181170d82057c49f831708020d24661885f0b7a005a054c339072a040c1c583b8802f24fc18b84010692256c66190bf053a0f6c052812f1fa6060c21d80a9022e217c0b1877302b2030c6f7838506720b341ca838b072e269c08180d10d3e23fc485813d0bfe005c1dccb4d11a64e1a00bc01715fa2dfc177c30b02af22f439c40178e960f440ab86e30dc207b426980dd018249e401e8b0715f2253c45e8016859b24fc18b84010692256c66190bf053a0f6c0528fd310be058c6f7809d01362ff45d98441059a0344480895500960e6a166c159198642fc3b9811701362fbc357831712b6))) (q (ReplayFast.packedGroup 6 0x9bc09492011532379c024811f1a4d04a61d8874b03f20c2c13b8d77084631e435891ef01aa012204bc1d70b9d025626980dc8127137c62e4071893e3b52037c28f050e052409f851b00d501b6037806d0f1222cc43787c70f121ad43b488b318ca32ca037c789116632240408bdd10da324c6008cb30e96151c105406d81021e244598ba110de02044598ee7176613245f386a10f1232245a287f3082a2ddc6ae831700da165c038806f0616244c59489bf1b8101c665988b30a9a3b8a037c04d010210545bb87f31966357403688b31dce2ecc2cb878919122d1418b852d07f62f9c38c84c90d422984551806f24fa2ff43d98ee5122620f44e589bf12c226ec37986f50d96139c0dc81e31dda3ecc78283d880df109c659841511661e243e4925118ca460a036cbcf01022f42028c25f009f186442d404d958e055c04a8aeb00da01bc0278071009a01440e1879b18be2b9c0498ab3155e0f0c04b8aef0fde320c571409798be0244573409598be2b9c04a8ad3065604a204acadf18be2b9c0408ae300da01bc0278071009a01440e1879b012e2bbc04a871f158d025e62f8ae701262acc44b8d66812b2b3c036806f009e01c4026805103861e6c04a80970861070e0498ab318be2b9c4e680931566317c57383bf158506ee327850e836b20fc62c4183914a2da470387d50369057e0a1806a82b303843884137826e04f686081eb01d504de07190c103ea468204dc32d2301024e09b8acf027a2b8c036806f009e01c4026805101361e6c3908ac700da01bc0278071009a01443cd84eb012a024c04b809115de1ed483487e113c22b4c4c0801f1eba12fc28441578bda2b3a09ecac3158e2b3c45c85ed1dc22aba094cac715961794567409b80e201bc0368051009a013c9a1823d0252026c5618f9115ce2b1c04c85f10bee2b2c55783b3027306cc6e9409b81362b8c55b81290d6a04f457383950e6e29f409c89fd040e26140ab8708827b04a46608ac282730254049839520e5026e04d81391ea22b5a09cc183027a2adc09486b5047a0ff40e581cd04662b0c09c8aeb02520ff4103815f12462aec55f832d11aa27f435a844f189e056457382dd075222e466e81a59cf628b20c1c13d01362adc09486b500e201bc0368051009a013c7a893350306072c7844183855e04a435a823d07fa072c7c181cd046604a409c8aeb07f60ff4103815f11aa27f44918cc30d6a056457382dd15a621745128773136e2b2a0acc395049504f63e38ab702722bac09486b500e201bc0368051009a013c0c19335034a05640dd813d02bd06ee4918abb157e30fc2098ac2834b013c028806d00de01c4026812903064cd409c8aeb09f60ff463884b3040e0cd40af8abf0016248a0acc04f00a201b40378071009a04a40c193350f8e2adc09c8aeb0d6a0564103815f12462aec55f83f718e21dac73881470849057e0f080950126093c3998ac682b304a41fe409b956e1ad411e807100de01b4028804d009e076450a815f266a080410292e10392071415d809b08da2b8a04dc13915d604a435a8095012e1dd4396815915ce1c242bd87b30fba200c4f289df01362b0c1ad8abe82bf057c56141838f0e31ea0afc23d142a2adc094815f030629045714183956e08f450a815f03b204e457581290d6a025404b815915ce3c842418f1f03921dcc384857b0f661f744f2880513be330c04d885d157e0fec1ad415f8dbe31ec35a823d0306003403a8c330ede057c2d392d682bf25dc0af41838d6a1dac3b787db1f5d057e01a8abe82b30e5439b8a7d19363dea09ec20707f904e656a8ac2825304dc0948385048a2142094cc5f15ce04a44a18ac2825308f462f8ae70e862b8c027805100da01bc038804d02524cd438986b511c224944f0813915d604f404a809720d220243d987730ed629ec1578e1482af1ecc834413d915a3a2209cc095012e090209bcc5f15cd04a6563873f18ae2b9a089cf4505e503363578da08197002c1ca84a6819302142e640ad996e016a054c1ab0d1e253c92b409d8d7614941ab933924a901d65d2892924d501ce37086e309aa07b40fb85ad00d500de0f681f70be5005e2928334801f1ea43ce93ba8017026c04e800317fa002c49f8401062e308c1a28017165a3cf49f2802701922aec66190bf0d56217a005c09d00062e4404e80c900062fe4185800b01362ff400b8abb12b60c5c19c88bd001e0e141cb92a7161e0bbc54b843b022e407c6928b5903760a6c5ea8139006d003e04e80c900062fe4185809b17fa005c0ec893f08020c5c1a280c3174a003c5f0874b00e62c3c02480cd04e22edc03a85eb235d01d63a588bd06164524329879d18f240bc16c8c0b1ea6070a039c09d0192000c5fc800f17c21d2c200801703b224fc18b8345018622f41858074801f02740018401002e076404d80c917f224fc18b8345001e029406188bd0616002c55d81e303ba00dc0398b0f00eb06cc1de88d3022e09bc0d28cfc80e7026c04e80030b29003e2008317013a03240018bf90136256c1ec843b001d00de11e8aab004e27043898b590e961d145ea8be1006e2e92007c8d3001d00de5f588c110ce3624618400f8b2a2c3a005c09d0192000c5fc809b17fa256c49f8cc308020c5c19c885f02ba3f6c1ec839717224a9c21d82ef161d000e6618003047a) (q (ReplayFast.packedGroup 6 0x282c02f85970b66262c3428315085d018600a801f1c9201443748597012224a48958a2505520184646842f0b66425c8c58685062a262c48988fd107a28644df89cf12a206246f989b923be327416d8db480c316cc00a805f991a477c35089e280a316cc030401f80a222dc02f8051116e1fcc6f480150b6602444948c8d199e007c4dc8b87170a1ba435085970c62054442f8b7d1416132419e4051802a215c2d9809112522e2c7b180f700fe1ba40288239140a0f0c65389cd090a448a07bc0151bd23d8c42b85b3012224a43f682e505fa0f0c50b89cd1d5e007c24240f3916e017a00ac2fb002a213445d9348802b0b9c00a87130e7e1d3407985e518921ff45be40f3812224a458e8b8111763b845a980f701e50b9e2719348802b16cc00a87a285cb1fb401a8928805b024437486310b6624a401682e51416216c3ba918a85cb18c42cb899912820a548c582e50cc62bfc58e8b5303c2292a172c1b91be5013e1968091125216cc03f86e90c62165c42b804f140a329c4ba8b810cc629ac43587a30c0e182421d87b30d6a142c097876907e64d6c91c42398c62165c0278a0b13320a545c08b850cc606e458b4237846e08e417282e71d9506961d4844f034a0df41bd8413145a10cc2a88234852b00a401285c284eb04bc627426184ea279200ac01f0d5a00520a8c6a1080e2d3458b8315070e07844d3841c802b01fc00a8260824b1f04040c08115aa0542040c08116fa2be43bc8f788103024449488ad010234e440883371ace21441c283c106ba049414a86e9147a2d3458b8b3317020c540f0859d0cc62e24744865d07f61fb477a8def127a329c61689131106405c3de87bb01fa03ec3654295915a21441e08d39010219040188cc91b2a29ec7088c2b035e0a5434b435d915a21441e080910102359c69c8929083e0d72092c8ad012202044788d3912520f3459e81250cba2f623e9c14907e508363de820d1b651b2e16e82b4899b133436547cd8b0e01644ca47c1951e1ff45c747af8a4e1db23cdc2df18c11e2604484690c2d0ca6194908881cf4d64356873f01cd1e16719885e88f705b45164467876611ea00bc5a70c8e4e940a38ab5002e119a3bbc585084d1d4e061903e83030e540c04751907e1732398c0eb0b9908ee11d93bf0f9a1daa0c0c73103c206023a4c1e1062a0e1c1a18a03127e1e0420e4747a4ae16342c788af13c91d0e0348309050e27c494741a58752337422781a5189d02be45180ae8e5b1eec15a40b19036375c05847279cc6109a374c6e911762e0a392cecb01d51c6e120832a8e1b17cc37dc6ad1b1d1bc650a910280431abc01087e48dd32e0c7708b01172e17b45dc46df9c9a0cd2362c3271e2d1aae56a8bee84330abc48e82188d371ab473286e28a6b14d426a805a8d1f32cc43a432f916e33da0fac32f03e91a26193828f0c951a061dd835e8beb17d42884679864a1e62330c3b723d1184e2328dab1a05180e35a860286bf038c1af919f01d518163a9887101d5180e3ed8770827b210c09e45f5930e0ad22f9c0eb045e06d22edc0e3076e07e412d45bd8b6e03aa2dccb950e4e2ef22dbc2230e1916d60328c7f056631e22d6c39f0f5d165674392428aeb03940eb8f0f00d5143641f850d01d515863928b188abb03840be455b8d7a1dba2a6c7b513fa27d44c28ca71e8a20022a5cb35217e2d9a2a4c7a317dd14fe35886b301a914ce04683a5152e34aa27dc165059913a64e38bee89cf15cc42d44df8b4e134c02b91fc89a33b44594875116bd119e2d38466871f20e44fa8c2d071e03e41888a13055d0a16142806a88bb2ce42ce8b3a81ef03dc60240f3977a2f043da80f2887f26a45058a190c12181c752843e871b0a9c10540f78cc63f82079c21110f628644a68dad0dea394c37c883909a229245ca8aff071a36cc07b86f1088e03cc22e44d1842213ac57d85db273d1216713866313462f3a026c04d0909130e0269214885701343bb4129825210aa259c04d0252130a20ec1290839127e094804d12dd120e02681290df511b60268cb488bb04a40268e5e81f304a402680f88887013409488dc887f01347464437809a2422218c129188d109e02688e2884b01343c2432382520c8a201c04d1e810ff6026812911ed0f6e02681291afd0f66094804d1dd90ee60948d8486ff0134094895e82630134094813086b704a4026856086a304a40268ed8868b04a4796432b82521572188c1290c250bbe02688d685bb04a47c342db809a04a479542d98252013478242d7809a04a477b42cd809a26ba161c12911910b0609488c2856b04a40268c1c855f04a402688d0854f013409488ec853704a402688ce84ef04a402688e680fb04a4026807c84a70134466424f809a23a202cc04d00b1091602688e48483013461c420b809a360a102c04d1e4500be0178f27164108065728dcd005e23ba0fbd0290a8e27c20fac37f10c20dea0f5d21f16ed077e3b885751a99076e16b86608387076c2f381c283b72c7439b8bc083970f5c1ee815b1f9107160e28b1d14fa2f020e2c5e71092070e58d8737176106e602681290c62165c3ba898282af06cc65b83b30372117c0938df506a2055a0dccf191c3d055e4548f1909360b6c24a4129950604a455185eb151504a65418a8b0bda156a08fc1f907620c2c3a58d7704ee) (ReplayFast.packedGroup 6 0x30fc2a791bf0d3100c60318927188200c491c81691be2005c05b828f0d7a007401080910d16149c6a686d308e246a205bc28f0f7207da031c121016e3a741f486bb00c603ac21d80210f8203b43b8876f0f6601fc3b98471011606440cf84691252484431785cb099e46a2076c7c1016e3a7435d806301d600c400b843b095a148462a8929090e2ab4317850b0786036c59c845d0cc6287453540db8a1601cc646846f170a2e2c5c087750b3a198c40740b78242024405b40c1912e0de205bc063004203ac4bb86b500ae00c4043c7c101d601cc88680f301da30dc4ff4063810e018c23f8e00810f099474e86bb0a420fa43b882e90ae222ec54a406380420be422a8017181a114c13280eb00620cd402b897707ee1a7c35a82870ece1d9403180c10ffa0432031c3c30876036c06b806b00c615bc8a488bb24e9018e031910d0ec61eac71340638b1630d2018c3271d3a00c42079347124e02dc4254031802e021c21d8021006220fc0758689124e0fec80c8419111a1ecc8df807f032211a4494887d142e330c03181f72052150c34a406380c61f02018c3271d3a00847f4894915ba212c060819b006201fc121828707be3e3a121c80b0eda458480c407f8e76090a018c767101640642a385450ba1005e010800d0b4e289c7f4803108ee005c170880b2032147481a40318b4e099491985230c8a45bc3169193050e0ba41fb884127e1005e2d38fe9002e1f0400680210c7a18ac292805712ee03b435a807301e64432010c07f004200c431e86d88063008403f832d00620bec1d183a9075e0ccc216835d14ce45bc766435d804200c4196807f0b4e211417d83a9075e0e8c199842d1e6a0e0c0e8814f0962173a199c2fb074600841d7807f144e11844f283331fbe3bfa199c63d19ad0bee03f8021065a169c4228f5d1922214a0d2c06502da11aa0bdc17b0871054691c815080430244010418f839a11ec72e40ed81d62512058c08f01610086010812481771af4199402189c602ec0108b8500fe1cfc386402180fe138c42b807301da401c0c780211681063e80382fb09c60e8c68f86d1171201fc19680390d12192c1ae85a881db138c5c280bb89c624a41e180ed116e2e2c2a0807f0c9a1dd436084e312520cb45c08663017620fc075822f031e2ccc30289a10cb61e620c7c22f0d8201fc19c8b89136e4b0c19940ed8d8201fc271885710a233dc4268385075a2ccc3898b1700e607846468b8b0eea283c1fd80bb01d62e244db8e51124e4d6c45040bb865a312c5c4408189fe178a03fc07f107a209c04880810f82005440d832d16fe0ea404d8cdd017649e435d80ed034a141445c80390d7d03b603f883d104e02043e0801516fe0ea466e80bb24f20cb435d8845096a12e46e1844f0a7e206c55491bb01323bf43b4935b01da1fe205dc0810f8200545bf83a919ba026c227807f107a209c40d832d1e6a15441fc823518962aa405d81db2266063c45d8498907b02043e08015175d209e2d88fea903702047b890070f820054048864d0d7d205618a905c90231fb45bb480592522ff2401d0090ede1dac65c85770ca1029e35e90b4809f029c02747f786360b0a3f7c1e1058d072e7bb81ca8fcb111c84347e1831a125a3ebc39d064a0dea3e1c28f1b6d1e7e728843303321e260b680188ef306643c4475593ea329c4fe89cf0f6a20942758d2f0d531be435482188e9b0e841af46e986520a721e1c6e907862f4214dc29b0f851c16196865108f711ec1fc46cb874e0cb414042e985d2067c2be89e48d1f22f4739868e82bf0c54741406f851a0a1c03789e50a2e44e40af426588a20992342c30b0762124a32ec77f0481191e3a381b11ce11906454845f1faa3c643f189e48a7f32f43cf8a2d184d1086071813710864684210866089bf06cc0dd8dd321764a5404c44c98d42258c24144758d92110e19f885c885f0c2c56c425584aa0aba18fd0a7063e0daa20fd0a704350f3623d83f087872e5c2f58bb887831aa41614333866647221c8c7d114e90d763b7876b08ea15dc836435783da1d04883433d833a1c12064c0eb0191005e1bc8647002e0cd44de4337996e087a17ec84b0b99005e323801710d20d5a17cd0310ffa2d32173c32518950b6e29f91ee84730c247fc422d80fa24ea094c3bd1cfd03de1ce858f0b1a2a5c53840d586164e5a039c33910ae024449480d500e604a44e89007006a1fb407b8021171104a603988b718cd01ce0488929170e03545a68073162e0e1c11687f305f62e143508749080e04a2116cb4d00e62c5c1c38b8704220c54048892901aa0ce442b89d11eda00d46d987ed087603dc5c480390d5e0544075864b00ae30bc269865322921b9c14383910ed611d40a94151851e39446f889f080e70354048892910ae3dc44e88b890e9a00e4357807281ef18f47ae85a709be4154865814e81ab00545bf40619b7a110a02fca3b1961014635c86b701aa2bb200ac01512864d22027c0a306d900b61469116803f06a4082812a802b007c00a84e31ec5005600f801510ae02444948eef116e00b43268b9f0bca32fa016c01f1dde22dc19b84e3212a005404889290eaa013c568401f803e22ec770801f1176281c02880150b660244494842f006a1fb403f802c80a3007c7248051045a0be4588405180a21ba400a85b300c2))))) (q (q (q (ReplayFast.packedGroup 6 0x466c04787eb0211023e00a832d001a11940c790c7079e00743f184f513f5021e1f8878907f1006606d817b020e0064681407f866a1f4a039c7e71129015e10380ba80a30a342308300806f1f3c2474031802a166200bc3fb03b22b8200ac0371286005c0928031002a024402880371176015c66892fe80c708fc49c403180ae00dc5c9803100a3323402b403180a2211c00b89ed0061014601b85c5002e014403f8b1080a300dc3ae8073002e1fb43e08a9d16720144031803680e701cc00b8b3d00ff0244172407380ae413401b405780ae22ec01b405780a200dc02b8b3900c71ff49724057812224a400b87ed024a002c4a58317006e3b84271885105f20e141df84411f3e40aa028cb95006e005c3f68091024a138c45d87fd128624a417c885115f637fc59a8441070a002c8304047801a0f0a01dc84100a100de092801516fe005c3f68091125200dc64688b71ee22134428838500760cbc1dd8ef5008e253450c8eab0cbe03648354047802e1fb417c831d1f3e3b5c7af8b80807700dc0928c8d00e62cca01bcb81024a215c048892900c600dc4f98caf13a100de03180911252049400b87ed006e015c05889cd011e0be477a8dff070a011c04789d3007500de03180911252049400b87ed200e4d9c17c8ef51bfe052c01b8047878629ac50c8a17129a011c6298af2806f005c77f863d1eba00dc52a92ba80c72df4031809112522e0400b87ed1efa1a045294063812224a409280170fda2e045be890d1efa02bc5294057824a215c0488073221900e60e382ac8063024440240218b722c7200bc7a3024a005400b8b7f024a00543fe8e3e802f005c01080eb0866169c728816d0032063405b879f02421a5434b88bb006240642a78543205100c62198e5102da0542010c031002e00847f4807f00720cd402b89770166052435a87650e760fc4031812122921044495808680c73fa403f803900c625da01cc07f002e3a7435d83ef00721dbc256809d1f1a3f7204ec07f1d3a0fbc35d80390ede12b4193809d0b9d00e603f8e9d07ca0fbc01887b3002e1dcc01c8f8d0aaa30ac03582b70182039c77f88bb0fc2054a073c7c10c5e024477f892920d6373a060c01700fe3a741f780391f1a0c9c01887b30186427c2e487fd1eba03ca01cc5cb1d3a0c9c2698039185639c42e680c3213e1ff43e080310f6602444948b8101ce289c91589e50fba243201cc07f07de005c01c407f8062005c060807f0ebe0fd415e87b90b96133c759407f802e00c40608e9d01da04342e784cf00fe01aa086c017006203040768e9d064e0276061909f1d3a00c43d9809d0ffa03ce5c080e7878602444948663199a1ff409283270626008417c8b3300e6023c0738b17170a0e1c6c540ed802e00c40608e9d064e0084033867d02ee05e4070817107ea0a3406d89e501da0c3c34e88bb1c5103b60c98cc101e5036e2be85710d29030619a8dbf12ed01fe4208335095a4ce201cc0651f1a106a018c03100fe0cd442080171d960a1c07580390ed2305428d8edc807301fc19a80390956005c76580eb0182172a01cc031051a00e44f2876101b601fc1f783e3066a0c9c420828700423bec72684cf00d60484239914901e6068c2ae4039807200c400b8ecb050e0a7201cc12100621d8406d807f066a0c9c42080171d9603ac01087c101da2a8475886df112a13cc4948039121903b64208eb701c203ca06dc03100fe0cd419380171d960a1c0758c0d2292330445d87fd0b96173484f8aa1182a207c7ce407f802e3b2c0758e9d0c9634b403f83f3018203242e59071024237c406d88bb23fd036e244848d10a103060188287229101fe01880171d9603ac74e8287028602cc0358d0d002e3b2c3258e9d00c702cc3a84031802e3b2c01880631082351c19a40639d3a053c1fc4031802e3b2c01880631d3a02cc1fc406380c6005c76580eb10820cd43b884ad0b95018e01883c3002e18bc7c685c900c601ac03f82bd18560fc41fa87c110820c9c7ef80910ee21ff449480db166501fe7658d230ed640647f7919310821aec0598e94806301fc01880638aaa151c3b64031802e01fc7c68ecb01d600c4606919307e2348c19a8e7100c501fe00b8ecb0e6100c600b8ecb01d601ac018897722a61a44031caa10b9d00c600b806b12563b2c01088410d761ad43578e6d0122021a00bc021002e0fac1f681971d3a018c0a780b30c96050c076807f0ea200c40608c2b0cb21a2c3d74031804203b401880ed0042005c1f683eb1d3a018c075814f0166050c0cb807f0c961ad469683e118aa04343b6916100d60aec1b08086821b149c7d785470ba103b600b83eb00c6192c35a869f1d3a053c1e180eb1a5a050c05983ed07c210ec01082f9181a099422a934701da04347248e711a621d0c3b68a110ba10436494910d102a389a076cc0d12520f0c21d87b30f961214713910d1106167427b4063802e0fac74e83ed1fd21af42d388a100ce21cc0318c0d04ca03b423887db00724d6a076cfe900c6169c00b88a107d609940b781690d7a3a741f68c7503be15ac34a4063802e0fb47f485a707d63a7435e8197004201fc6a6803181221a2a00bc01700c63fa435e828f124e02dc01889f12052029c92d8db70a8646fc4f281910d2900c600b8063124e02dc14786bd0062104c23f919308fa) (q (ReplayFast.packedGroup 6 0x49e4892803a87bf18c42cb8cc3134a42121e7cb392242041a1c7c0fd071d05de1de849b02ee049a1c8ccfd072100ee356803a879b1ae41178a288797200429c880685ef0c4c1ae83c48227044c17b400186320002155c44f0555055e4548156856f00ac15b43c980ca136a1e3c5ff0cfd0f0e31583c2878b18941e143bf8c4e0f0a0a7c14f078505160a283c28777147c1e143af8c8a0f0a1d6c64907850ea630d83c2828305041e14147828e0f0a0a6c14d07850e8e31183c2870f14641e1437d8cea0f0a1bcc67107850dce32183c286c318fc1e1435d8c7a0f0a1aac52307850d3e28a83c2866714941e1432f8a3a0f0a041c08307850c4e2d383c2860301743a44001800211b217dc6ad0c29057e1c5815e841b111c10642f9803a1a6a174cfb509650aae1d382aa85cb0cb43094157864a055a08bc8bd022d0b86033865685bf1ad429540bd817a049215dc74b148501c629e8070856f2af42b442ad88ae442214eca970d950a4e1d984de85130cb43284283873a2a320bac7b902e909ce3a08c6e84e31ad430f406f851e01ba066c793019901d6039807484bf1ab450f4249988a0472121d219024108fe99d80e6846b404c0864231a54e2012115d02d024907de76088048207040c0a941eb8fa207420efc6290785075631683c283a31d141148af723ce341425b884104e5073638e86f480073a940018a16802b005427441c7802a4a220d2c01509a1068e00a86aa833700540f5404d802a0132020c0150081065e00a8372832700543394191802a2ae20c7c015069d063600a8f7282f700549654179802a41e20b8c01525a505be00a932282d7005495b4169802a40e2025c0150095054e00a8b2882a300541e3414b802a0f2a0a4c01516bd050e00a8bf4824b00545fd4121802a2e8208ec0151785043600a8bb2820f00545a24105802a2c2a079c0150eb103b600a8be681cf00545ee40d9802a1d6a060c0150ead02fe00a8c02817309c41de8048816f03ac04280c924de173a02fc05f0e0d02ce7998f9a8163005494f8be680e701cc057d045012300545c6408f8bd62e62046c01518122d7a043c0150f2901ce45287c908bd00e63f39280801b0064232832d001a01cc0448039070608ac16f823107e20fe41e2816d02a500e600a8bef002a01cc006808d08ca1c14171919b010e1a0c16f90c700720e8463e91d0807300540398039001a0234232870505c6466c04388a90d060b7c863832d011e4a5c1d58e950b9a4742047c015065a01cc01c88450032003404684650e0a060c931808711520b7c14486210d6e02ca01cc019001a0234232870505c6466c0c182df218e0e1414483c301d63a6c1d58038810f02240468465065a0034432916305c61c12039c0730fce364a039c549065a003423280730122063c863808f03aa211404383a1015e16c2043c015065a003423280730122063c86380b707e6122c04781d5108a02c40e383cf020a499c7f98086816f0cb4006846500e602440c7808f03aa211405881c7032a28b4933806702d63fcc9718087810e00643ea92630a9202ce6fc8b2517b239e45a040b188ca059c1d5800d0b621524057ca2106ed024630b8091079901ce00c8465065a00341c180730452088430b81830b5e0f140d2815280e70cb4232838300e621140e882350e06021e3f3919a80e70cb42328383001a01cc11a81cd010e0fe40c185ae80e70054196846506fa0034706861701d602fc039829307e205b40a987791b26122c37e843880e71194706832d06fa0e1400c800d078601940a9877923361f3c01cd26317e200541248baf0a9218c46e6401988ca0cb400c838300e639744be8d0305be39a401c80af046a1ab442286e7095e02fa057c01500320cb423280c106f901ce196846500320e0c03981cd05be0f9c30b4073865a119400c837d0706060c05c82bd0f5a154c0588e0d045201cc0578d5e81630054006832d08ca060c1fc85af010e05b40a980b3017e02e415e87ad0aa64cac1fd801906fa0e145f888450ba202c491c839f016d02c619680b9001a119404383f902da054c05f80d900320df41c1907b091645b405888c681b31b3c42240b9803202e406c8073865a11941c186ff046201ca06cc0150032060c1968465017241fc3ac40b9802a0cb4232801906fa02e4060c3ab0f2902e600a8183065a11941fc816d07f600641be838507062fc400680b1017216bc043815320da458c05780b32336122c34186e30ea202da05cc32d08ca00641be8e0d0d5a02bc37140b188ca0cb4006808b011a021c11a87e30d5a18448cd40af86aa1bc200cc465065a003400c847b07e1006600c8465065a003404882e316d20054196800d08ca006404882e310ca0b7c05783f31c260fec863919b04fe2fc434180b121da0eac74a8e9b0baa4742058c015070a0034058927920aa02de5f781c513ee330c12f885e816300540449133079e03248e840af80320034516816f017204bc196846501220b7c863838505c621948cd865f078621dc0c188a920aa4a5c1e48549038a27dc4d2825f0c11027635884af0dcd024630b829300ca28b200cc465065a003404782890031023e907808680330054196800d08ca063c863801907421e5200cc7e72502466c141832d001a11940c790c7011e041408e801913c9023e0c187e72502) (ReplayFast.packedGroup 6 0x332c34a402b83460e140e381a5005601941858ad90f7222f413188d30366143c410869d00d6067c2c6881d02ee33f4137810f22d106b60398548834711fc9c78353020d06364e0818c8323286450b8de5031b330c22186cc828327948c282708103160c3dd8ddd104901960e38243028208c40d2823d08fe00ac11f8107023a02042a48c2b0f2e06b40324081832e048418a81431a021dcc09287a702f2017435a816d031a329c616899b1c42209484682a7055e0ad449a891d03220cfc0ee81e310ba086c0898a0b141a38dc4c288090102262c2cf85a10099020641b82dd01f60dc443c80808323050c41282a7126a0ad40928197024234043b9819104061b3420384091382044c12089df0b0a20220c8c2a7135a04940cb81210ee612fc0c98191098e130412b80530c76068a12bc2a71a02082c204885d141637944a086c906921a94063cd01054e0134063820a83471dcc092885b1416250414c84071bfa10520c6c9bf140a13c442d885d067e1b347b784c709f505d63de82f282db049418a81431a020554319863502da26fc50289dd09e2217419f86cd02ea1ef42138503101105d62818fc482db198c2ce8ca7133629ac710882511020da415385e3041613f420381e304050556331859d024a050c42d8dcf19f2203c50287b30f7a1eec351850b194e2a14710852d0be9050601581c7090a06f43d341298bca08d2093c9c1198611d2069c147124e05f404180d302370ccc1e140659c2a22d423d82e10a9e01aa015c015023608d4015938f0252071c1c287870f2232b43c981ad01c20c3c8a48065067a049a08dc47f00560e2c9d4402b896611f40928175028608c423f8107071204140948773034a071c1c281b30236279417f8141142e0554248843b005505561c281c70ee6041c23e8175024a11fc1c48105036604a408d89e5034a0bfc0a08a17028608c40aa8811088200aa0aac1c7082609720a0ccc30016217440883fb08a21242015c87d0f661ed401580ec823711fc0838389020a071c0d9847d024a05d40a18231062a04a43b981a5047a05fc0c6811b07f621745058a05129a329c00a8791195a464c0b6881108821b5443f90671e72159c32f82af034224740788f7706e1046e12e81c7070a11fc0838389020a06cc0d2812902ea08c40a1847d024a063424887732382050450b811d02363094435881106e610620a0c47f020e0e2408281c70366330c005885b102218bc09f84190aba44ac11a411b82aa05fc68087b50f7a1eec07682b50236285c661800b148e216c40882410c5e18cc20c411b8e821ecc08e86af0236110443c88111a1201fc74b91e72532095c372411b90fe29ac32f837302820efc0be81a10106046c1ab418d82fe0c543b9843b04ca20440058401217e3a4c36a8a17154a282c2b390671282152413b82b5195a244449781551f7204741a486631ead05d60e38129031a11fc0838389020a06941c281b3115212640ba82ff13ca1f9c85041298ee611fc0d281c7096604a402383cf07160c541c481050346049433b81b31152098c5cd82350c6209ac449843b08aa20442008863140a25641eb8279223616242b587ad0d5e1dc2135c6770fbe15c4995869884c70c1415e93968253022c0e3838502524e3c0d9826304ba019603280e1234242bc0934263825235b411a41298252097665680148253071c23f8107071204140d984b3028608c40458773034a0e140338065025228043d68125023a412c176826b04c6097409082b701da1ed438f834d100210044ee8811194e02ec62e84ac856f1abc2bd40938cc616742758092825311fc0838389020a06940e382b7116a10a409442b7870a071c23f8067020e0e2408281b3046212dc03281550966050c6808773034a08f43d68125056e1c4c7df812101da1ed443e8a19142e286c6d68cc3130a291c40087ff0b0a109c10b86f909d6047215bc385038e11fc0338107071204140d98231096e055468081a5047a047415b80ed02421c7c3da84eb10fa286450b8a1b1b5a330c4c286f9148e20043ff82170eed0ade35786110fb6047435781a5056e285c53584b0856f1f6c0e3847f020e0e2408281b3034a330c42d862f0d2a15b415b44b7887611042489193102112d61aa876889671e1c00a44b180be16dc511808308ca0f12256c4650106123e1aa848d86f20f12245d1930912135407581ed0dcd122620884130e21121e27f86f8882b3c6c1a44249917a32cc214841519e219542c792eb238a352c34742438492090a242c1c715aa005223fc243029209262f5824888fb1e3c00a447b916a385434e44778e421c740a9447186720e54081446f823a0e5c57f446d836635e2235c945010d0c8e0a783be861b1f44740910513ca1634186882e81bf0e8406f432186420c8a234c68d105911961b0837300d51186742808688bf08a4531445d917a16342bb889d1ac50b8e18182e3106110e645e842d86fa443a20dc58d06f21a6220cc14d06fa0fcc42183be87f3318c4f243f78e9622f418581ab1a223fe21f7c43b11a50fb62f2812086a70e2408240b9861602e41a943eb8d66382a1f4c6b109a61b821f3c6ad0e8239f21c9c393020907461e2934d078505ee1a2824482d3041c1c2817b02d207440a943e5810e0f8e3a692da87c3226c5178b2680771ae435b83250742))) (q (ReplayFast.packedGroup 6 0x5341be83be840b08140e6433f8382086a177c3cb05dd0cf6090832b8bca0432191c10d0242179408e411b9086046c06e431986fa2792177c7cd100d0b16196920f07050a7e3a085b684df0c643fb4251862e0d141ec893115ea0912124c0c30301090e00384a506a108fe19783c3005700ac0a6894e846b1d14111870e846308c45358ced177908c65fc8a6b178108864a386cc842f1c4c0cb85ad07c107d61dd848c83a7174c2e684af12e5071e19887d900bd069611081f4834706cc0dd4199889e06cc39c84a303760c243f48e6681a31cd45ce404f809e03420c9c5eb16cd06461e18c6b07e906361899027078904261aa83c4803b007419a844f045e0dec1c183a7021102a61b0846521760c243c680a9093505b642086bd0d7609420accf0703a20d8a094d2251086411a036c1f903a614d2020c40f04ae3d9413289e5029a3752015c147024e3ae40a74015802a090c08e812100560d74094402b8486071c0208385034a068c21781b3002a011c469824900da464c975802b024222f408e81590bfa152409384d90bca1a5c086837d0ba64d8c06b41598486071c0208385034a068c21781b3002a011c4698249024a041c03691931022002c50b843b117a08c43d98e1d110501b645e8361240e106c13240158486071c0208159024a01b400a41598486056440881c7034a068c0208385023a04842f281b3085e04340dd919282b3090c08e847f020e01040d682310283198c001412786661aec3b4410f9bea1d1a080c00b22290106242804081b7095c197914307860f140cc814080cb0a1c99c826507523a9a022c35504c9010602081c7037a0052020c243028611fc083802b034606940e3823100821ecc2a487b501da011411f81250d6a050c3ba804500ca048411e876b04f204740b682631022110436a40458d6a1d0402240658d6a1c4c0cb80458ed2011496b805307ce4522022c6b50dc101061188243024a04840a1802b034611fc0d281c7070a010431780450e261c7c0cb80ed00a608d431880db00ca21f206dc1a5034600ac1218125020e071c1c28a17001609bc4084065824a18c422080651021014e2de85cd07ce0562022c0410c5e068c0e381b30462090c09281210286041c0298045080e291c3be810e808b18bc0d181c7036608c4121812508fe041c18a8d010056069411e8385008a286450b8a1b129a002c4c2881101b604043ff88070a921dec17684270d5e0b8422382c50c620dc408680f120aa122c8cc849112ee035c3e1826481b7090c09281070462011450b800b102218bc0d181c7036600ac0d28581067a18c408690550d2a0cd42a486af091639d44bb83c701d6036c05340458c5e068c0e381b304860494015847f034a0e14846887b10fa309432f844910224d7432f81271a02044411e81010089049e31786370c66043482a831321960c8a080c63500cb0b842a44045884e0bbc120880711be0ad44f080450cce260428485bb0599014e02081a3038e06cc1188243024a04840a1847f020e0c5468081a5047a08fc3ba80531c6a1ffc1a0833f080e10244f089df13ba26146f2818d024e329c7b78dbd098e20dc352887b10fa13ec122860106d223ac1614053824a1dd431781211a0216042c1858500a60194204824100ee140c0c84077a11a21ec195887c80cb217471b8a05194e423443e8113089208b2029c125148e019450240418462090c0928121028611fc08383151a02069411e80770b061614020823f031e1dd442d92111416283422384491bca25044c2807d054e200449d82f300a60a64203829f08560d2425f8193018622aa020c243024a08c40a1834d00821fec0558dce8083090c0a18231069a16142c1812508fe041c18a8d010056068c0d281c7070a085c43d80411432285c2a48407081236b44d28101048a0164729886713120d141da42178486050c118834d0b0a160c23f8107024a068c0e38d01005606941c28669002a040410b84871396273c6618a1b148e0e64846871b10f9085e1b3821724222ba415a877d08120902080c6c102010d36121847f020e049479f8811067b068c0e3802b034a0e14137c2e1002901de121847f020e049411881a3038e04840a1802b034a0e1403b871f032e1cac00a8101824a3cfc40883151a020b84055887b0082373c50c8a17080e10243bd89a504a601644888100817707b411180ba82032624055811d0b3a181c304898b0952144447c8079000a04ea055c663023901de79f881103663404088823d22a215243ba80e705c20c1403b80ab142e286c66189852066217a055d08d10f619a4333826e80ef45442a4877501ce1abc79f88110efa1dec18a8d010876099443e8ae90ab2286450b8a1b081225346d689a5130a0904129824500b2201c48389111312109c162807706e2353c14781010ed21f6c076821310ce0d14161851101561832080c50b2272028409d81010c1a177c3054305860a1044143936885c31abc0d982b704ca0b84208900a85c306cc23282bd065e464c069806a857b4e2c81489e501060df41e242b786aa0f2481484ac84df45443be877b00fa0ad449d824105e610243c2880684d701ec33742639eca1ad4053876906aa0ccc197826513ca464c03f425d8f7a1cb212bc6b50fb612d20cfc7690d220cbc035410f9c6a28142c08065994e) (q (ReplayFast.packedGroup 6 0x1dc49ad828d2189061605786b51ac221244fb8cc3148e1fcc01a818514a22dbc1a08335060e03bc3b98dcd10ba2e1427d852d0495061605786b51ac221244fb8cc3148e27043f980350eea306c7da818510ba13ec29685371522293c58a87b303ee0cd4125ca850f620d541328cda832b02bc6b0884913ee330c52389c10fe6101c2d9926324d2139c1ea84fb0a7634a206ec257152e422c22f811b01ba06541834209938a082411e80090fe6065c178821d223a21244fb8cc3148e0e6400589f5185a329c4fe89851382101c2d9877500ea3ed42f58241126e044c400825d13f22e04124cb6b1d162d4a115cb731d162d6a104c2f100121fcc0cb911d080e08244e2421d8ef618cc6e64209909227dc6618a470732270413385b30eea306c03a8fb50c66082c2f58b1d02eb35f442489f713823ed44fa8ca713fa23544d281e11cf20b1c6de883710720ee417782a680eb1ca442489f71986291c1cc89fd130a2704133877518363ed4319824f0482091449d899312f2161c7188fc5101207840ba4009801201d2077c25701dd00260049044830b21246e689f71382330c7da84f110ba2c5c54884fa82bf20e40af40cb815e2e3a004c9c5019600240c2911c832311048678567063e09520c2c18505e2101c1ae83130b660d5c4fb89f50016329c6168b751d162d7418a8e8313f2065c0578cc309e229740058b75043a216c42e84fb0a5a0fec4e086eb082a2fb41ed869f03ee10ec9ad87b1083239440c882b1060e053c1998770830b0bc4203818106ba22f4043820911a63ff4502843b19c1032e2038009223a06145ed80af16422f7c189835d117a2e6401787f5019627dc5b78cc3043a21741fd85f7160606cc7fe841b18c60c6210ec77303ee15ca0c2c009223a0614057840700120d74189911d0b6635545fb8a5d0b7e2c9c42481e113ee2704661893f09e22a445f681f70ee6216c0b182cc83ef098c7b2830706fa0d8a0c2c40706ba16cc017884913ee2704661893f00520bc400584f1030a216c42e84fb152203fa0c2c40706261dcc2b986b50f8e1da41319025162a03742e88dff049100264e2800900eb2fe403a8bf2801300240c281f7109100260c282f1001221243978197030208245028ca7172a021c1f78a6a841322f442e83fb01aa021a0c2c185208907de3978b7c830b0bc400489f71986132c18588bd030221741fd9397010d06063a287730ae61f1c88f407f89c2208a021c07f13c900264e280af223a101c0048bff165a07dc0f080431cf2373411088390c5e057e25f8f1b0301010e0578bff165a092c4fb89c117e61ad45fc87c70ee61da42858cc3152213c45348399049e24ec4fe88d503c216cc8278ba50003092c4fb89c119862a44278839904a6244412289a5127e032c0f08dbd008609bc000818106860d14052c8590309002688e840702be082401786eb0b6603fc6e68635109227dc4e08fb50c66330c278824512f2093c49d891f041609044fa8c2d194e27f446a89a5127e078473c8009058e20dc1dc89f91a420ad40528667094232a2104c0af02be44741158b2b251602f44248221106e20e435286a313ee12fc0c089a513aa093405780c3045621244fa8ca713ee256c595821d04110936057853b0a5e0aba10ec407053222aa104c0af02c22994127820b126625a4160840d014a17a41ee887d059e09ea0afd11d0dd6101c2d9802f109208744fb89fd13ea270449f88d5194e30b401482f102be03fc3c0884913ee330c1cc877f049e24ec17a824512f2247c12089f5185a329c4fe88d5127e27040f08009049a372c4fc820910b20ad41a2866706b508761b2911d0dd6101c2d9884913ee27f44fa89c1198624fc46a8ca700520bc41cc87810efe093c122891f127625e407f800983c20b1c17a824d043a002400086a51d861332178c0af20810abe178860682c7058c0b2834a8437306c3ba8c0f13ee330c42e81650e52099c319821b183618cc60789f5194e423461689fd130a27dc4d287750e520a941508d99100220dc41c86a303121044157898705ba2474288880d06d60dbc43c8ee88537159414d442b8b1a0cc60d88330843721244fa8c2d194e27dc4e082410806246c18e8441219e3a0c18f821a804717bc0114429917a0e9c0d987a10836007c4f2441582ca1b2444c82a5059906e618189e4815702ac0dc4411856a097467a8fc485df060428880a50cd2183a03dc07b1e8a0bba203d2db06450fd620381e3141d0d4624e9311198613c42fc800b134a198c1cc8a6b0416120c1a882c1094a4402123c409198e058c12343d980e62fc21ebc1471ce200aa1e5c00b16e5057e0af87ef1625037612b812709ea03746cb808318950f060f581528663104c19841eb917a0c2c1d2838903d50eee0a6843914ce11921dac30b0e8a35d21d4c46d0d390e2e35286c8871306ac22c84988663099424b40af815e2b542a4833127210e0e6fc8e79164907fe7478739113d07262339225039207fa1bdc4d302890da66ce81d480cb1abc032835507910a0654b828083973ce48678ed7063a11040e54367866607521b1c109077e05344f24357832e21221a9cb5d16862f9418a8eda867f00cc19f90ce86632b54057425f90ce0f044d340b38d5e1f64198825f0ed61e6c059402980520094013904314610d361bc87f08683) (ReplayFast.packedGroup 6 0x8c38b84a7005a00044548029080e00241e780230e2e011c2d989c11a6602845e0859d00c61b6c03a40a18e2e014203ac0af0e2e270435092630d920f3c66189a7067649a2031c3530eea25c2016c0010052002401180af079e22a40318bf7008e391c0164063815e0c5c18a8b7916c21b6c006402d8d42305a014c0090002008c03980290ae601cc38b83cf008e129c35087171382330c64088d9059500a605783d90001008e5c381bd17c500060578009080e16cc00082f1004602fc886884913ee2704699802900a200b45fc40518d4221244fb8cc309e227043ba8c1b12e2339c42e889903ba05940bd84fa80270cd4009402d815e389c2f58b9e805302bc2d980bf109227dc4e08d33001609a466184f113ea329c4fe8985047a2f945f58be30eea306c486885d02ca00a41668415098614b434f8fc510121ecc0898a85126a0ccc1aa83b904ca3b2c050402997ca2fac2d9908300e9008e1788009080e008c0148717109227dc4e08d3317221c5c42489f5194e27dc028831306ba2ccc0058b6517120d041eb83bf0786197c1bc833310fe279419a802c80a31c5c42489f5194e27f44e786a112c627dc4cd8b3300c62e02014c02300122e1a011d26d00461c5c0148001061622f41788009080e21244fb89c11a660144189835d223a002c07f917a80a31c5c350884913ee2704661815f13ea329c4fe89cf12c6266c61680bd02c60e64031848302fe19a44fc894f10fe10ec18588bd16d62d4c1d280510c8e12620b1c0bd166200dc9c6415f8f02217415286c8817b1c5c42489f5194e27f44e789f7017a101461e40bd9986276c38b86a112c617e424182d71c45008e01180bd13ed03fe1a083d7129e0efc1e1910b06f20cbc14540bd85e2002459f8001080e002c5b89385006f22f406a81a3232500a61788573001237e420385b300521c5c6e6884913ee27f44fa89c11986273c653899b1a66320444c885d054a13ec5f9871712c62d040318bbe805300245f14023801228ac4244001a23a00dc0148009080e00045c8896713ee27045f58b2d03c2339c5fc8d710ee645dc0058b7b1a6627f446a80bd00462f1a05ec31306ba0d04060802a804727040f08fc719ce1a846618a9109e216741cc89a70482091413788df126e1304011904e800302bc20385b3001245dc0148037223a259c4fb89c1198624fc6998001017a017459389f51336329c4fe89cf1c4e1a844b189c11a66018c189835d03c2169205ec4f117ca2c8c3ba8c1b03c22a440b182cd0416099c0ba8074800300244b389f722ee270469989f51336329c4fe89cf080e00045c386a112c62c5c4e081e11f8e12fc05e8b80805722f44a7882b105a16340dc400181fe259c4fb917713fa23544fa8ca7138234cc05885f90d42273c4b188bd0fe6002c66185b303c235c43b9815f06ee2dac0608b951b7a00041ae802a800307842788399041609046be89370a220004827415f93ee27040f08fc7097e45dc69989f51336329c4fe89cf017b018c05e402b868200ac4a783bf105a0de40dc40bd86ba0c4c2e540638d4216744d3831b06a101864f3806a806f00a40048b410ae60e0a014c0af00122fa43508bff16562d1c8bb8967017a27dc4fe89f5138224fc4e78ca7133633bc4b1802917ee00cc3a78ced19b232a40c5849e805302bc5a38b2b17d24a2c7e3853d0fe600a45328437015e20ec5f486a112c62cac5328bc520fa2e8c8808060805302bc53280631e7a1092004c029001200dc21e8b84806f2f64014c009079e011c20380370e52303c4fb89c1198624fc01482f10eea306c10e800b148e0e6442e862f07f6303c4fa8c2d13fa26144fb89c10e5221dc3758183087a2d940af8b17030a063c5a641858452431c1d582e4830719045c44037830a00240c38197001206140c3872f079e011c0398183114a15cc01b8dff0a96282c5b38941190e1b0c4c5859d1729061e1e7884913ee002c0c38bed087a2e2a0c3c07303062dca0c2c0af00120f645fb406387fe1e0a004c0af0dd6101c88e8009030a2ffc5f087290eea306c6078b9113ee27f44fa89c11986002c4c28c2d148e21745bd8409032a14dc29d8a9111323f1440486cd165a20e416480631d160bcc5b1893506d642a44b58187089906560578bff181e27dc0058b7b1986291c4fa8c2d13fa26144e08a690e52306c3178b910eea1bac0af8b2d1d162d8c0c7c315031e1c9c400418f849e276450984270abe1f120afcf4d02be39e20c2c009031e073c52881f7080e08241ae8185047a0bc41898009223a16cc42489f713fa27d4661800b130a329c6168a4716de0d0407787731b9a21745c284091d16130c5ab8d1b149e065440441cf815e08240fb86b5030a08f417880090fe6447420385b30e521dd460d8c0f13ee27f44fa89c1198626146538c2d07aa291c42e8415081213ec261852d0a763f1440486cd0f661ef43dd82ed02260764542893506660d5415383b902fe27e405089e5269e0bac26e8457039d07de20385b3223a002410482f1030a2f6405787f324c608f43948c1b181e27dc4fe89f51382330c0058985194e30b41ea8a4724d2105427d88390a6e2e247e28809045606563de87bb022606241164185815e0bc42038209062600243f9911d0b660d740ca86b5030a0ccc0fa83c507860df418389e50ed2)))) (q (q (ReplayFast.packedGroup 6 0x37696d805980b2024402c802901ba2e241ae831306821abc3c3894f024e25da06ec05901ba03a488e82f113ee002c5b240dd86ba00a418980c7810e003c34380c58e960faa02cc35d00520c4c45e8059018e152202cc2f10052031407a911d01d2037402c40f5813222f41ae8313068203d44f2830304ca046c865868702961224249411b917a03d41ae83130682279418183310852113c19688bd0f52046c2c784d505c6489c2e8411ba32601ac13f828881eb0d74189858d06f222741e287a9069e1172074c8490043008405885eb0ac1037645e835d0626031e3c3848f010e3ff482a85cd06fa46cc06b40c586ba00a4189874b010e031482a8711001e170423540c5917a021c68380d481731e1c015404387ae10cc3b58769033e049c14683550826010a02cc3cb13ed00a600081ad0172004400088050122000407380c500b200040f58149117a00a408e40c582a61ccc09040b9800207dc008c00100220242037d1490366068c8c9806b1f2a482c2ae4059902205542a44033889e06cc0d183a7102d00a60008107080e0c543a2830b00a2002c220894b06d60db4629820701e2041405c81a3272e275c8cc401180021524000811d100a041c07380511a02101c2d98029028604943ba86b507ea00cc026859d01d2054c0f08a0f081200440a48315041a0a5c05786a50d4618cc120820b00b203741dc897b143203ec6f28941129a38c41a3836d01021124063401180a2039c0a1877501d2054c0f08a0f07f60f4435a8d01089e0cb462783f1025e0a1c0ed806f00220414062852d00ea01ac09f8306818b1dd450784090b3a0fd4120820b048a046c7bf83b901ea03144798346823716743318775107209bc36489bf1382329c4cd897513be209453582d50822090c88040e980a2039c0a1877507ea1ad402e8d01047a3a2c0a48315015e18cc31a82411236037450c8a1b1bca25344c281ce81bb21ac710825c809b1ad4189835d0682123c0ca89e48067000402880e7020e201401481430eea0fd402e8125023a3404203881102d60c5c9ba800b080200cc5058a051296285c5078de512b2209483381dd009a0524016859d14d6262c16c82dd125e3e4a016c31306ba123c016404d83120642016ca9701ba060c845845f21ea046a014c001023a041c0738051080e1fcc02686eb0d6a1f1c0148663005a04c44088691229205540a98099024203a40a4816f0c66131c60c416f8b3a0a5c18a805103c2283c20483f51a02082c1dc80fb02de26fc49e8f4d0ea60d1a0b7c59d0cc6329c4cd886b05aa388414d85e282ab1f1c45e830b0e8a31a4419842b1ce104c608380510802000c552814900960f02016c7c70d6a22f407380511a021dcc0c08153013200b44088f650d22029c3b4874722923ccc07482330e1e20a423040e9917a0662014c001020e039c0288407005220440058401129603a450781d903c2054c3a281eb02aa02e2074c7c70d6a039c028877303021dac0a9827914ee012c49e8959203d0136000811d020e039c028840701da1a8402680e9102200a4331859d026218cc42d880f141614bc93841318002047420380e7020e03b402680e9102200a42ce805107ea1a84680813102a607846b88297141e26fc2048ca7190a266c489824514d63814677826f093e13b4880413180020474073810701da01340748171102100a61ae802881d301441fa86a11a020c5c0058401217e272c50b8a0f141628142778cef03ba37944c589590d8e167c2d08121098e0b0c49881311f81013600080e701da1a843f9811d020e014420387810efe0134331859d02de08240b8815303c206fc4c689a7083a03a44c7814907f609d430441bf862a06fa0b8c171080d082602880ed10b205c40a98301037f052445e8099033306640434171806e021a0b7c59d0cc61a8408380511a0220440b783171e0618d482e87bf05ad0136000805101ce1dfc3c086a1020e101c2d9835d0052204418b800b1396285c2778cef02e2054c0f08a7700963da449e887f009a244c2ee86f682e300040738051020e101c1ae80291022002c4e58a1719de1a842778401062e1dfc3c087730b660c2c09088b109d61ecc37b812724ae163c26c804d1e36403a026c051020e204420083171a020b347ed815d127a2564489914502e2167c2d081bf088a0132016c1e100163da40258923142e18d443f887d0ace00b433482d3056905be08380511a0220440b783171ed2282c50281dd131625642d1825083ef039c07687190241073e49b81cf1002398c17941cf8f7a097420f844906d506561468271066625da0c7c00b1296040437690ce830f37946c486c90d8e09140ee84c1068a09bc4c541558292081c86740af815e05520c2c0af04d10036057800c803302bc00c4183815e4d6a0bfc0af154d05ee057915682f302bc2394175815e2e7a0b2c0af1c4d058e0578cbe824b02bc0bc40ff815e498a05fc0af110d0286057920680eb02bc5424063815e1eb2028c0af024901160578434805b1e0432e401386ba0bdc1b18333065e0a34009400180022712014c31307ae00a402283c2805300a41eb91931d4e0fcc143833500d60ccc1d683c280530ebc3c5823e8047178465140018012101c2d98001079e008c38b8029005a21244fb89c11a66018c0288b8a80c7032c016c0010012) (q (ReplayFast.packedGroup 6 0x179c01980fb004e348203dc005004a09141378253120a093c48c824112da0f44360823d03ce179c0198347014617ac0138b4e809f0f44015807a804f013c444844c804b00940138d211469022600980c1006e000436083d1005601ec3d980c126da22a42cd407b978e06f45df401980021b041e8802b003249b203cc59d00f2199409a8fe48057304c4fb8cc307321c7410e8a4713ea329c4fe89cf11aa26144d2893f0f6a33b462e826710f6062c52482410416093c122896d056a242c6be8919211a153410982d1012a0d140e681e710721a9c1a183470a220292009c0d5005600dc60989f5194e27dc49f80c107a200043da8ced10f610ec32f807b06ca0c5464a8013019e03e40448ba680270c4c009939080f70f4407a80cf1a7627d465387b510f6062c4fe89cf13ee330c38e807b212e091c5d3883906363814847820480f727d465387b510f6062c4fb8cc3148e27f44e7898500f6031c1208ba70ef638142a6849e80f71ed443d818b12da031422582d125ba01ea07ac073010d00ae01b80c100560356023926c805708f460989f71986291c4fa8ca713fa261449f871d0f6a33b406a83150fca26d464a802b0ef617646e684c30ffd03564fa8ca70f6a21ec11e89f719861c741e880d5138634dc06385e7018903564fa8ca70f6a21ec0c5865f087627f44e7831300262efc5ce913505a21d52044cced0e3a1ed4654818b182627dc6618a4713ea329c4fe89cf130a24fc2ec909701aa0c542238c9507fa0224108856281ab28d406280c7948e176484b8240818b062c4b689b104d6112a060d11d006e02c460989f70173002c8bd40958e3a1ed46768ca90cd2112c562820f00f63eec28086f881131c743da908d005501de1a0848f13c901ce189835d21961a1a00cc1a70031012e1de81b305c21e4c65684650826034a021c66d088a21fa01bc00f099500ce12782451232079c70d82c2805709042138077100d003e007802b008600dc01940438056003c00a81eb0206010c7de8393020d010e0078015005607ac45e83850366101c3d081a3013204b400f80e10fa22794035858d0612045434e87b915b100ce0b487c70a9100ae0438037012200dc08e800f070a0054015803301320cf445e81b30f42068c00f812d13ca03842c68df50f52358a015c1b3006600dc0078015070a101c04c80c10a92007c096802b01c239c201bd11d001e11c482283d3006722f4185800f002a234c06a81b3152e16346fa869d0f72495a007c033035a003a019c00f005301cc9c8400f880e00a40198043001e012c0a88087013200da025c0290066141c39e86ad0b7a0aec32980c6806f012c0d480368097141c39e86ad0fa2412c0d787a918f201ac2e082b30b6a03ac2348686801f00a40198043010e1cf42f986ad001e0fa47a982f924f20c3406b81a9239d010e01480330086012c04340618f520182037cf7510d630945b5404b835622f4283873d0d5a012c01b85bd01aa341c15d403781121cf404c80371dd60bea01bc73d0d5a31e45da803680971cf40f58064808700a401980430096021a032c6ad0be63f9c42280951e41012e3e8873d0d5a1c1c0258579078d012e0d988bd24062e6c01b858d07224faa01bc73d0d5a3d4c05c8820806701bc048806f023a0cf40258029010e00dc0328099006501be822804b018a4b6c01483f70132021c019c1ab117a00cc0d1823900dd031696d804b0052021c032c8bd006600dc0d981a30132464c0378c630f3a0c2408789e480970194048806510220144083800b133a252c18b80ed100a012c0448043005222f40d58121023a198c2ce84eb0bca178c086808701e206ec07a830b02ee0312032d04524da4474025917b00ca0bc2062c7a90e960aec3578ada80cb022c00589f7109203a4058808711a61c8c0c78a97169d012e03288110122048406e80290086041c0908051001626744a5831701da201408e86630b3a13ac2f1804b010e03c432981b30f5203d43a580c523320fa406b40f582a6026409583a71e160522032c2f1223a01943178043005245ec18b84011b4a3da405892db198e28140ec87230ca61c4c5ca8c790b3a1a7c48940b98ca631e2032c043208a012e04388bd08c216341e38ffc808700a40218065009602e4048404b80ca0484025835d01b9012e032804b08720242025c065102200a4021873d00960dcc3d48ac90121012e02187d100ca0144083800b12962014014873d0d5a012c082810b0292441407a89e4821716ac08e40f580a2041c005894b00521cf4356858d06f204742d581490e122af402f8707045e077c27981450b6a07f463c404b80ca0484021802900960376195811c817303d405c81ab06fa114c0a683bb03420cd4196810a817322f439e87d1017206c406e40f5917a1cf435681b3017203d41b0823908c903d60a6837d1a3a077c40c805e817322f439e87d1017203763d4882b105a163c51b40b9917a0dcc209841b07f101960218029010e4b6c025c50706260d7400785cd1ea61a1c07081f08087037404880dd009600a42a486af0f0e0f5c15b8265008610cc4a7808306820d8402cc06508c9012e02c92d900b2037440880910a9200a43c386af020e22f4028800b142e012c43e87b30bfa1dac3b48a1525ae1b9a025c8bd0882012c0a481530e960c2c1d283890171) (ReplayFast.packedGroup 6 0x408e800f0012000c00a81b3005605ac00f80068017021c203800f000600540048385000204440d9800b02d60aac14e809b19ba464c1179279099e144c07586b71ac9002e0008051001e050c0738775023a20140048003002a0d94083823d1d160e6c4088121032e254c0058081142e419c02182a68013000c00a8001003a069c2a44003800215240de8001023a000c003c10d00020fb2001c01b0002201401280030022007400c854900020144083811d10d6285c6618399001e050c52389a51432267c09086630b3a0f44375800902920c54018898b020a001c6e786070ee6142c1e490292292009a003c59d0d823404028862f0c66009c10581b7121623ec00384e50952178c30780fd02750026227800900ca1bec18386ff01d60a3c1624019804a004400e80990002000c35687b30a92002400c8f6b2292021c01380a7124e32b49058f94804f03ac34340258006004400e8001023a048401881050bca04342a487410b7a013a001c01b002200740078001100a041c028816b1022002c50b811d0cc621ac00187b3157a052200dc0010a92004400e8027009a00948c9801b056e03bc13280590831006e01291930f2632b423281b1028e05f4069801a804f000408e8011003a1bac00788050286041c028816b102208f418b800b1296285c0219067104a01f413b891f1222009c0a480031dae0cfc0e585df13162572013cabd04e608a40198813060d0046007819700210076000801d064500961b086af0f220cbc15b82bc8037249c7d6801b016a478403b401d800220140078125023a009400e8027000204142f68120804f003c000814301da11dc0a9811d00e6048462e8a191b5a1ed427580930df203c4103821123ba052200ec001023a009400781250286048400e85ed02090076076811d100a1524275871f0f6a012c00e8c5d0126452450c80f120aa36b48cc80d70df207b402b4025900a003c0a180ed0f6a041c028816b102208f400581010242272c50b871f09d634bc0219067104a1aa200ec793060900662099193187e32b426a8a808013113c39286fa8003000432082f124da44740048015001e00042388e8b004e06cc01584070996006482d802d0b3a198c2f58e8b17322d9c3ba800b08022a944ce8a17087621ec845845f0f6601fc6cd4019801e000474584cb032e101c1b28a49049207a45ca8bbb001610043ba937513be285c5058a0520ce37944a08959177e00b400c8411125e009400e81331f8207741c540258532078c8a483490ea61b3200ec92f1bca10040c382e90d4a3e4a00cc4451c450026043802500020024356800f007200645188b4316922ce4588859d0cc629f439b8ca913ee27d4674837f0f662d046538b311a120f7c59b801d01d61a1c597862f087d006600c926c803f06cc1d382ab0136122411780ea803300e40128037003e003c1f08018803f003c0128035007206cc00083a7003a07144fb8cc3003e0cb466e82ab1b860fec8c98a2510ba2ebc3b982de803f003c01a917a803b0e9c0d980010012003c04c801f22f60aac00e80eb091100e688e926d004a00e496d800f07c221244fb893f011a026401a81b300020024356831306ba17342e586870186038426a8d2100d607648bd83411366412c9a783791eb100e60078025006a00048bd83a70366337414e82ab0136464c117836124f2020c0fa4025804a021a019c7410d5a08a41398c110dde298c0da8f331e6a44cc1be81d4804b44749368001001206cc0158037006600e496d800100121d0400785bd009e0094317914907ce1dcc0688dcc804b1d042de804f0d5a0092027c0bb0d0e45243c983e6803300640464039809e1cd400c8a350071013e5a78b9502822d9a01cc84900320dfc5a540338002002496d87410b7a0d7414f868680571d04356800f1d1608a455e82731822204c377857b09560c1c4f2817f014214ca012c6870b96014c11181ed256a13540314019862a212412389f713ea330c49f8ca7185a291c012908d13f20062013c397267e11ba00cc267043a0e32006c21113ee27d407c89a7185a1edc1c7836e80030bc4058911d0002005400c802724da069c00640278002005400c8471070a009c227832d005617ac5ce8e3b0d5e059c325402b977e4b6c1bb8d2c804f003c0b185eb02e900660008471002a006493688a908b600e478c822505fe07fa00cc01900020e5401b871d002a0d943da80b91396277c50b887b18ba17ec3348b6b11b62e541538935005613fc013402b8546044c4034019808e49b40008015003211c401b805d005600cc22785eb0bce270c189835d091241545ce8c4f1ca2053a019c46f00962efa015c00f008e023c0b24019808e49b40008395006e1c7400a83650f6a00ac027866d0cd6175c01989cb142e1be4379887d05a20062027c7b510f6285c019c00b032500ae007846f16d62efc0d9800b172a285c2f8887b174e197c189835d05ee1a54247832f061d009e37c86f30033070410c40138efa2004150885c8003000488e400586663bea000c0b101820f4400086c1006e1c7460989f713fa27d4661893f134a273c6538c2d148e004c10e839900560064012820b048a02246be804f0b3a423c137825f134e01e403d800506223dd40de8b5a800b0014012824504de094c482824f123209044b68b1303ce))) (q (q (ReplayFast.packedGroup 6 0x4c9e5862f25b6011c189803717223abc32f818c80274b6c000800f032e21244fb8cc300261dcc016885d07f60724043402d8002004c003803f25b5004e00992da805700e45ae4013800e00b4023800f032e21244fa8ca713fa26144fb8cc3138216cc01580430f6627bc23c8c1b0eea3f1400983d510ba14dc27d402b8002001c01890bb06261ad41d880ad06ba00aa007d2db007a012c017884913ea329c0038047062600dc948800e8097001c96d80010f8e0c4c0258e710f1a03941d685d112e634c42558f830e15012e00087c70d6a1da43b581271e6632dc11a870b010a089c4428f82807b001c96d80010f8e00f40218e7101ca0eb40e9404380021ad4018876b024e42dc65b92d101ca0a14042403d80021f1c01f89aa80730c742208e8303120f6a016c001073a0c940168257050100de1738000806b35546e6403386fe4aca018c3130d6a01a41d780da805b00041ce832504ae2a5c14187d720763cd411789e5010600f40ce8366804b43dc3ba837f17c1001e96d80072089008e00080e30cf2411c2e980bf095e136200ec001073e0692003c007010e000407183b30366055c09681370131006e4248cc524d100562e884d324f100468fa8000801b00041498086800f001c822400980020c4c1ae9047010d001e1788009000e2dec00a801122b62fcc5f58bf9182629a400c8b2d002e2d8c18e8bc70b3a003200bc001064a0e74764801b0b290046003915b0002001c0084015800e00248ad800517e5001e8bd8017002a007400389f5003e329c2208230803b005400b917b00120074011884901621c7482440239a760dfc824401d80020e741928ec90b2a006c6e28217109232a45f6866314920dfa00dc4d50d5e1e440114015802e002400a803506c2019c00d4015800245ec00b8025001200c400a83b103f242ec01a803306e642f49818dbb097a00b465b4015838a27d461680150bce007201ac00922f6005c0128031013d00ce000800900d607ec85d917b002e009401886af195a03347aa8713109227d465381190cbe03cc96b84d7217a487404e808b06d100c600289eb158100b619981d0805700041998158804b0094004401b8d5e006c197802b195a4872015c08b06f242640ef402587ca0002011c0010e021b9c0fc80f2802f005c96d80010012047c07489f5194e008c03787b3004a019c21180e50ca60ca407585d109a632dc96886d71089009600088bd004a13542698061196e1b7496885c725cd009600087a90a1a025c00087a90a1a1b9c0fd91491c961742011c001117a0c941ce80f71d921ea42ca84d50c9e143412c85d10aae075c04285130dce2a5c1ac8495092606ac0dc401780124b6c00088bd06ba001401287a9002e09640f986b309aa3afc85d8309057e09f4011858d085a2792011c8bd022a0d34349401780020c4c1ae802500461ea400b85d103ae00aa00bc00109aa134c36e8016805700041ae83130dce17442ba80850b1e0e1c298402580020d7418981b1084603940be85d106520dea011c0010f521c041f486b301910016000835d06261abc750848f066e13e4002401f946a0dfc5ae401d975a3f5c767401b80d21abc656832f2285006600083b103f2096c0728cad00d9005e65b808525a1002e00083b306bd0026004800b0195003e000831306ba0bdc19982fc801749b40048b8500122e1c00486a10e2e21244fb89fd13ea270466189cf194e34cc0af800b1e3a2e0402184c9003a2dfa005c00100121c5c42489f5194e1a844fe89cf13ee2704661815f1a66002c05e83131702010c2648405198e18bc8238c0680172d94004c2f10002003c0048bd717c22dbc5dd8b57088233b45ed85ef16060a4c96d40098006003c0058beb14d22f1c5bd8b630d421c5c18e88490bce27dc4fa8a89176e2704661895b134e30b4596815f0b2616842ce859f0046085421882c3122a24c40f28c8119ce1dcc2b9877f17f2002410583fb10be05747e0400b802e3a7c00580170e2e21244fb89c11a6602f4986400b802e3a7c00b800f0d421c5c42489f713fa27d44e08cc312b6273c6538d3302be258c98680150086120c202801d10be002c5a840178162000400b8717109227dc4e08d33017a061400c8b6a802f0004189835d208e4e14000831306ba411c00786a10e2e21244fb89fd13ea2704661895b139e329c699815f12c6005c00a80430906101442f815d1c5647da00ac01516a5005e00090472565003e4e2929f001e2f1c9438001001e1c5c42489f71382330c00d8bf90eea339c00b885c80370004008cbc705264bb2007c717109227dc4e08d3300360174008904900021c5c42489f70bf202f40078573073a22f407b80a90751007631c840510bd00460008717109227dc4e08d33017a17e44fa8ca7001e15cc02e831306ba411c00e87a5000215cc189835d091e0e740088a7106060cbc4f2837d05ed007621d8a9710fe197c084401b830a2dac92e800100330a4c958401588820c746538c2d1d4a3a0c2b3818907f9004600080f7117a0e741c487730ae6253c418400f8e2e21244fb89c10d42330c0af89f51b9a21748b8840509f6131410585910641002e0ae8e2a801300041d8816d061621147508cb704760ccc783846723b5000e19c80018002000c048400793d62122001d0450003002432080870016) (ReplayFast.packedGroup 6 0x101a001c001012200042a481bd00021524006801b000200140a4800301da048438f88050f6a049400b81530422187408e401780020062002c001002e1522001c0010a92003400d800101da048438f8125100a007c0a980f30096005c0a48211023a11940028043003a020c0018076802f003400081250242047400b832a803f00340008121024a006600c80dc803b000400d81490f6a20440cd8f39088228644a68dad24be0dc200dc00d0002050a006c001001a024200ac087005601240268037234201142e78f4300a50036000800d0645004e000854880230004680400f80020142003c6b50006008c003804100ee0e04232802704c9001e0108083051e249c72883a30c060992001c451051a013a000c08705e2003c00087130036000c003802300221ab401e81c2802300040018196801f00040018007004601341f04001802a00b40078001002a001c011802b009a27a44248dcd13ee18bc66185d310ba12fc1fd805900260192007c01f25b5000600d80070ee60044014801d00621ab40008033001e027a019c01b0eea4a1c019400180560002018c0070006006c008877500520074019877301fe4d8401a803080671dcc5dd8bbf001e2f1a00ec01d00a900c62f3857e803b00a40088775003a006c00a8007004600ac02689e9109227d46538b890d6a2e145c0866310d634243d980eb1ed64682014c01f000e006c014803b0ee600c402f809f1eca0c1c7354031803e00c4008c01500062e2a000c04701d6000400884d5006500d601186b50fb2029c02d401f800e008c0268057003d00c6001803f0afd006e00a801b005b2dfc00a80608037006c031802d002a001c015803500ae27a46e6862f0026174c26a8030806b00ac00d8063005a00540038023003e00d44f4862f12ce174c4fb84bf198621741fd805900cb07641108b8480c7000c4f540618bce2e02016c02d00ab005452b402d80aa0184003805700590156030805525b5018600a80030c322e2a01fc77520bd00d600a800313d200d2014c463007d000e01480028003143400040418082000202fc0df000101760948000807700ec000405b843e000202cd0b30001015e3a6800080ab176c00040538cc20002027c6c50001013609b8000809703340004049827a0002023c9490001011665b8000808732ec000403f8cf6000201ec375000100e69568000806f411c0004033a5c60002018d019000100be1ce80008057038c0004023864e0002010c40f000100460f9800080070bc49368001000e0c9c0118011000600ac0104003800e008c001802ba5b60004356873d22fe038c28390190dd1000e000801d000e0c9c01180110056000c016d39100020c9c3578237230e087a001c01513d2000c5bf402b80020f8c011401d80564b6a008c001076e07e416d80108007212400a800313ee330c8958a250552165c3188997052a27d465389a519d2001c1e88b4d170e007421f87e50bf6015433482b512ca102a011c2f125b6000400a801b005e008c4f4884913ee330c00380e3005a0004193862f2292139c20b871521560a1c0f78cb9100602dc25d8db8805b00040718015000e411c2e980eb204a12bc4b99029171100ae000835d0626411a011c01b25b6007e00083a1005e001c19380e30a5219e453681d9216e0ae41fd90192292174c8d784bf204a154c2ad85730406023a00ec0030552001c1e88b7f170e2d3420185970fca17ec21f816102b619a42e1860d00e20ad200dc001000e0c9c00d40158002001c95692da800f008c52b8001000e008c00f89e91b1a0e1407185290cf20ae40bd804502e600748cf809901d6005200ec001000e008c00f8d8d13d214a400e8678803f021c00f80232505007e000802301c604f400f81368047008c96d40278fb60d54511402387a6001c1c280230132009609c800080474b6c1e984210001007e65b90472342173c3308f43171100760bd8022803704dc96d4015802a048a003c00705e1004e00080e30652009a003d045000e4b6a007c0b30001001e003800b8016021a003c01d001e1904003400f801e2e2496d80010026065c00785731b9a18bc00d83fb0252021a009c013003b003c5c44013801a003c003801d0402004c3188e3c80270034007801d005e21245f98b7313ea30b46538007040218bc3f986eb00260004192839d01ee34741be837909010076000800d000e0ec43a2830b003a0ed413681170091007600088bd0616001c3a283b1003a000485d8d79117a06cc2c788350d39007621792950d0a01240d592eb04c1004e01c8b5a801f411496d8013003a036400386b5001e1f640e3870900be05e478080750aaa172a007c0010026065c42489f5185a329c4fb8cc31382003c00f802b005a00946e6885d0c5e0fec018812925dd00c60008197109227dc66189c1005a009442e83fb1b9a18bc0948032805b32941ea401f8002004c00e80d9000e0c941ce83cd254a038c043401da5b6001c21e8001000e007411e8013032e21244fa8c2d194e003c015801f17c24bbc60d813d2739007e0cb884913ea329c016801f06fe11045358a48805b000c00386eb14722dbc10d8b4a803b000401f832504da0ab402d87db00d2145c3b68fa5052214a400e402b800e1bac5fc802b16e9004e00692da801f001c0078197109227dc4fa8cc3194e)) (q (ReplayFast.packedGroup 2 0x1421e8090800b0044000800f0036039c0028153100a001c00480ab021900260008091001200e4043400780120004001800701210026000832300020244001801b001a003c0008009000a0264408880501ce1dd435a811d0cc600540a4819b088202bc552862f07f601740434015805e00940434005802a) (ReplayFast.packedGroup 0 0x4c000809100020c8c00580030002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h53 h58 h59 h61 h64 h100 h107 h112 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2881 u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z895,Z3866,Z895,Z895⟩,Z1488,Z2280⟩,⟨⟨(R u71 Z303 71),(R (R Z3236 u59 59) u64 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,(R Z3954 u32 32),Z1034,Z1034⟩,Z1619,(R u112 Z2463 112)⟩,⟨⟨Z496,Z3413,Z496,Z496⟩,⟨Z1196,Z4023,Z1196,Z1196⟩,Z1806,Z2630⟩,⟨⟨(R u7 Z697 7),Z3654,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1373 u123 123),(R (R Z4092 u32 32) u107 107),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2011,Z2771⟩⟩,⟨⟨⟨Z35,Z2899,Z35,Z35⟩,⟨Z926,Z3897,Z926,Z926⟩,Z1518,Z2317⟩,⟨⟨Z368,(R u112 Z3296 112),Z368,Z368⟩,⟨(R u6 Z1071 6),Z3972,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1649 1),(R u57 Z2490 57)⟩,⟨⟨Z565,Z3508,Z565,Z565⟩,⟨(R u57 Z1234 57),Z4041,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1890,Z2654⟩,⟨⟨Z735,Z3725,Z735,Z735⟩,⟨Z1404,(R Z4110 u100 100),Z1404,Z1404⟩,(R u57 Z2080 57),Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2943 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z953,(R Z3915 u100 100),Z953,Z953⟩,Z1547,(R u112 Z2358 112)⟩,⟨⟨Z417,Z3317,Z417,Z417⟩,⟨Z1110,Z3988,Z1110,Z1110⟩,Z1696,Z2541⟩,⟨⟨Z610,Z3566,Z610,Z610⟩,⟨Z1281,(R Z4058 u53 53),Z1281,Z1281⟩,Z1926,Z2677⟩,⟨⟨(R u1 Z808 1),Z3776,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1420,(R Z4128 u107 107),Z1420,Z1420⟩,Z2135,Z2824⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3182 u61 61) u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z987,Z3933,Z987,Z987⟩,Z1571,Z2393⟩,⟨⟨Z460,Z3372,Z460,Z460⟩,⟨(R u71 Z1150 71),(R Z4006 u53 53),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1746,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3596,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1320 u122 122),Z4075,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1974 7),Z2736⟩,⟨⟨Z860,Z3828,Z860,Z860⟩,⟨Z1457,Z4152,Z1457,Z1457⟩,Z2185,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2885 u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z900,Z3875,Z900,Z900⟩,Z1500,(R Z2299 u61 61)⟩,⟨⟨(R u71 Z311 71),Z3247,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z3958,Z1041,Z1041⟩,Z1625,(R u112 Z2470 112)⟩,⟨⟨(R Z522 u107 107),Z3425,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1204,Z4028,Z1204,Z1204⟩,Z1822,(R Z2642 u123 123)⟩,⟨⟨(R u7 Z704 7),Z3670,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1378,(R (R Z4097 u32 32) u53 53),Z1378,Z1378⟩,(R u112 Z2039 112),Z2781⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2904,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z933,Z3903,Z933,Z933⟩,Z1523,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z377 1),(R u112 Z3300 112),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),Z3976,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1659 1),(R u57 Z2503 57)⟩,⟨⟨(R Z577 u108 108),Z3514,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1251 121),Z4045,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1901 u69 69),Z2658⟩,⟨⟨(R u112 Z772 112),Z3737,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1408,Z4114,Z1408,Z1408⟩,(R u121 Z2098 121),Z2801⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R Z3074 u58 58) u59 59) u64 64),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z966,(R Z3919 u107 107),Z966,Z966⟩,Z1553,Z2362⟩,⟨⟨Z431,Z3321,Z431,Z431⟩,⟨(R u7 Z1120 7),(R Z3992 u100 100),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1707,(R Z2563 u58 58)⟩,⟨⟨Z618,Z3572,Z618,Z618⟩,⟨(R Z1294 u58 58),Z4062,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1941 70),Z2684⟩,⟨⟨(R u65 Z826 65),Z3784,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1424,Z4133,Z1424,Z1424⟩,Z2161,Z2834⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3199,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z993,Z3937,Z993,Z993⟩,Z1576,Z2398⟩,⟨⟨Z469,Z3378,Z469,Z469⟩,⟨(R u71 Z1156 71),Z4010,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1752,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3603,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1328,Z4079,Z1328,Z1328⟩,Z1979,(R Z2747 u125 125)⟩,⟨⟨Z872,Z3835,Z872,Z872⟩,⟨Z1465,Z4156,Z1465,Z1465⟩,(R u44 Z2227 44),Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2889,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z3879,Z907,Z907⟩,Z1509,Z2303⟩,⟨⟨Z315,(R (R Z3260 u123 123) u125 125),Z315,Z315⟩,⟨(R Z1051 u69 69),Z3962,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1634,(R u112 Z2477 112)⟩,⟨⟨Z527,Z3446,Z527,Z527⟩,⟨Z1214,Z4032,Z1214,Z1214⟩,(R (R Z1875 u5 5) u53 53),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z720 71),Z3689,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1385,(R Z4101 u32 32),Z1385,Z1385⟩,(R Z2060 u100 100),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2909,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z942,Z3907,Z942,Z942⟩,Z1529,Z2335⟩,⟨⟨(R u65 Z396 65),(R u112 Z3304 112),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),Z3980,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1676 65),(R u121 Z2522 121)⟩,⟨⟨Z583,Z3521,Z583,Z583⟩,⟨(R u121 Z1258 121),Z4049,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1914 6),Z2662⟩,⟨⟨(R u112 Z781 112),Z3752,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1412,Z4119,Z1412,Z1412⟩,(R Z2112 u107 107),Z2805⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z975,Z3925,Z975,Z975⟩,Z1562,(R u112 Z2367 112)⟩,⟨⟨Z443,Z3331,Z443,Z443⟩,⟨(R u7 Z1127 7),(R Z3996 u107 107),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1725,Z2570⟩,⟨⟨(R Z627 u69 69),Z3579,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1301,Z4066,Z1301,Z1301⟩,(R u70 Z1949 70),(R Z2694 u100 100)⟩,⟨⟨(R u65 Z834 65),Z3792,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1428,Z4137,Z1428,Z1428⟩,(R Z2168 u122 122),Z2838⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3207 u122 122) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,Z3944,Z1000,Z1000⟩,Z1582,(R u112 Z2410 112)⟩,⟨⟨Z474,Z3385,Z474,Z474⟩,⟨Z1176,Z4015,Z1176,Z1176⟩,Z1768,Z2610⟩,⟨⟨(R u70 Z670 70),Z3611,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1348 u59 59),Z4084,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1994 71),(R Z2752 u125 125)⟩,⟨⟨Z878,Z3841,Z878,Z878⟩,⟨(R Z1476 u125 125),(R Z4160 u53 53),(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u44 Z2237 44),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2895,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z919,Z3883,Z919,Z919⟩,Z1513,Z2309⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3292,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z3968,Z1057,Z1057⟩,Z1638,(R u112 Z2485 112)⟩,⟨⟨Z554,Z3495,Z554,Z554⟩,⟨(R u57 Z1225 57),(R Z4036 u100 100),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1883,Z2650⟩,⟨⟨(R u71 Z727 71),Z3710,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1395,(R Z4106 u100 100),Z1395,Z1395⟩,(R u57 Z2072 57),Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z949,Z3911,Z949,Z949⟩,Z1533,Z2348⟩,⟨⟨(R u65 Z405 65),Z3308,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z3984,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1684 65),(R u121 Z2529 121)⟩,⟨⟨Z599,Z3547,Z599,Z599⟩,⟨Z1269,(R Z4053 u107 107),Z1269,Z1269⟩,(R u6 Z1921 6),Z2666⟩,⟨⟨(R u1 Z795 1),Z3765,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1416,(R Z4123 u107 107),Z1416,Z1416⟩,Z2126,Z2813⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3178,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,(R Z3929 u53 53),Z979,Z979⟩,Z1566,Z2372⟩,⟨⟨Z453,Z3339,Z453,Z453⟩,⟨(R u71 Z1142 71),Z4002,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1742 u100 100),Z2579⟩,⟨⟨(R u6 Z638 6),Z3589,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1312,Z4071,Z1312,Z1312⟩,Z1958,(R Z2698 u100 100)⟩,⟨⟨Z845,Z3824,Z845,Z845⟩,⟨(R Z1451 u61 61),(R Z4148 u53 53),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u44 Z2177 44),Z2843⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3231,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z3949,Z1004,Z1004⟩,Z1586,(R u112 Z2418 112)⟩,⟨⟨Z484,Z3407,Z484,Z484⟩,⟨Z1190,(R Z4019 u32 32),Z1190,Z1190⟩,(R (R Z1797 u100 100) u107 107),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3635,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1359,Z4088,Z1359,Z1359⟩,(R u71 Z2002 71),Z2766⟩,⟨⟨Z886,Z3860,Z886,Z886⟩,⟨(R Z1480 u125 125),Z4164,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R u44 Z2244 44) u48 48),Z2863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2882,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z896,Z3868,Z896,Z896⟩,Z1490,Z2283⟩,⟨⟨(R u71 Z308 71),(R (R Z3237 u59 59) u61 61),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,(R Z3955 u100 100),Z1035,Z1035⟩,Z1620,(R u112 Z2464 112)⟩,⟨⟨Z503,Z3415,Z503,Z503⟩,⟨Z1198,Z4025,Z1198,Z1198⟩,(R u44 Z1810 44),Z2633⟩,⟨⟨(R u7 Z700 7),Z3658,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1374 u123 123),(R Z4093 u32 32),(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2017,(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2901,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z928,Z3898,Z928,Z928⟩,Z1519,Z2320⟩,⟨⟨(R u1 Z370 1),Z3297,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z3973,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1650 1),(R u57 Z2496 57)⟩,⟨⟨Z574,Z3509,Z574,Z574⟩,⟨(R u57 Z1235 57),Z4042,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1892,Z2655⟩,⟨⟨Z766,Z3730,Z766,Z766⟩,⟨Z1405,(R Z4111 u100 100),Z1405,Z1405⟩,(R u57 Z2081 57),Z2796⟩⟩,⟨⟨⟨Z161,(R u121 Z2944 121),Z161,Z161⟩,⟨Z955,(R Z3916 u100 100),Z955,Z955⟩,Z1549,(R u112 Z2359 112)⟩,⟨⟨Z421,Z3318,Z421,Z421⟩,⟨(R u7 Z1113 7),(R Z3989 u32 32),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1699,Z2545⟩,⟨⟨Z612,Z3568,Z612,Z612⟩,⟨(R Z1291 u58 58),Z4059,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1935 70),Z2678⟩,⟨⟨(R u1 Z811 1),Z3778,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1421,(R Z4129 u107 107),Z1421,Z1421⟩,(R Z2142 u58 58),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3183 u58 58) u61 61),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z989,Z3934,Z989,Z989⟩,Z1572,Z2394⟩,⟨⟨Z463,Z3373,Z463,Z463⟩,⟨(R u71 Z1152 71),Z4007,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1747,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3598,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1321 u122 122),Z4076,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1976 7),Z2738⟩,⟨⟨Z863,Z3829,Z863,Z863⟩,⟨Z1459,(R Z4153 u53 53),Z1459,Z1459⟩,(R Z2196 u59 59),Z2849⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2886,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z3876,Z902,Z902⟩,(R Z1502 u32 32),(R Z2300 u61 61)⟩,⟨⟨(R u71 Z312 71),Z3257,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,(R Z3959 u107 107),Z1043,Z1043⟩,Z1626,(R u112 Z2471 112)⟩,⟨⟨(R Z524 u107 107),Z3441,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1207,Z4029,Z1207,Z1207⟩,Z1852,Z2643⟩,⟨⟨(R u7 Z706 7),Z3675,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1379,(R Z4098 u32 32),Z1379,Z1379⟩,Z2040,Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2906,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z935,Z3904,Z935,Z935⟩,Z1525,(R Z2327 u125 125)⟩,⟨⟨(R u1 Z379 1),Z3301,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z3977,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1670 65),(R Z2511 u53 53)⟩,⟨⟨(R Z578 u108 108),Z3515,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1252 121),Z4046,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1902 u69 69),Z2659⟩,⟨⟨(R u112 Z775 112),Z3739,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1409,Z4116,Z1409,Z1409⟩,(R u121 Z2100 121),Z2802⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3096,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z969,(R Z3920 u107 107),Z969,Z969⟩,(R Z1555 u32 32),Z2363⟩,⟨⟨Z433,Z3323,Z433,Z433⟩,⟨(R u7 Z1122 7),Z3993,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1710,(R Z2565 u58 58)⟩,⟨⟨Z619,Z3574,Z619,Z619⟩,⟨(R Z1295 u58 58),Z4063,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1944 70),Z2686⟩,⟨⟨(R u65 Z828 65),Z3786,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1425,Z4134,Z1425,Z1425⟩,(R (R Z2164 u108 108) u122 122),Z2835⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3204,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z996,Z3938,Z996,Z996⟩,Z1578,Z2399⟩,⟨⟨Z471,Z3380,Z471,Z471⟩,⟨Z1158,Z4011,Z1158,Z1158⟩,Z1754,Z2594⟩,⟨⟨(R u70 Z664 70),Z3606,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1344 u59 59),(R Z4080 u107 107),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1988 71),(R Z2748 u125 125)⟩,⟨⟨Z873,Z3837,Z873,Z873⟩,⟨Z1466,Z4157,Z1466,Z1466⟩,(R u44 Z2231 44),Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2890,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,Z3880,Z911,Z911⟩,Z1510,Z2304⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3261 u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1053 u69 69),Z3965,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1635,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨(R u44 Z531 44),Z3456,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1216,Z4033,Z1216,Z1216⟩,Z1879,Z2647⟩,⟨⟨(R u71 Z721 71),Z3690,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1389,(R Z4102 u100 100),Z1389,Z1389⟩,Z2064,Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2910,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,Z3908,Z945,Z945⟩,Z1530,Z2337⟩,⟨⟨(R u65 Z399 65),Z3305,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z3981,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1679 65),(R u121 Z2523 121)⟩,⟨⟨Z590,Z3524,Z590,Z590⟩,⟨(R u121 Z1260 121),(R Z4050 u32 32),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1915 6),Z2663⟩,⟨⟨(R u112 Z784 112),Z3756,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1413,Z4120,Z1413,Z1413⟩,Z2117,Z2806⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z976,Z3926,Z976,Z976⟩,Z1563,(R u112 Z2368 112)⟩,⟨⟨Z448,Z3333,Z448,Z448⟩,⟨(R u7 Z1129 7),Z3997,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1727,Z2571⟩,⟨⟨(R Z628 u69 69),Z3581,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1303,(R Z4067 u107 107),Z1303,Z1303⟩,(R u70 Z1950 70),Z2695⟩,⟨⟨(R u65 Z835 65),Z3816,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1431,Z4138,Z1431,Z1431⟩,(R (R Z2169 u108 108) u122 122),Z2839⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3209 u122 122) u125 125),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1001,Z3945,Z1001,Z1001⟩,Z1583,(R u112 Z2411 112)⟩,⟨⟨Z477,Z3386,Z477,Z477⟩,⟨(R Z1184 u32 32),Z4016,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1784,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3613,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1350,(R Z4085 u53 53),Z1350,Z1350⟩,(R u71 Z1997 71),Z2753⟩,⟨⟨Z880,Z3854,Z880,Z880⟩,⟨(R Z1477 u125 125),(R Z4161 u53 53),(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u44 Z2238 44),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2896,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z3884,Z921,Z921⟩,Z1514,Z2311⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u112 Z3293 112),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),(R Z3969 u53 53),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1639,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨Z555,Z3500,Z555,Z555⟩,⟨(R u57 Z1226 57),Z4037,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1884,Z2651⟩,⟨⟨(R u71 Z729 71),Z3716,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1400 u32 32),(R Z4107 u100 100),(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u57 Z2074 57),Z2791⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z950,Z3912,Z950,Z950⟩,Z1534,(R Z2351 u48 48)⟩,⟨⟨(R u65 Z409 65),(R u112 Z3309 112),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1102 70),Z3985,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1685 65),(R u121 Z2531 121)⟩,⟨⟨(R Z601 u5 5),Z3550,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1274,Z4054,Z1274,Z1274⟩,(R u6 Z1923 6),Z2667⟩,⟨⟨(R u1 Z798 1),Z3767,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1417,(R Z4125 u107 107),Z1417,Z1417⟩,(R u44 Z2128 44),Z2814⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,(R Z3930 u53 53),Z981,Z981⟩,Z1567,Z2374⟩,⟨⟨Z454,Z3341,Z454,Z454⟩,⟨(R u71 Z1144 71),Z4003,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1743 u100 100),Z2580⟩,⟨⟨(R u6 Z641 6),Z3591,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1317 u122 122),(R Z4072 u53 53),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1965 7),(R Z2699 u100 100)⟩,⟨⟨Z847,Z3825,Z847,Z847⟩,⟨(R Z1453 u61 61),Z4149,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u44 Z2179 44),Z2844⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3950,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1614,Z2422⟩,⟨⟨Z490,Z3408,Z490,Z490⟩,⟨Z1191,(R Z4020 u100 100),Z1191,Z1191⟩,Z1800,Z2624⟩,⟨⟨(R u70 Z679 70),Z3641,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1370 u123 123),Z4089,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z2003 71),Z2767⟩,⟨⟨Z889,Z3861,Z889,Z889⟩,⟨Z1481,Z4165,Z1481,Z1481⟩,(R (R u44 Z2248 44) u48 48),Z2871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2883 u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z3873,Z897,Z897⟩,Z1491,Z2289⟩,⟨⟨(R u71 Z309 71),Z3245,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,(R Z3956 u100 100),Z1037,Z1037⟩,Z1621,(R u112 Z2465 112)⟩,⟨⟨Z506,Z3417,Z506,Z506⟩,⟨Z1200,Z4026,Z1200,Z1200⟩,Z1812,Z2639⟩,⟨⟨(R u7 Z701 7),Z3661,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1375,(R Z4095 u32 32),Z1375,Z1375⟩,Z2023,(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2902,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z929,Z3901,Z929,Z929⟩,Z1520,(R Z2323 u125 125)⟩,⟨⟨(R u1 Z373 1),(R u112 Z3298 112),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z3974,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1653 1),(R u57 Z2497 57)⟩,⟨⟨(R Z575 u108 108),Z3510,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 Z1246 121),(R Z4043 u53 53),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1895,Z2656⟩,⟨⟨Z768,Z3733,Z768,Z768⟩,⟨Z1406,(R Z4112 u100 100),Z1406,Z1406⟩,(R u57 Z2083 57),Z2797⟩⟩,⟨⟨⟨Z162,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z162,Z162⟩,⟨Z962,Z3917,Z962,Z962⟩,Z1550,Z2360⟩,⟨⟨Z424,Z3319,Z424,Z424⟩,⟨(R u7 Z1116 7),(R Z3990 u32 32),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1701,Z2548⟩,⟨⟨Z613,Z3569,Z613,Z613⟩,⟨(R Z1292 u58 58),Z4060,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1938 70),Z2680⟩,⟨⟨(R u65 Z821 65),Z3780,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1422,(R Z4130 u107 107),Z1422,Z1422⟩,Z2150,(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3184 u58 58) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z3935,Z990,Z990⟩,Z1573,Z2395⟩,⟨⟨Z466,Z3375,Z466,Z466⟩,⟨(R u71 Z1153 71),Z4008,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1748,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3599,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1322,(R Z4077 u32 32),Z1322,Z1322⟩,(R u7 Z1977 7),Z2739⟩,⟨⟨Z866,Z3830,Z866,Z866⟩,⟨Z1460,Z4154,Z1460,Z1460⟩,(R u44 Z2225 44),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2887,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z903,Z3877,Z903,Z903⟩,(R Z1505 u32 32),(R Z2301 u61 61)⟩,⟨⟨(R u71 Z313 71),(R (R Z3258 u123 123) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,(R Z3960 u107 107),Z1045,Z1045⟩,Z1629,(R u112 Z2475 112)⟩,⟨⟨(R Z525 u107 107),Z3443,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1210,Z4030,Z1210,Z1210⟩,Z1857,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z714 71),Z3680,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1383,(R Z4099 u32 32),Z1383,Z1383⟩,(R u112 Z2045 112),Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2907,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z937,Z3905,Z937,Z937⟩,Z1526,(R Z2328 u125 125)⟩,⟨⟨(R u1 Z386 1),(R u112 Z3302 112),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1089 70),Z3978,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1673 65),(R u121 Z2516 121)⟩,⟨⟨(R Z579 u108 108),Z3517,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1255 121),Z4047,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1905,Z2660⟩,⟨⟨Z777,Z3742,Z777,Z777⟩,⟨Z1410,Z4117,Z1410,Z1410⟩,(R u121 Z2107 121),Z2803⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z973,Z3921,Z973,Z973⟩,(R Z1558 u32 32),Z2365⟩,⟨⟨Z437,Z3325,Z437,Z437⟩,⟨(R u7 Z1124 7),Z3994,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1715,(R Z2567 u58 58)⟩,⟨⟨Z622,Z3575,Z622,Z622⟩,⟨Z1296,(R Z4064 u32 32),Z1296,Z1296⟩,(R u70 Z1946 70),Z2688⟩,⟨⟨(R u65 Z830 65),Z3787,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1426,(R Z4135 u53 53),Z1426,Z1426⟩,(R (R Z2166 u108 108) u122 122),Z2836⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3205 u122 122) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z3942,Z998,Z998⟩,Z1579,Z2401⟩,⟨⟨Z472,Z3382,Z472,Z472⟩,⟨Z1163,Z4012,Z1163,Z1163⟩,Z1760,Z2601⟩,⟨⟨(R u70 Z667 70),Z3608,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1345 u59 59),Z4081,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1991 71),(R Z2750 u125 125)⟩,⟨⟨Z875,Z3839,Z875,Z875⟩,⟨Z1468,(R Z4158 u53 53),Z1468,Z1468⟩,(R u44 Z2232 44),Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2891,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,Z3881,Z913,Z913⟩,Z1511,Z2306⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1055 u69 69),Z3966,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1636,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R u44 Z542 44),Z3488,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u57 Z1220 57),Z4034,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1880,Z2648⟩,⟨⟨(R u71 Z723 71),Z3696,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1390,(R (R Z4103 u100 100) u107 107),Z1390,Z1390⟩,(R u57 Z2067 57),Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2911,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z3909,Z947,Z947⟩,Z1531,Z2339⟩,⟨⟨(R u65 Z402 65),(R u112 Z3306 112),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1097 70),Z3982,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1681 65),(R u121 Z2525 121)⟩,⟨⟨Z593,Z3545,Z593,Z593⟩,⟨(R u121 Z1261 121),(R Z4051 u100 100),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1918 6),Z2664⟩,⟨⟨Z786,Z3757,Z786,Z786⟩,⟨Z1414,Z4121,Z1414,Z1414⟩,Z2122,Z2811⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3104 u108 108) u122 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z977,Z3927,Z977,Z977⟩,Z1564,(R u112 Z2369 112)⟩,⟨⟨Z450,Z3335,Z450,Z450⟩,⟨(R u7 Z1130 7),Z3998,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1736,Z2573⟩,⟨⟨Z633,Z3582,Z633,Z633⟩,⟨Z1306,Z4068,Z1306,Z1306⟩,(R u70 Z1951 70),(R Z2696 u100 100)⟩,⟨⟨(R u65 Z837 65),Z3817,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1440,Z4139,Z1440,Z1440⟩,(R u44 Z2171 44),Z2840⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z3210 u122 122),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1002,Z3946,Z1002,Z1002⟩,Z1584,(R u112 Z2412 112)⟩,⟨⟨Z478,Z3388,Z478,Z478⟩,⟨(R Z1187 u32 32),Z4017,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R (R Z1794 u100 100) u107 107),(R Z2616 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3620,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1353,Z4086,Z1353,Z1353⟩,(R u71 Z1999 71),Z2764⟩,⟨⟨Z882,Z3858,Z882,Z882⟩,⟨(R Z1478 u125 125),Z4162,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u44 Z2239 44),Z2860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2897,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,Z3885,Z924,Z924⟩,Z1516,Z2313⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3294,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),(R Z3970 u53 53),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1644 1),(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨Z559,Z3501,Z559,Z559⟩,⟨(R u57 Z1229 57),(R Z4038 u107 107),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1886,Z2652⟩,⟨⟨(R u71 Z730 71),Z3718,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1402,(R (R Z4108 u53 53) u100 100),Z1402,Z1402⟩,(R u57 Z2076 57),Z2792⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,(R Z3913 u32 32),Z951,Z951⟩,Z1545,(R u112 Z2356 112)⟩,⟨⟨(R u65 Z411 65),(R u112 Z3310 112),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1103 70),Z3986,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1687,(R u121 Z2532 121)⟩,⟨⟨(R Z602 u5 5),Z3563,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1277,Z4056,Z1277,Z1277⟩,(R u6 Z1924 6),Z2674⟩,⟨⟨(R u1 Z802 1),Z3774,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1418,(R Z4126 u107 107),Z1418,Z1418⟩,(R u44 Z2130 44),Z2815⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z983,Z3931,Z983,Z983⟩,Z1569,Z2380⟩,⟨⟨Z457,Z3351,Z457,Z457⟩,⟨(R u71 Z1146 71),Z4004,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1744,Z2583⟩,⟨⟨(R u6 Z642 6),Z3593,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1318 u122 122),Z4073,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1967 7),Z2729⟩,⟨⟨Z854,Z3826,Z854,Z854⟩,⟨(R Z1454 u61 61),Z4150,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2181,Z2845⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1031,Z3952,Z1031,Z1031⟩,Z1616,Z2424⟩,⟨⟨Z493,Z3410,Z493,Z493⟩,⟨Z1193,Z4021,Z1193,Z1193⟩,(R u44 Z1801 44),Z2626⟩,⟨⟨Z682,Z3644,Z682,Z682⟩,⟨(R Z1371 u123 123),(R (R Z4090 u32 32) u100 100),(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u71 Z2004 71),Z2768⟩,⟨⟨Z892,Z3862,Z892,Z892⟩,⟨Z1486,Z4166,Z1486,Z1486⟩,(R (R u44 Z2249 44) u48 48),Z2875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2884 u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z3874,Z898,Z898⟩,Z1499,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3246,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,Z3957,Z1039,Z1039⟩,Z1623,(R u112 Z2469 112)⟩,⟨⟨Z512,Z3424,Z512,Z512⟩,⟨Z1202,(R Z4027 u53 53),Z1202,Z1202⟩,(R u44 Z1817 44),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z703 7),Z3663,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1377,(R Z4096 u32 32),Z1377,Z1377⟩,(R Z2033 u48 48),Z2780⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2903,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z931,Z3902,Z931,Z931⟩,Z1522,(R Z2325 u125 125)⟩,⟨⟨(R u1 Z376 1),Z3299,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z3975,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1656 1),(R u57 Z2502 57)⟩,⟨⟨(R Z576 u108 108),Z3512,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 Z1249 121),Z4044,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1900 u69 69),Z2657⟩,⟨⟨(R u112 Z769 112),Z3735,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1407,(R Z4113 u107 107),Z1407,Z1407⟩,(R u121 Z2096 121),Z2800⟩⟩,⟨⟨⟨Z163,Z3052,Z163,Z163⟩,⟨Z964,Z3918,Z964,Z964⟩,Z1552,Z2361⟩,⟨⟨Z427,Z3320,Z427,Z427⟩,⟨(R u7 Z1118 7),(R Z3991 u100 100),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1705,(R Z2562 u58 58)⟩,⟨⟨Z616,Z3570,Z616,Z616⟩,⟨(R Z1293 u58 58),Z4061,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1940 70),Z2682⟩,⟨⟨(R u65 Z824 65),Z3783,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1423,(R Z4131 u107 107),Z1423,Z1423⟩,Z2152,Z2833⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3198,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z992,Z3936,Z992,Z992⟩,Z1575,Z2396⟩,⟨⟨Z468,Z3376,Z468,Z468⟩,⟨(R u71 Z1155 71),Z4009,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1749,(R Z2592 u122 122)⟩,⟨⟨Z656,Z3602,Z656,Z656⟩,⟨Z1327,(R Z4078 u100 100),Z1327,Z1327⟩,(R u7 Z1978 7),Z2745⟩,⟨⟨Z868,Z3833,Z868,Z868⟩,⟨Z1462,Z4155,Z1462,Z1462⟩,(R u44 Z2226 44),Z2853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2888,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z3878,Z905,Z905⟩,Z1508,(R Z2302 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3259 u123 123) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z3961,Z1048,Z1048⟩,Z1630,(R u112 Z2476 112)⟩,⟨⟨(R Z526 u107 107),Z3445,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1212,Z4031,Z1212,Z1212⟩,Z1863,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z717 71),Z3684,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1384,(R Z4100 u32 32),Z1384,Z1384⟩,(R u112 Z2051 112),Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2908,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z939,Z3906,Z939,Z939⟩,Z1528,Z2329⟩,⟨⟨Z391,Z3303,Z391,Z391⟩,⟨(R u70 Z1091 70),Z3979,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1675 65),(R u121 Z2519 121)⟩,⟨⟨Z580,Z3519,Z580,Z580⟩,⟨(R u121 Z1257 121),Z4048,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u6 Z1912 6),Z2661⟩,⟨⟨(R u112 Z778 112),Z3746,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1411,(R Z4118 u53 53),Z1411,Z1411⟩,(R u121 Z2109 121),Z2804⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3100 u122 122) u123 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z974,Z3922,Z974,Z974⟩,Z1561,(R u112 Z2366 112)⟩,⟨⟨Z440,Z3328,Z440,Z440⟩,⟨(R u7 Z1126 7),(R Z3995 u107 107),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1724,Z2568⟩,⟨⟨Z625,Z3577,Z625,Z625⟩,⟨Z1297,(R Z4065 u100 100),Z1297,Z1297⟩,(R u70 Z1947 70),Z2691⟩,⟨⟨(R u65 Z832 65),Z3789,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1427,Z4136,Z1427,Z1427⟩,(R (R Z2167 u108 108) u122 122),Z2837⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3206 u122 122) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z3943,Z999,Z999⟩,Z1581,(R Z2404 u48 48)⟩,⟨⟨Z473,Z3384,Z473,Z473⟩,⟨Z1170,Z4013,Z1170,Z1170⟩,Z1763,Z2607⟩,⟨⟨(R u70 Z668 70),Z3610,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1346 u59 59),Z4083,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1993 71),(R Z2751 u125 125)⟩,⟨⟨Z876,Z3840,Z876,Z876⟩,⟨Z1471,(R Z4159 u53 53),Z1471,Z1471⟩,(R u44 Z2233 44),Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2892,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z916,Z3882,Z916,Z916⟩,Z1512,Z2307⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3291,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1056 u69 69),Z3967,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1637,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨(R u44 Z543 44),Z3491,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1223 57),(R Z4035 u32 32),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1881,Z2649⟩,⟨⟨(R u71 Z726 71),Z3708,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1391,(R Z4104 u100 100),Z1391,Z1391⟩,(R u57 Z2070 57),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2926 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z948,Z3910,Z948,Z948⟩,Z1532,Z2346⟩,⟨⟨(R u65 Z403 65),(R u112 Z3307 112),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1099 70),Z3983,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1682 65),(R u121 Z2528 121)⟩,⟨⟨Z596,Z3546,Z596,Z596⟩,⟨Z1263,Z4052,Z1263,Z1263⟩,(R u6 Z1920 6),Z2665⟩,⟨⟨Z792,Z3763,Z792,Z792⟩,⟨Z1415,Z4122,Z1415,Z1415⟩,Z2124,Z2812⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3158,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,Z3928,Z978,Z978⟩,Z1565,(R u112 Z2371 112)⟩,⟨⟨Z451,Z3337,Z451,Z451⟩,⟨(R u71 Z1139 71),Z4001,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1741 u100 100),Z2577⟩,⟨⟨(R u6 Z635 6),Z3585,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1307,Z4070,Z1307,Z1307⟩,Z1952,(R Z2697 u100 100)⟩,⟨⟨Z840,Z3823,Z840,Z840⟩,⟨(R Z1450 u61 61),Z4147,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u44 Z2175 44),Z2841⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3211,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z3948,Z1003,Z1003⟩,Z1585,(R u112 Z2416 112)⟩,⟨⟨Z480,Z3390,Z480,Z480⟩,⟨(R Z1189 u32 32),Z4018,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R (R Z1796 u100 100) u107 107),(R Z2618 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3633,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1356,Z4087,Z1356,Z1356⟩,(R u71 Z2000 71),Z2765⟩,⟨⟨Z884,Z3859,Z884,Z884⟩,⟨(R Z1479 u125 125),Z4163,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u44 Z2243 44),Z2862⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2898,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,Z3886,Z925,Z925⟩,Z1517,Z2315⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3295,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z3971,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1647 1),Z2488⟩,⟨⟨Z564,Z3505,Z564,Z564⟩,⟨(R u57 Z1231 57),Z4039,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1889,Z2653⟩,⟨⟨(R u71 Z732 71),Z3719,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1403,(R Z4109 u100 100),Z1403,Z1403⟩,(R u57 Z2078 57),Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2942 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,(R Z3914 u32 32),Z952,Z952⟩,Z1546,(R u112 Z2357 112)⟩,⟨⟨(R u65 Z412 65),Z3312,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1105,Z3987,Z1105,Z1105⟩,Z1693,Z2537⟩,⟨⟨Z609,Z3564,Z609,Z609⟩,⟨Z1280,Z4057,Z1280,Z1280⟩,(R u6 Z1925 6),Z2675⟩,⟨⟨(R u1 Z804 1),Z3775,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1419,(R (R Z4127 u53 53) u107 107),Z1419,Z1419⟩,(R u44 Z2132 44),Z2823⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z3932,Z986,Z986⟩,Z1570,Z2382⟩,⟨⟨Z459,Z3352,Z459,Z459⟩,⟨(R u71 Z1148 71),(R Z4005 u53 53),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1745 u100 100),Z2586⟩,⟨⟨(R u6 Z644 6),Z3595,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1319 u122 122),Z4074,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1968 7),Z2730⟩,⟨⟨Z856,Z3827,Z856,Z856⟩,⟨Z1456,Z4151,Z1456,Z1456⟩,Z2183,Z2846⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,(R Z3953 u32 32),Z1032,Z1032⟩,Z1617,(R Z2434 u107 107)⟩,⟨⟨Z495,Z3412,Z495,Z495⟩,⟨Z1194,(R Z4022 u107 107),Z1194,Z1194⟩,(R u44 Z1804 44),Z2627⟩,⟨⟨Z686,Z3652,Z686,Z686⟩,⟨(R Z1372 u123 123),(R Z4091 u32 32),(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2005,Z2770⟩,⟨⟨Z894,Z3864,Z894,Z894⟩,⟨Z1487,Z4167,Z1487,Z1487⟩,Z2276,(R Z2880 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
