import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2438093 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 140754603065534) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 131953610063926) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866527) (lf 1843407)) (node (node (lf 647215) (lf 3260715) (lf 647215) (lf 647215)) (lf 4094009387) (lf 112713432342723) (lf 128108608413863)) (node (node (lf 3246879176145877762056) (lf 13422862408) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 3691405347) (lf 6241787981) (lf 68726792478821)) (node (node (lf 1319071) (lf 13422960712) (lf 1319071) (lf 1319071)) (lf 855787295844155546) (lf 50583441129540) (lf 140203773485231))) (node (node (node (lf 303109) (lf 3195139) (lf 303109) (lf 303109)) (node (lf 6715398561535624495238) (lf 125357211287616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 292768064666533920) (lf 53332488683552)) (node (node (lf 663569) (lf 3342661) (lf 663569) (lf 663569)) (lf 15906218149) (lf 13893181639) (lf 7047274537)) (node (node (lf 50031738707987) (lf 17046741118) (lf 50031738707987) (lf 50031738707987)) (lf 252231819058266134) (lf 5436465227) (lf 132507057873101)) (node (node (lf 87046200935750735069642768) (lf 17046839422) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557187757) (lf 53332287234073) (lf 508966138500743216))) (node (node (node (lf 40134926082057) (lf 3293453) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 126458467762266) (lf 128104447402149) (lf 128104447402149)) (lf 106115557105825) (lf 6778806307)) (node (node (lf 1220629) (lf 3178861) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 128107132035269) (lf 132506789404841)) (node (node (lf 1946378261) (lf 12886007872) (lf 1946378261) (lf 1946378261)) (lf 4362543145) (lf 1712209) (lf 9298240007367613317292)) (node (node (lf 2885984291) (lf 100066832859176) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 14698504347) (lf 9445818464106941382832))) (node (node (node (lf 9887797121271134814212) (lf 3162395) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831894059) (lf 128658296356966) (lf 58827831894059) (lf 58827831894059)) (lf 5570650179) (lf 486445941139456036)) (node (node (lf 10256632915856606773254) (lf 1187845) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 91882494582086001678942224) (lf 12175328519692063703115) (lf 495455339820105802)) (node (node (lf 14832378013) (lf 16912539772) (lf 14832378013) (lf 14832378013)) (lf 864792845361676440) (lf 132506252353741) (lf 69826438291535)) (node (node (lf 99517145063587) (lf 14631207002) (lf 99517145063587) (lf 99517145063587)) (lf 69823216672799) (lf 68725987057693) (lf 68726725247036)))) (node (node (node (node (lf 1335429) (lf 141304358904033) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 109963645616186) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588751548590) (lf 17114603679)) (node (node (lf 1695889) (lf 3260721) (lf 1695889) (lf 1695889)) (lf 7315267629) (lf 8412634141899923931268) (lf 1071984270166769830)) (node (node (lf 88520954929289) (lf 15033475168) (lf 88520954929289) (lf 88520954929289)) (lf 11289668611578869858322) (lf 7315628109) (lf 68726792478765)) (node (node (lf 12819095703) (lf 15033573472) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 50583441014804) (lf 9372026984762366017710))) (node (node (node (lf 1351813) (lf 3293443) (lf 1351813) (lf 1351813)) (node (lf 8486322024707295297670) (lf 138551351017536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691421881) (lf 17248821469)) (node (node (lf 1712273) (lf 3260743) (lf 1712273) (lf 1712273)) (lf 3288719403) (lf 127007486173379) (lf 62129454227497)) (node (node (lf 102815008792731) (lf 1187975) (lf 102815008792731) (lf 102815008792731)) (lf 101717107859607) (lf 7449731147) (lf 130307900350637)) (node (node (lf 123705863954585) (lf 102264782405656) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665309) (lf 15101272217) (lf 141303419363537))) (node (node (node (lf 110512261243017) (lf 3244303) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121808009) (lf 139652607492186) (lf 97318121808009) (lf 97318121808009)) (lf 141300197630113) (lf 7181459523)) (node (node (lf 10182728842672787832836) (lf 3162479) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040452263) (lf 7969930299079227113608) (lf 128108474212521)) (node (node (lf 4093911069) (lf 14630838362) (lf 4093911069) (lf 4093911069)) (lf 106115288719541) (lf 62128917192781) (lf 62129856929871)) (node (node (lf 6644097059) (lf 119858042454056) (lf 6644097059) (lf 6644097059)) (lf 69823350956091) (lf 53332555817037) (lf 679987))) (node (node (node (lf 1417349) (lf 3178785) (lf 1417349) (lf 1417349)) (node (lf 129204361732267) (lf 131957099724906) (lf 129204361732267) (lf 129204361732267)) (lf 13624729795) (lf 130307766132933)) (node (node (lf 100615985504407) (lf 10201636888) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783085) (lf 129207314784459) (lf 131407546245323)) (node (node (lf 8117414157133615939732) (lf 10201735192) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638710399003) (lf 8855446076609906966672) (lf 132507192090855)) (node (node (lf 99517413531813) (lf 15704948842) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405487) (lf 139103322218715) (lf 16980484285)))) (node (node (node (node (lf 1597575) (lf 141304224686273) (lf 1597575) (lf 1597575)) (node (lf 127004935774371) (lf 126456320278586) (lf 127004935774371) (lf 127004935774371)) (lf 9371806279240076607646) (lf 17114554575)) (node (node (lf 1433759) (lf 3178809) (lf 1433759) (lf 1433759)) (lf 11879686315) (lf 1630279) (lf 1908841)) (node (node (lf 7969714099905612644488) (lf 15436128358) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685058213) (lf 14027432133) (lf 68727060930637)) (node (node (lf 35736342749209) (lf 15436226662) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860061) (lf 14497136790) (lf 1974385))) (node (node (node (lf 188423) (lf 3211529) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 125357748158536) (lf 26940786647049) (lf 26940786647049)) (lf 106115691389105) (lf 15101206689)) (node (node (lf 3422724115) (lf 3195211) (lf 3422724115) (lf 3422724115)) (lf 7449468971) (lf 1646665) (lf 7584161865)) (node (node (lf 102815008776339) (lf 11275395112) (lf 102815008776339) (lf 102815008776339)) (lf 101167352037526) (lf 1712335) (lf 132507057823949)) (node (node (lf 123708011454621) (lf 123155503644696) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138589) (lf 50583642456138) (lf 141303419347153))) (node (node (node (lf 237585) (lf 3178773) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 131956428636256) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595480224) (lf 57731139264581)) (node (node (lf 99516339658901) (lf 3252619) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622121) (lf 8560262142083443753096) (lf 1049465172316979368)) (node (node (lf 6241624093) (lf 15301927012) (lf 6241624093) (lf 6241624093)) (lf 106115288719513) (lf 101553901350691461298487312) (lf 62129856897071)) (node (node (lf 11476967587) (lf 128654135607336) (lf 11476967587) (lf 11476967587)) (lf 69823350956079) (lf 8389369947) (lf 1876149))) (node (node (node (lf 1679533) (lf 3195173) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 139654083887216) (lf 102816082649251) (lf 102816082649251)) (lf 55530236715075) (lf 15906676933)) (node (node (lf 12282159251) (lf 1474693) (lf 12282159251) (lf 12282159251)) (lf 132504104607919) (lf 129207314768067) (lf 130857723322570)) (node (node (lf 4228128799) (lf 1474705) (lf 4228128799) (lf 4228128799)) (lf 279256166205636650) (lf 679955) (lf 140203907735783)) (node (node (lf 8412490009117514285188) (lf 102266795671606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691372703) (lf 139103322218701) (lf 1040494)))) (node (node (node (node (lf 873787397950718084) (lf 1157564759124213952) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059360931) (lf 139650460008506) (lf 100617059360931) (lf 100617059360931)) (lf 35738222010401) (lf 1144037465285836958)) (node (node (lf 1187857) (lf 3277119) (lf 1187857) (lf 1187857)) (lf 11879686309) (lf 12027628456416746422278) (lf 57731273498665)) (node (node (lf 7969822190145161560200) (lf 16107217008) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638441930791) (lf 15906480325) (lf 110016382146554406048989228)) (node (node (lf 53328528777241) (lf 16107315312) (lf 53328528777241) (lf 53328528777241)) (lf 11658900736126696767532) (lf 6510288921) (lf 62129722499121))) (node (node (node (lf 1237127) (lf 3178765) (lf 1237127) (lf 1237127)) (node (lf 3837174995301750325256) (lf 138551887888456) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197744801) (lf 9445746396616225063072)) (node (node (lf 10134659219) (lf 3211601) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 3837319128084159971336) (lf 132506789404901)) (node (node (lf 837756402579759250) (lf 12214919222) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362543159) (lf 16040714443) (lf 9298240007368016167116)) (node (node (lf 8265006124671624773776) (lf 131951596797976) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7084401006900703232156) (lf 50033282596890) (lf 9445818464107210014928))) (node (node (node (lf 368645) (lf 3162391) (lf 368645) (lf 368645)) (node (lf 8560118009301034123400) (lf 128658162139236) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4765294659) (lf 59930430971973)) (node (node (lf 30238247673875) (lf 1105925) (lf 30238247673875) (lf 30238247673875)) (lf 62125695672361) (lf 58829979639883) (lf 61030211084363)) (node (node (lf 12684861595) (lf 15704580202) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 132505178595529) (lf 61030076833871)) (node (node (lf 24741763391523) (lf 12215287862) (lf 24741763391523) (lf 24741763391523)) (lf 69823216705591) (lf 6510321741) (lf 8389492828))) (node (node (node (lf 647185) (lf 3211559) (lf 647185) (lf 647185)) (lf 837765199746654370) (lf 55530505183301) (lf 495453140528414790)) (node (node (lf 18143619751945) (lf 12483338298) (lf 18143619751945) (lf 18143619751945)) (lf 132504104607913) (lf 5167996997) (lf 130857655943338)) (node (node (lf 279240771163602966) (lf 12483436602) (lf 279240771163602966) (lf 279240771163602966)) (lf 103916399583387) (lf 6241804309) (lf 140203773485287)) (node (node (lf 30239321546787) (lf 123157516910646) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309487) (lf 1843419) (lf 8523726910))))) (node (node (node (node (node (lf 548899) (lf 141304359002353) (lf 548899) (lf 548899)) (node (lf 56628540137507) (lf 138550679928886) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833775) (lf 2089185)) (node (node (lf 9961593105864873607174) (lf 3309867) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315234859) (lf 125907571876035) (lf 131407143297191)) (node (node (lf 88520954929301) (lf 14630469637) (lf 88520954929301) (lf 88520954929301)) (lf 3691405331) (lf 7315529805) (lf 59930565189709)) (node (node (lf 10671579287) (lf 14630469649) (lf 10671579287) (lf 10671579287)) (lf 103366643761306) (lf 50583441129492) (lf 140203773452495))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 8486285992611741450374) (lf 126456722931776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 292768064666468384) (lf 53332488618016)) (node (node (lf 1187977) (lf 3162439) (lf 1187977) (lf 1187977)) (lf 15906349229) (lf 127007486189767) (lf 57731273269289)) (node (node (lf 10404224882845128286226) (lf 139271) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 279253966913847318) (lf 5436465223) (lf 132507057873069)) (node (node (lf 87046201075363972919820304) (lf 92369177608216) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115557187741) (lf 6510288921) (lf 132507192107241))) (node (node (node (lf 79790579942186610048679940) (lf 3326221) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 128657491050586) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728433) (lf 7181492323)) (node (node (lf 1677893651) (lf 3195245) (lf 1677893651) (lf 1677893651)) (lf 12819226795) (lf 128107668906181) (lf 128108608430249)) (node (node (lf 4093878299) (lf 13422362631) (lf 4093878299) (lf 4093878299)) (lf 4362543129) (lf 53331750412361) (lf 1957999)) (node (node (lf 3422855203) (lf 102265856147496) (lf 3422855203) (lf 3422855203)) (lf 35738356244535) (lf 120960977551514) (lf 9445818463007429755056))) (node (node (node (lf 1286289) (lf 3195163) (lf 1286289) (lf 1286289)) (node (lf 10994520702001000833058) (lf 131956831289446) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 3615931174303144902723) (lf 468429893160960036)) (node (node (lf 87421443301523) (lf 1089553) (lf 87421443301523) (lf 87421443301523)) (lf 91882494649641645491191824) (lf 120410416455883) (lf 495455339820105770)) (node (node (lf 12684861589) (lf 17046683655) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 132506252353737) (lf 69826438291503)) (node (node (lf 125905424130211) (lf 15033860192) (lf 125905424130211) (lf 125905424130211)) (lf 96111964126363120197550110) (lf 8389369933) (lf 17249050861)))) (node (node (node (node (lf 1597573) (lf 141304358904001) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 119859250413626) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371810785588751548574) (lf 1794255)) (node (node (lf 1302663) (lf 3309873) (lf 1302663) (lf 1302663)) (lf 4094009381) (lf 1026930679425286276) (lf 127558852591782)) (node (node (lf 101715631349911) (lf 15301640197) (lf 101715631349911) (lf 101715631349911)) (lf 12685090997) (lf 14027432139) (lf 68727060930661)) (node (node (lf 1302679) (lf 15301640209) (lf 1302679) (lf 1302679)) (lf 35738222026781) (lf 1777815) (lf 9372026984762365821102))) (node (node (node (lf 1613957) (lf 3326211) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 139650862661696) (lf 1384489) (lf 1384489)) (lf 106115691421873) (lf 15101304993)) (node (node (lf 1204243) (lf 3293511) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 15503777987) (lf 7047258185)) (node (node (lf 120407194837147) (lf 10200743943) (lf 120407194837147) (lf 120407194837147)) (lf 105015642742935) (lf 7449731143) (lf 139104127639757)) (node (node (lf 123708011454623) (lf 105563317338136) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021037) (lf 14564270233) (lf 141303419347177))) (node (node (node (lf 6198790635083801870468) (lf 3260687) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 125359358771296) (lf 128104984289445) (lf 128104984289445)) (lf 7121298999747529801888) (lf 7181459491)) (node (node (lf 86321931657363) (lf 3285391) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 8560226109437932765320) (lf 132506789159081)) (node (node (lf 6241394717) (lf 15033171975) (lf 6241394717) (lf 6241394717)) (lf 101717107974313) (lf 62128917192777) (lf 62129856929839)) (node (node (lf 3422904355) (lf 123156577386536) (lf 3422904355) (lf 3422904355)) (lf 35738356211759) (lf 68725987057755) (lf 6577340466))) (node (node (node (lf 1679493) (lf 3211553) (lf 1679493) (lf 1679493)) (node (lf 102815948431523) (lf 138554169589866) (lf 102815948431523) (lf 102815948431523)) (lf 111063963566275) (lf 15638241477)) (node (node (lf 10671562903) (lf 11274616837) (lf 10671562903) (lf 10671562903)) (lf 132503030849709) (lf 120410416439491) (lf 131407546245291)) (node (node (lf 1302559) (lf 11274616849) (lf 1302559) (lf 1302559)) (lf 33539064487963) (lf 8855446076609906933904) (lf 140203907735787)) (node (node (lf 125905692598437) (lf 16107602032) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405471) (lf 123709890977949) (lf 16980353213)))) (node (node (node (node (lf 1335443) (lf 141304224555201) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 128655343566906) (lf 100617059377319) (lf 100617059377319)) (lf 1581121) (lf 17114554527)) (node (node (lf 1695903) (lf 3178813) (lf 1695903) (lf 1695903)) (lf 11611234469) (lf 56629748359235) (lf 62129454243941)) (node (node (lf 7969822190145161576596) (lf 15704342533) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12148056213) (lf 14832771277) (lf 68727060930605)) (node (node (lf 53328528793625) (lf 15704342545) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311917) (lf 1777753) (lf 62129856946257))) (node (node (node (lf 319495) (lf 3227913) (lf 319495) (lf 319495)) (node (lf 2066251531580122365960) (lf 126457259802696) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 141300197744825) (lf 17248821409)) (node (node (lf 1812127763) (lf 3244363) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 44535120437257) (lf 7584161833)) (node (node (lf 120407194820755) (lf 1474567) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552431766) (lf 16040730831) (lf 132507057823917)) (node (node (lf 123708011454617) (lf 125354526933016) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472885) (lf 50583642456090) (lf 141303419347121))) (node (node (node (lf 368657) (lf 3195157) (lf 368657) (lf 368657)) (node (lf 8560118009301034123428) (lf 138553498501216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933327044768) (lf 59930162520133)) (node (node (lf 702645114753925252) (lf 3187075) (lf 702645114753925252) (lf 702645114753925252)) (lf 62125695688745) (lf 1663051) (lf 1080992019110232232)) (node (node (lf 3394471143134332141588) (lf 15435874311) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 101717107875993) (lf 101553901350691461164236816) (lf 69826572574799)) (node (node (lf 11476983971) (lf 131952670539816) (lf 11476983971) (lf 11476983971)) (lf 69823350956063) (lf 6241869853) (lf 16913301684))) (node (node (node (lf 918828892453732484) (lf 3227941) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361715875) (lf 139654889193596) (lf 129204361715875) (lf 129204361715875)) (lf 5167947843) (lf 130307497435301)) (node (node (lf 12282224791) (lf 12214255621) (lf 12282224791) (lf 12282224791)) (lf 106114751766697) (lf 981897982156300482) (lf 130857723322538)) (node (node (lf 2080595991) (lf 12214255633) (lf 2080595991) (lf 2080595991)) (lf 279256166205636634) (lf 6107586627) (lf 132507192058063)) (node (node (lf 8412526040113556504708) (lf 105565330604086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117047) (lf 139103322218653) (lf 8523726910)))) (node (node (node (node (lf 1089541) (lf 1157563658807279808) (lf 1089541) (lf 1089541)) (node (lf 127005338427555) (lf 109964048269376) (lf 127005338427555) (lf 127005338427555)) (lf 35738221944865) (lf 1843297)) (node (node (lf 139273) (lf 3309887) (lf 139273) (lf 139273)) (lf 12685025453) (lf 12027736546106338197510) (lf 7584161895)) (node (node (lf 1269787) (lf 16912449541) (lf 1269787) (lf 1269787)) (lf 34638307581975) (lf 15906611405) (lf 110016824881924623630434348)) (node (node (lf 53330676293661) (lf 16912449553) (lf 53330676293661) (lf 53330676293661)) (lf 11658900734477227884572) (lf 729161) (lf 508967238281003088))) (node (node (node (lf 1368199) (lf 3195149) (lf 1368199) (lf 1368199)) (node (lf 3837174995301750308872) (lf 139651399532616) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115557171377) (lf 6913040483)) (node (node (lf 10403094675) (lf 3244369) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 3837319128084159954952) (lf 128108608659657)) (node (node (lf 981871590655615122) (lf 12482723847) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825655849) (lf 1695943) (lf 9298240007368016167084)) (node (node (lf 8265006124671624741008) (lf 138548666662936) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9298023808194401632412) (lf 14832853195) (lf 9445818464107210014896))) (node (node (node (lf 368669) (lf 3211543) (lf 368669) (lf 368669)) (node (lf 8560118009301034107016) (lf 131956697071716) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033730115) (lf 59930430971941)) (node (node (lf 30238650343447) (lf 1089543) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446957) (lf 58829979607107) (lf 59930565173323)) (node (node (lf 14832345243) (lf 16107044871) (lf 14832345243) (lf 14832345243)) (lf 106115288604825) (lf 132506252353743) (lf 61030076833839)) (node (node (lf 55528088969251) (lf 12483723322) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705583) (lf 8389402717) (lf 8389492796))) (node (node (node (lf 253959) (lf 3227943) (lf 253959) (lf 253959)) (lf 1053937981860438178) (lf 6778593349) (lf 495453140528414758)) (node (node (lf 3246879176145877778452) (lf 12885426181) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 7084346957107568115856) (lf 6241755211) (lf 1941613)) (node (node (lf 10805829787) (lf 12885426193) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 5570600981) (lf 131407411994831)) (node (node (lf 56627600613411) (lf 125356540198966) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309471) (lf 15101288655) (lf 17249067247))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141304359002337) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540203047) (lf 139650191573046) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833759) (lf 1843359)) (node (node (lf 1302673) (lf 3178801) (lf 1302673) (lf 1302673)) (lf 3288703013) (lf 125907840311491) (lf 130857454854342)) (node (node (lf 84122774184073) (lf 14630821978) (lf 84122774184073) (lf 84122774184073)) (lf 3959840803) (lf 6241755205) (lf 59930565189677)) (node (node (lf 12819095707) (lf 14630920282) (lf 12819095707) (lf 12819095707)) (lf 104466155389082) (lf 48384015106068) (lf 140203773452463))) (node (node (node (lf 1122437) (lf 3227907) (lf 1122437) (lf 1122437)) (node (lf 8486322021408760414342) (lf 128655746220096) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 292768064398032928) (lf 53332220182560)) (node (node (lf 1319057) (lf 3211591) (lf 1319057) (lf 1319057)) (lf 8707709976289488486564) (lf 15503794375) (lf 7584161893)) (node (node (lf 10404368998033204142098) (lf 1187847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 279253416822489110) (lf 7449747535) (lf 139104127639781)) (node (node (lf 123705863954589) (lf 12080840728) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472891) (lf 5973286937) (lf 141303419363561))) (node (node (node (lf 79791760533807327459983364) (lf 3162383) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160359) (lf 131956025983066) (lf 128105521160359) (lf 128105521160359)) (lf 106115288670369) (lf 6913024067)) (node (node (lf 1946329107) (lf 3309933) (lf 1946329107) (lf 1946329107)) (lf 16040452267) (lf 128106595131529) (lf 132506789388489)) (node (node (lf 6241361947) (lf 13422878792) (lf 6241361947) (lf 6241361947)) (lf 3825541145) (lf 62128917192783) (lf 62129856929895)) (node (node (lf 2886000675) (lf 105564391079976) (lf 2886000675) (lf 2886000675)) (lf 35738356244527) (lf 1810525) (lf 811091))) (node (node (node (lf 1417361) (lf 3244315) (lf 1417361) (lf 1417361)) (node (lf 10994736874783114616866) (lf 138553901154406) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13356277955) (lf 486445941139210276)) (node (node (lf 100615582834835) (lf 1187973) (lf 100615582834835) (lf 100615582834835)) (lf 91882494649641645356941328) (lf 129206509478091) (lf 486447590205374506)) (node (node (lf 14832345237) (lf 17046757502) (lf 14832345237) (lf 14832345237)) (lf 34638710399027) (lf 8265082710607389065360) (lf 110620845065368920025317422)) (node (node (lf 99517413499043) (lf 15302295652) (lf 99517413499043) (lf 99517413499043)) (lf 96114251522628260181950494) (lf 8389369885) (lf 17249050845)))) (node (node (node (node (lf 1204359) (lf 141304358772929) (lf 1204359) (lf 1204359)) (node (lf 96218610196643) (lf 123157785346106) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751483038) (lf 2089179)) (node (node (lf 1433735) (lf 3195187) (lf 1433735) (lf 1433735)) (lf 7315234853) (lf 1026932878448541828) (lf 1071984270166769830)) (node (node (lf 88520954912905) (lf 15301910628) (lf 88520954912905) (lf 88520954912905)) (lf 12416622757) (lf 13758980293) (lf 62129722662989)) (node (node (lf 1564831) (lf 15302008932) (lf 1564831) (lf 1564831)) (lf 68723839311931) (lf 14564253847) (lf 9372026984762097385646))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 119860189937736) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421857) (lf 15101272225)) (node (node (lf 1543675923) (lf 3342663) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 15503843527) (lf 7047258153)) (node (node (lf 102814874558611) (lf 10201653272) (lf 102814874558611) (lf 102814874558611)) (lf 104465954168998) (lf 14027448523) (lf 139104127639725)) (node (node (lf 106113677893785) (lf 109961363914776) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021021) (lf 123709622395033) (lf 132507057856721))) (node (node (node (lf 7379382255801213173892) (lf 3293455) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521225897) (lf 126458870415456) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595545776) (lf 1876069)) (node (node (lf 99516071190675) (lf 3309935) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 8560262138234951729288) (lf 1080992019110461640)) (node (node (lf 4093878293) (lf 15033491552) (lf 4093878293) (lf 4093878293)) (lf 101717107974297) (lf 101553310987325458780586000) (lf 69826572574823)) (node (node (lf 3615787041520735256611) (lf 125355600674856) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738356211743) (lf 53332555816989) (lf 2072805))) (node (node (node (lf 1417373) (lf 3277089) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 139653681234026) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 15638241445)) (node (node (lf 12282175639) (lf 11275378728) (lf 12282175639) (lf 12282175639)) (lf 106114751783081) (lf 129206509461699) (lf 130307900137643)) (node (node (lf 2214846491) (lf 11275477032) (lf 2214846491) (lf 2214846491)) (lf 34638576115755) (lf 745555) (lf 132507192090831)) (node (node (lf 125906229469349) (lf 16912908412) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117051) (lf 139103053766861) (lf 1153060608667254972)))) (node (node (node (node (lf 1597587) (lf 141303419248833) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 131953878499386) (lf 127005338443943) (lf 127005338443943)) (lf 35738356260897) (lf 2089167)) (node (node (lf 1695919) (lf 3277117) (lf 1695919) (lf 1695919)) (lf 12684992683) (lf 56630151028807) (lf 7047274597)) (node (node (lf 7969822186296669536392) (lf 15704563818) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163456660) (lf 15906513101) (lf 68726792429645)) (node (node (lf 53330676293663) (lf 15704662122) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311901) (lf 6510288969) (lf 62129856946225))) (node (node (node (lf 581639) (lf 3293449) (lf 581639) (lf 581639)) (node (lf 3837174995301750325284) (lf 128656283091016) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691323553) (lf 123709890961617)) (node (node (lf 3422773267) (lf 3342667) (lf 3422773267) (lf 3422773267)) (lf 7449468967) (lf 3837319128084159971396) (lf 62129453998121)) (node (node (lf 120409073901723) (lf 1474695) (lf 120409073901723) (lf 120409073901723)) (lf 104465886920854) (lf 13893198023) (lf 139104396091597)) (node (node (lf 7084274890716363292816) (lf 126454038577176) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472877) (lf 50583642390554) (lf 141303419314385))) (node (node (node (lf 630801) (lf 3227925) (lf 630801) (lf 630801)) (node (lf 8560081976655523119240) (lf 139653010145376) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602263833815416992) (lf 59930162520101)) (node (node (lf 810733704834072708) (lf 3219847) (lf 810733704834072708) (lf 810733704834072708)) (lf 62126769446959) (lf 58829979623499) (lf 1080992018976014504)) (node (node (lf 10805813403) (lf 15436144742) (lf 10805813403) (lf 10805813403)) (lf 106115288703145) (lf 114912858317001) (lf 69826572574767)) (node (node (lf 93469629776035) (lf 138549740404776) (lf 93469629776035) (lf 93469629776035)) (lf 34638576148527) (lf 68725718605901) (lf 2072701))) (node (node (node (lf 253969) (lf 3309861) (lf 253969) (lf 253969)) (lf 129205167055019) (lf 6778560579) (lf 1062977070777794724)) (node (node (lf 6715326495144419672198) (lf 12214902838) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 132503030833321) (lf 1053962173398221003) (lf 1071986469458493610)) (node (node (lf 4228112411) (lf 12215001142) (lf 4228112411) (lf 4228112411)) (lf 270248416591036442) (lf 6107586579) (lf 132507192058031)) (node (node (lf 8412526040113757855876) (lf 109963377180726) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117039) (lf 1135028616763637916) (lf 1040446)))) (node (node (node (node (lf 73733) (lf 3162371) (lf 73733) (lf 73733)) (node (lf 127005875298467) (lf 119859653066816) (lf 127005875298467) (lf 127005875298467)) (lf 2398355985748246003744) (lf 53332555735073)) (node (node (lf 270353) (lf 3350935) (lf 270353) (lf 270353)) (lf 15906250925) (lf 13490512067) (lf 62129454243913)) (node (node (lf 50031738724379) (lf 16912523388) (lf 50031738724379) (lf 50031738724379)) (lf 279253966913945638) (lf 8707854109071898132676) (lf 132507057873125)) (node (node (lf 53330676293657) (lf 16912621692) (lf 53330676293657) (lf 53330676293657)) (lf 11658900736126696652828) (lf 729113) (lf 508967238281003056))) (node (node (node (lf 1630343) (lf 3244301) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 123159932829786) (lf 97318121824421) (lf 97318121824421)) (lf 106115557171361) (lf 7181475939)) (node (node (lf 10403111059) (lf 3342673) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 128106595147973) (lf 128108608659625)) (node (node (lf 981886983952629915) (lf 12483354682) (lf 981886983952629915) (lf 981886983952629915)) (lf 3825655833) (lf 16040714439) (lf 9298240007368015970476)) (node (node (lf 1335331) (lf 139648178307096) (lf 1335331) (lf 1335331)) (lf 9298010295745849426076) (lf 14832853147) (lf 8892402629997261095088))) (node (node (node (lf 630813) (lf 3227927) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 138553766936676) (lf 1400875) (lf 1400875)) (lf 6644342851) (lf 59930162274341)) (node (node (lf 30238650327059) (lf 1106053) (lf 30238650327059) (lf 30238650327059)) (lf 62126769446953) (lf 12175256455500821782594) (lf 59930565173291)) (node (node (lf 10805813397) (lf 16107233392) (lf 10805813397) (lf 10805813397)) (lf 864792845495992488) (lf 123709085556937) (lf 69826438324303)) (node (node (lf 55528357437477) (lf 12886376512) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705567) (lf 6510321693) (lf 8389361724))) (node (node (node (lf 647175) (lf 3309863) (lf 647175) (lf 647175)) (lf 1417261) (lf 6778626117) (lf 468430992672604198)) (node (node (lf 3246879172297385738248) (lf 12885991488) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 8855234388183685070992) (lf 7315497035) (lf 62129722712165)) (node (node (lf 10805829783) (lf 12886089792) (lf 10805829783) (lf 10805829783)) (lf 104466222637226) (lf 6241853509) (lf 131407411994799)) (node (node (lf 30239724216359) (lf 126456051843126) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866551) (lf 17114603739) (lf 17249067199))))) (node (node (node (node (node (lf 1204357) (lf 141304359002305) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 105565599039546) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7084410014100092207262) (lf 17114603727)) (node (node (lf 1433745) (lf 3211569) (lf 1433745) (lf 1433745)) (lf 4094042157) (lf 125907840344261) (lf 130857454854310)) (node (node (lf 101715094462613) (lf 15033171973) (lf 101715094462613) (lf 101715094462613)) (lf 3959840787) (lf 7315497029) (lf 68726792478797)) (node (node (lf 1302683) (lf 15033171985) (lf 1302683) (lf 1302683)) (lf 1548349) (lf 50583038361620) (lf 9372026984762366017742))) (node (node (node (lf 1220741) (lf 3260675) (lf 1220741) (lf 1220741)) (node (lf 8486322024707362447494) (lf 131954281152576) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 292766964886405152) (lf 436899747296051232)) (node (node (lf 1450129) (lf 3227975) (lf 1450129) (lf 1450129)) (lf 1433647) (lf 13893165251) (lf 62129454227529)) (node (node (lf 87421711769747) (lf 1105937) (lf 87421711769747) (lf 87421711769747)) (lf 105015777091735) (lf 5302214727) (lf 130307900350669)) (node (node (lf 106113677910169) (lf 100065759117336) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665325) (lf 15101272265) (lf 132507192074449))) (node (node (node (lf 79791760605864921497911300) (lf 3211535) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402121) (lf 138553095848026) (lf 128104447402121) (lf 128104447402121)) (lf 141300197695665) (lf 6913024035)) (node (node (lf 1946361877) (lf 3342701) (lf 1946361877) (lf 1946361877)) (lf 12819226791) (lf 8560262142083443769540) (lf 132506789388457)) (node (node (lf 2214830101) (lf 14630469639) (lf 2214830101) (lf 2214830101)) (lf 11511056563710617518104) (lf 53331750395977) (lf 69826572574827)) (node (node (lf 3422871587) (lf 109962437656616) (lf 3422871587) (lf 3422871587)) (lf 35738356244511) (lf 6510321755) (lf 811059))) (node (node (node (lf 1286277) (lf 3277083) (lf 1286277) (lf 1286277)) (node (lf 102816082665643) (lf 139653412798566) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 15906709733)) (node (node (lf 10268893331) (lf 10200743941) (lf 10268893331) (lf 10268893331)) (lf 97318524526761) (lf 129206375243971) (lf 495454789460115498)) (node (node (lf 14832607389) (lf 10200743953) (lf 14832607389) (lf 14832607389)) (lf 34638710399019) (lf 8855378520966094717072) (lf 110621361578709332567638062)) (node (node (lf 125906229436579) (lf 15436513382) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405495) (lf 123709890977997) (lf 17249050813)))) (node (node (node (node (lf 1335431) (lf 141304224686305) (lf 1335431) (lf 1335431)) (node (lf 100616656707747) (lf 125356808634426) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588483047582) (lf 1794207)) (node (node (lf 1695879) (lf 3277107) (lf 1695879) (lf 1695879)) (lf 7315365933) (lf 1026932878649892996) (lf 130857387475110)) (node (node (lf 6789122479188201341064) (lf 15435874309) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996881045) (lf 15906480331) (lf 62129722662957)) (node (node (lf 1318945) (lf 15435874321) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 1630359) (lf 9372022478413690945710))) (node (node (node (lf 73735) (lf 3178761) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 123158724870216) (lf 26940786663433) (lf 26940786663433)) (lf 141300197744829) (lf 17248821457)) (node (node (lf 1812111379) (lf 3162443) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 8486430125394151096454) (lf 57731139051561)) (node (node (lf 120409073885339) (lf 11274616839) (lf 120409073885339) (lf 120409073885339)) (lf 104465954168982) (lf 14027448519) (lf 139104396091621)) (node (node (lf 123705863938201) (lf 119856968712216) (lf 123705863938201) (lf 123705863938201)) (lf 106115557138605) (lf 1794139) (lf 132507057856689))) (node (node (node (lf 7379454313395251101828) (lf 3326223) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289417) (lf 128657893703776) (lf 128104984289417) (lf 128104984289417)) (lf 9445602264933595545760) (lf 59930430972003)) (node (node (lf 99516339626131) (lf 3342703) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 8560262142083443769480) (lf 1080992019110461608)) (node (node (lf 6241361941) (lf 15301640199) (lf 6241361941) (lf 6241361941)) (lf 106115288719529) (lf 101553901283135817486237712) (lf 62129856897103)) (node (node (lf 11208532131) (lf 126455112319016) (lf 11208532131) (lf 11208532131)) (lf 69823350956087) (lf 6241869901) (lf 2072757))) (node (node (node (lf 1679517) (lf 3178789) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 138554572243056) (lf 129205167038635) (lf 129205167038635)) (lf 4899512387) (lf 128108474179749)) (node (node (lf 10671546515) (lf 1474565) (lf 10671546515) (lf 10671546515)) (lf 132503030849705) (lf 129207314800843) (lf 131407411765419)) (node (node (lf 2214846487) (lf 1474577) (lf 2214846487) (lf 2214846487)) (lf 34638576115739) (lf 680003) (lf 132507192090799)) (node (node (lf 125906229502117) (lf 17047126142) (lf 125906229502117) (lf 125906229502117)) (lf 106115691372719) (lf 139103053766813) (lf 2089087)))) (node (node (node (node (lf 1597603) (lf 1157564759124345056) (lf 1597603) (lf 1597603)) (node (lf 127005875314855) (lf 138550948364346) (lf 127005875314855) (lf 127005875314855)) (lf 35738356162593) (lf 2089119)) (node (node (lf 927837191354318982) (lf 3309885) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218155) (lf 56630151012419) (lf 57731273498697)) (node (node (lf 7969822190145161576584) (lf 16107044869) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1499191) (lf 14832738501) (lf 68726792429613)) (node (node (lf 35736342732825) (lf 16107044881) (lf 35736342732825) (lf 35736342732825)) (lf 11658630518499585654812) (lf 794713) (lf 62129856716849))) (node (node (node (lf 1122439) (lf 3326217) (lf 1122439) (lf 1122439)) (node (lf 3837174991453258285064) (lf 131954818023496) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 141300197744817) (lf 123709890896033)) (node (node (lf 3025491222364862709779) (lf 3178833) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7449600047) (lf 3837319124235667931144) (lf 7047028777)) (node (node (lf 120409073868947) (lf 12214255623) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 1695947) (lf 139104396091565)) (node (node (lf 8264866511433774596240) (lf 128653061865496) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472861) (lf 414381199000682522) (lf 141303419314353))) (node (node (node (lf 237573) (lf 3277077) (lf 237573) (lf 237573)) (node (lf 8560118005452542083208) (lf 126459138850916) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1597507) (lf 55531981545509)) (node (node (lf 1237015) (lf 57349) (lf 1237015) (lf 1237015)) (lf 35737416605737) (lf 50033081278531) (lf 1925227)) (node (node (lf 10537361557) (lf 15704342535) (lf 10537361557) (lf 10537361557)) (lf 106115288703129) (lf 132505178595533) (lf 69826438324327)) (node (node (lf 1351717) (lf 139649252048936) (lf 1351717) (lf 1351717)) (lf 34638576148511) (lf 68725718605853) (lf 68726792364093))) (node (node (node (lf 385041) (lf 3162407) (lf 385041) (lf 385041)) (lf 129205167022243) (lf 5167980613) (lf 1892455)) (node (node (lf 1253401) (lf 12482723845) (lf 1253401) (lf 1253401)) (lf 132504104607917) (lf 1679437) (lf 129758144315562)) (node (node (lf 4228112407) (lf 12482723857) (lf 4228112407) (lf 4228112407)) (lf 279255615845777434) (lf 6241804357) (lf 140203907735727)) (node (node (lf 1368103) (lf 119858981978166) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 1135030266232406172) (lf 8523726910)))) (node (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 127005875364007) (lf 123158187999296) (lf 127005875364007) (lf 127005875364007)) (lf 292768064666533936) (lf 53332488683600)) (node (node (lf 401425) (lf 3227973) (lf 401425) (lf 401425)) (lf 12684992677) (lf 127007083520195) (lf 7047274569)) (node (node (lf 50031738740763) (lf 17046683653) (lf 50031738740763) (lf 50031738740763)) (lf 279253966913945622) (lf 1695823) (lf 139104396091627)) (node (node (lf 87045020344130017658339344) (lf 17046683665) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187765) (lf 6510288969) (lf 508967238012370992))) (node (node (node (lf 1122313) (lf 3260685) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 125358956118106) (lf 101716168335525) (lf 101716168335525)) (lf 141300197728441) (lf 6778806339)) (node (node (lf 84672462880915) (lf 3318163) (lf 84672462880915) (lf 84672462880915)) (lf 16040468655) (lf 128106595147913) (lf 132506789404873)) (node (node (lf 1286173) (lf 12885426183) (lf 1286173) (lf 1286173)) (lf 35737953443865) (lf 1958095) (lf 9298226494919463764140)) (node (node (lf 2617548835) (lf 12080971816) (lf 2617548835) (lf 2617548835)) (lf 9298023808193998979228) (lf 121510733373595) (lf 9445818464107209818288))) (node (node (node (lf 630829) (lf 3277079) (lf 630829) (lf 630829)) (node (lf 58827831877675) (lf 139653278580836) (lf 58827831877675) (lf 58827831877675)) (lf 5033746499) (lf 486445941139456068)) (node (node (lf 10256524826167014998022) (lf 139269) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 91880723694654925561987088) (lf 12175328513094859710530) (lf 59930564976683)) (node (node (lf 12684894365) (lf 16912449543) (lf 12684894365) (lf 12684894365)) (lf 833265998702641304) (lf 132505178579145) (lf 69826438324271)) (node (node (lf 10773096719422698307588) (lf 13423247432) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 69823216672815) (lf 68725987057741) (lf 68726725247036))) (node (node (node (lf 647199) (lf 3162411) (lf 647199) (lf 647199)) (lf 3020251173) (lf 97926681079912863791333380) (lf 495453140528185382)) (node (node (lf 3246879176145877778440) (lf 13422362629) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3959873587) (lf 5436448837) (lf 68727060930667)) (node (node (lf 12819112095) (lf 13422362641) (lf 12819112095) (lf 12819112095)) (lf 104466222637210) (lf 6241689621) (lf 140203773485263)) (node (node (lf 56628003282983) (lf 128655075131446) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866543) (lf 15101288607) (lf 17114718399))))))
set_option maxRecDepth 524288 in
private def p2438093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5243104bff87f62a9a2f9c5f10be601ca5fec5c7171910be21f842f06590ee6037807107712fee0c6840c97f3152c3a2869d0dfe1e6a5fbc6950cf92fd61f880e9065d2fce509838d14492fc631d8b3c97df0bfc1e1831c97db11ec5164af580762bd25f5c77707fe20025f4c2ef0eee1f025f3c5950ada2e125f2c63b0c7a2982422c8d31089232646988c897c70ff419a4be185ba1e825efc6930cbd2f76321875717312f6e3a18b1497b325a4076897497af2d143f94bd588f612d25e9c63b0e162cf25e8c6fb0e861bca5e7c7d113192f361ad844a979708443434bc9808208da5e3c041096d2e861e083c917412f162a584b497870f243f94bc18d8a1f0a424c84901052efe1e087f88c97192c3e54bbd8e861efa5ddc7570fe12ee61ec87f4976f17143ec4bb58e16197a5d9c387176317143ee4baf932a1dac3df4bad8d7e1b144c8863b13192eae38587d897531d143218678970312445c04ba78e8620025d2c46d09912e8e58b87be97430dfc4bc4b9f8df6197a5cec74d0fe12e362cc8b8c973718ec5ccc2010cf52e5e2ca854b0c3d2e560768351022d2e4e07681169723018c47280ed01e2034a5c7c0a501460cdc1a1811712d12e360ce862097170e7c2084b8985ba08e25acc63d16b12e1e16e879c970b11ec2c04b838e861ef25c0c7430cf12dfe3a387f096fb18f437e866096f71aac5584b79843a1a3a5bbc21d0d152dd62e38582961b11ec5864b738a961e6a5b8c54b0f412dbe3ab867a96db11e432f4b6b860e1f2a5b4c7010fb52d9e100867c96cb15bc2b88a928e0718f4381847d0cbd2d8e31e86fd0d4a197a54ec3c10669208646a88209047208c23a8a9c96c3066c423c84701052d7e1458285084d2d763ab8b0e96972d2c5adc7cf12e12d6637e8b4696af171c2c04b558d861a125a9c217066920e641c806096972d045a54b51870e1f725a5c99d132a26343808b4b169f26245a6c5db0fb12d2e4ce89950b4e26045a0898d0c7a2d263808b478d562cf240fc3c106f9207640f881c968b0f041c3845096871c043ec4b418fa225c259fc6ff0fb12cf623d865e9677020c3b2884d117e2332457c8d3115d2ce6233850d09192c162b08b04966f0d3c10b825895a70edc5694b358eea086c3434b33869e0cb258cc4ad16312cc628b848c965f1dd43e04a9b8bde2a6a596c35b0366045a595c4a30d092ca635f8686964f12942c84b2585f21132591c20d04ad2c861078330963f085c1984b1d8e861fca44cc89911dd2c663b98684962f1d0c3f84b1583ee1a3a589c21d06612bce489870112152bb6157842491331f3c48d889915da2bca44cc023003e165c48385f9120615b444c4b0f879e1fca44cc5d10b0d21a6434890e87c7020c1f1884b1196226256ac3c90fe92ad62f487ec80af015c4798ab511f6035c4778ad907e62b9448f4ab58686167400f801d1625015e2ce88ef00ae247c55a8ad70c06241a119c35515c5015e477805704650c6e1aa8ad48467007400f833d0b3a2c5447d8101031e1fd4010801d07820c6c1ec88f7073e114422782cf06aa08ca02bc8ef162e2ad447d859d00ae247c4068af3920e2b5e011801f161d015e02b88ee90d32b1c4854057803a007c19e859d020223ec06d805711be2b5c48381a3102a21a448b881f108a1fc446f88d715e52b5e3f7801d003e0cf42ce8101031e1f54010861b102e1fd43f883c106360f643a188f7073e2c6c4758ad7046e2c6448786910d092c6e1aa82f908952c66010801d15ae08dc48786b7094a23fa58bc59d1629213e1e787f4905b020c416884e962b007400f833d162704040ce8aed120d2c462a58624961f176c2c44b0d8a9612ea398c73100e52c2e3b087f096131bec3ed4b078e6a1f0a582c7310f851cde39a873696070fcc56c4b018c7619e257fc63b0cf92bf61f3832e95f7085c3434af9894a1a1257bc7630fe52bd6163809695e71d4c3aa808295e31894577c5250fe12bb655b85f912051cde39b807295d70bfc18e486191a62182574c18d081d218e46a886295cf0e941bf4ae587821fd2571c2f908a508ce11988ea95c3190c33d4adf871a1f7256ec77110012b5e3508ad695b70fb45474ad986920cba56bc021003a08da56ac2f908a92b4e1da807295a30d2c1984acf86aa07b41294acd8e9a1fca563c63b158d2b2e385890a95931f142c24ac7804600843314ac58b961f72561c4950cf121ee468887a958315142e3861e957f12943454abd8042007411d48a791a2229a55dc6430f952ae63ab87f2956f008c00f856d0b092ace011801d15652ad63e7891a956712dc29184ba9103219c4658880956311ec3314aaf8c761982556c56d0f952a9e29e8aa6955718f437e86e295531da437c4aa78596025a373c63d0dcd2a963a28a4c9547099c1c04aa18dfa197a54fc20106392a764108004953717b40394a998de61be4151850f00e52a5e2d58590908f211c54ac0611077208c41d481d903a0012549c00500c22074469883895231a94330472d908a234c45b472b8e5a1cac0394a8f873e0dfa546c3d90fe52a2e23d8a2e951313ac2354a8784060814542c0050106208446a88469507211c0414a8188ce1bc253fc0ed0b2129f610b868a94f7279c34d89ea94f327cc1a089c094ef276419c89dc94eb29d452b869b14b529d634a86a514c5) (ReplayFast.packedGroup 6 0x15cc3e54cdf8336188266ec5c919b7151c30f4cd9831e114266bc72f0f71335616e841e99a70d44668c0ed065d333e11d8239037e082a666c2dd1279332e1ec8a9e99930f6418f4cc78a5e1592169c2d30f3d33161ee83db108d330e31e87ca998304845494cbf814202743124985930a0044006800f116132f623f8005114132c66588122997721744244cb9833e20ac4364cb78bb232d623e8580996718ec3e54cb190c62a0a657c5c70f96160c2d985b10c7e190430f80af0a422a12656c9dd068226fa655c9bf06762762654c6150c2e0042653c531194b14ec2674ca387860e3420f4ca184ee303264fc5490a8a211a64ec8cb16d2241264dcc9b13820d144d34c9b867a0cec4d14c9988ce170a64bc9ff0e0227ea64ac345008208ea649ca5f0d5a275a648c181036d323e16282c903a9323610d868e991709dc62186f29913310c3784c87812a14dc37c894104f1321635f8684990700f401c859096df190c5b74c81949e172c5214c7398e61fd4602cbb9180931e663c8c7f94da1c0452f4c7d977228045bf89fe98f7061c09c4c7994da31bc52f4c7797ca31d6380865e98e7281c42789f098e324144658c6f8c7a197a573cae714d21c0452d4c6d94be275c5338a050c762d9a635c7a50f561bc2598cb310b3e16944d84b31945e168c4d64aa5954a293a01bc0a3006d2b9e37f870b14b1259652585a31365258652585cb147d2576078832e92b30a4437949559162172c494495180de04e24a6c03d00761a3a4a4c6f112821d024a2c1d30659250637882970df124f60ce833f084d24e60ee8aae926b1a54563401992320062498c8fd127124b647a8934923b24744984929921224b2493c9211251241648a892691b3240446c48d591e22352469c8e911a5234648888d09197243446548c391da230a45fc8f9117d22c648288b091cb0f9c573409791ca025a455c8e5115522a647188a8805b236c016489d8036227246ec029166100de012803680970094025404d804a0132022c09b0089010e04d8042808f026c0234045805e0112021c02f0085011e0178046812f237404b40118022025a007c00f012d003600680968033257400c49399282006249ac939003124c64b08018925b253400c492992ca0062493c959003123664a2801891ab24d400c48d3925a0062468c9550031232e4a88018918724c400c48bf927a0062458c949003122ae49480189153249c00c408d811a0062045c08b003100f601e8018807700ec00c402d805a006244ec8d90031023e0478018807300e400c4061913a0182002c89d000920de44e8836810722fc0414829917e20a2447c8bf115520d645f8834907f232c41f482b919620aa413c8cb104d223646588a89113232c444482591a22092439c8d110e52176468885c90ab234442a483391a220ca421c8d5108521fe46a88c290ef2354458487191aa21c2429c8d510a52166469887e909b234c43b484b91a62162184c88f0611210e446830881072134041483f9096020a030c84300c120f641e8060905720fc030400590560012414c8290009209e4138004904b20940024c298c7a2ab25f8c69717e12a1e0198a8697a71a745e94bf78c762fda605c69318152ffe01e8bfe97eb0d445fa40df8062037a171c09f05c50b8604f82e085cb027c172419f813a067a0d1c09d0345068604e81a085bf027c16f41df8042077a070c03101c108260198208840f00cc103420b8066082a24cc0350931126e01a849a88ff008c23f454d81421532022c01d0089010e00e80428aa302842a8454f8142153a2a9c0a10aa5011e00e80468193007c0644b31852630a22b5c02b166112be054856a891700f4257404f8056122a01bc037009d159605485648ad302a42b445678152159a069c02701a50bf605382fc85f7029c17d41b5814a06d20ddc0a50375012e01b804a809b00dc02641b7814a06da553c03d154d03d601c80f4844f00ec1134221807608820fac02903e906e605281b8844b00ec1124229807608a2111c03b04451236015848c891300ac244448f8056123a0f9c02903e507c601481f082f702940bd40d5804e035259cc02b167131a603883be98cf012408b4c658e8e1fca631c55509913186256868e98bf06b422a4c5d8a7e14c43e04c5b8f7614cc3e14c5989de1dec3784c578092133a62ac4a50b4e131a629c3df0fe531460248118989f07ac12d4c4d826a0dfa625c23d0d0d31260aa844e988f120c2354c45830e0dfa621c7210e4601ca620c26f06f921164228082987f0a5c13d4c3d982e113261dc63d0ec930e615b82b5063930de1f087f4986b16a408c484180c222fc4204c338f8a197a618c39f0fa530be3dd85150f812d562528b5490432084002483b85be018441d8886913f234444f4c2d84ea0df2615c38706f9035605d815701a930a60e881f2984f01240874c258e16305a611c1d306f9308610186470cf5307e2a7872d8e5a020a60ec27706f9306e28a84c89833172c5d5417b82f605540db4c17870e1f6a60ac71d0e3e1f4a609c5cb0fb13046276846a981f20542b187c0981b0e141be815915311cee1cf844a8e671bec37947318e661cc239cc73900e21cea451c8d31145302e31d874d0cf5302610b832c980f1aa45c34c05879227ca205c21d0669102620580910811300e2f087dd1803)) (q (ReplayFast.packedGroup 6 0x36a65dc8a009b4f037c18f45678c7214c42b34da58fe2368e5bf874d14c1368645b854c9b3f18143008d169b3b03042c24d9b8142027c3cf4d9987b6365e3aa87f29b2b171437d87ec9b2713cc4a44d918a9a363e03088bc824316e42d88121023a173c5494d8d88ee21b62e78580834721b40d14d8b83660d442d48b929b1325c469e88391aeb177c38887d89a7b1784679c3910fb916862a585a119e6336c31285e11ae9333e6018cdb107125c61c782838e261f6a105c20b0faa27bc1418819102e1fd44f1897111de25bc2cf89331b1925c64df89df1b121fc41ec89d9078225c419b834519a226924b8c3d913b20f6c1ee83c10f22104c4b7893313c6363c4d2835112e21d84422882f110a01146678239046e0a141714ccf934a34f44ec4971934a277c1ec89d907b60f743c8841312de24cc47789e712e22114424882f110a21ec0228ccf05c6016c02f8d8a92e31afc3a1897111e2147c343821d043e2fd468b4d8f92de24cc47785a31b1b300c2ed8d549b170f6c1ee882d198a233c1c787650e121f6a6c4cb17137e1a844f3869115f1354e19f819d0849082e4df89ef04160cdc65583451a662692105c9ef04161fd41e489dd134a0f646a9420b93c627bc1418cf113da204410589ea873b076c1ce4d878c8e07ec33d420b937e1acc2cb896f126623bc5dc87f50fe20f741ed874d0ea62a0c424887b0f9a2794105839d19fa076c320861f0f261982105c2d90e1e077411a820b0cc13616233850d0911360e4f38cfb13b13606419883c8a931524283879a9aff15b42c04d7d8336053c3104d7b815a037a6bcc63b14cd35de16c87130f39327e0508c9e88df11bc24d4d758326211a6b9c52f0ad135c62a4861e84cb21641324d6f8b9a04742d944fb8b6613ec2dc4d339a661fd26b6c1870b85067e0cf883f10d935ae31285010c41355e35b80411aad35a610f868e9acf16d426986f09acb08641964d638d0a295a6b0c52b096933a625c8ce90975357e1008aea9abb1aec57c4d5b8142027431342d38eaa0b4a6acc3dd07b62a0a6abcaef0a5612e26a5c7171271332617f8cc885070a0c6a589ee9aab1fd41ed83dd0fba1f6430f8d25071e140c4234d5393b20f046694d518a1615926a7c971001a004400788d49a97278c2ed85970fba1f64692838f0722352c3fa4d4d9a5611ec38a81db16ca16026a5c5970bb625bc49988ef07ba0f6c5418a950a06187a002c4df116a01844918004816705cc059812482ef05dc0b880fe9a9318ec34c86629a8f003c4614cdb8bbe336a6a1ca951a862a0a6a2c5430c49350e6928aef0bbe32e43124057803e007402b80fc995f03b408a420b8392082a141ccaf050627ba69fc63d13d123364f5874d13cd21f64f4874713d50a0e4f189bf05061fd2411c19d134903162cb8845150633f469d85830b0211f423a8839018a2082239c47b096d0a0e2cb89ed12de24cc47783c107ba0f641ed83c913b227743e689e519a6269423983450506076c0ee839c88e725c44788aef0fe2187c3a187530eba17144f589e90e3e1bc42748ad30fd90e762cb8845150633f41ce8d3b0b050e7606380c3107211cc410437590ee2a0a141c9ed079227743e689e50d5a0f644ec83db07ba0f042cb896f126623bc2d7839d19a6269469f87f10e860a0c2c185850bba11ec4ef837516161d4c4f389eb0ca31afc57c43759506020c693882310fa2334183865085071f1433182830aee3492141c84910ba2a0c43187c50f9215c433080e101f60664693812505060dd269fc6ad0b2e25bc49988ef018615ec4118a8315e22bbc58587f101f2279c3a1852b046e12e40fb89df1a2b1294347482390f21f2c3318305104521e6320863f10410e7635683c913ba0f644ec83db07ba0f042cb89ed12de24cc477838706ca34fc4d287f1073a21e42c187cb0b8a177431e863b0fda27a438f89eb0ea6020c68a887d119a194243cc7c50cc2198c14785770c42187c0a48aef1a4d0e7606380c30af61f2c320863f1042207443c8893073a0a1c14782350cc22abc320820a9a831d5c5274d3f86a2113416782351a7b07dc07683329a7715bc2b888209a73074c13c4d3794560f0c5024d3581da2c9a699c3c119a134c610e860b1a2d2c9e2d58b269a5f08742568d169a5b11ec2c246518b0a1f2c31e86410c761944105876505b208d2695c47b0d5e16043e28ab09a530abc15a82349a4f2114541883919fa11f42c444738ade11cc2c04cbb863e30e465d80de9a4b2bbc30f4d2388f61992690c74d14452206092888104c9347e52d874714b134765128747144d346e13686f29a3306042284d178022003401d4d159506020c54a88cd0eca1c342a486650f4214141678cd999b2188a689c0410471344602084ba9a1f12ac3474d0d8e1a15243cd4caf93de278c477893312de27b44f08caf0f9a2792657c5970b8e15b42d987f5023e0f6c1b78cae9a1718fc26f4d0988f6277a542c6450c8e2a12683c75f0fe5341625286bf1a071da43424d01949a1d345284cff89fe189a67ec5dd0bb22a522bdc7c50af6198a67dc74d151933e62b78571103933de2ec8cda99eb1abc5584cf38a96168430f4cf195aa2772677c575104933b6424885d01c133ae38d8061118d33a622c849a99cf263c4a9884699cb1adc5184ce3833a03fa324c64919c3) (q (ReplayFast.packedGroup 6 0xb84117847b097612dc30e8e498a461542722ce430016002400388f10fba3902721c8f5001600240038ddb0b2638fc06d88f100d623f447188db00361f3c48e8395072639143eb87151072390c355847b0b1216043e4857b19f206fc18e4e4380d623f40038009001623c43e7891d1c8a1f5c6ed88d91c8624245c685ab11d139160038009001623c43e7891d0fb201ac47e80070012002c47887cf123a0e4c1ca88f51bb6164c71f80db11c6236c00d85db0bc6242441e8e4312022b245a387c70c8218fc18f80ad1049390e2d38dda9c37002c00480071bb6386c4848e430b4e2362721c8f11c3e001c004800b1c422474385806b11fa23d46ed859301b638fc47188db0036390c5a387c70c8218fc3ed8bab063e0e541c985e3015a2a4a721c70b159311ec5648b469c37002c004800711e2386c720c7cf1239386e70d88f081b723c406d80070016002403588fd082a376c2c987cf123a390c4848c9d8bb6188206dc00b0012001c47887cf123a036c3e88c9c81b7036c48c806b11fa23d41e7892107821dac40088091212002c004800711e21f3c48e8ddf8bb61f7206dc00b0012001c03588fd11ea23c43e7891d079e24843e8890d1c82377c06d4ddb80d623f447a8ddb109e248270fc7d11219376e0038009001623c43e7891d1bb6176c48485d10bfa22c26edc0070016002447a8ddb05fe22fc4788e4512121f643e8890d1c3e1c0448c890510122fac3b588010802181c04b4e4591ea376c18083030f9223c403588fd11c6236c00d87dd0fb20e541c987d1121a165c38a883d104a380e23a85809bb7002c004800711e2391448485970f9e24742ed87d1121a01ac47e88f51bb60f3c4908e031be9391e20a86209c8b376c721c8f500d623f41e78603124139060058009000e17f46fc88b09bb7376c71fc06b11fa0ce447a4df98ba21f726edc8f5063e035c478806b11fa019c01380250016002400387cf123a38fc48485db1bb62e346fc4e3f91e21f4448680070012002c3e7891d11ea0c7c06b8e3d00160024003856d0ba21f2c6fa863b0b36167448888d9164e23a271ec5f9116138ee2b685d10b0538e62a5879e9c6f0a1420f4e3583361082719cddb022138c636086869bc709d41c24d819b02010a6f0c2c10de535de165840e98e309d41ff838488630f3c56640db8e161f82035cde306c623d46f089210826009c0058009000e00a447887cf073e247418a87d1066e0d541ab890d1186234c356806b11a218ec10084310cf61c5438b86fb0c760d8c47188db0016002400d80070e861d843ab8763120a1bcc378825d04ea036c3ee85d10bca22c454a84ef150605ac04b40db8e2a1c5c2ce88e311b6006c3eb8c71018e05242c1858901f61f2432e80db039a34ec54144318d5a1f6c3ec89390bc61794638406b91ea104c6f089211bc60d8c0038009001623c43e7891d0052009c1cf8315066e1f44486835511860d5c4698d7712321ab42ce843100d535de35688e311b62eac38585db0bc617943ed8c7103ba0a1c6bb8d290f4232543a9854d186e1cb2638c8e30036384a48ac747155510c6034800b0012001c21888d90d7e245413d877505821a1a48ac2750ed2088434344318016002400388c3121a11ec02084b7092210c413a876904421a3a218c90d0016002400389150e0231c2035cde11242002447887cf0052009c6f1839f062a0d543e8806900d60df41e083e907d610cc21887f30442025c3a186870d1e128c29a852f0daa2aa439f87be9c5f1d744224e2d8a0a1f62715c37d058209ea714c02b004a158c2d384d089670404259854e9c4f1fd42d983c102360dfa712c82b1129388e4088b249c430024003800b0f9e2352707c5e30fb1378e6f0892111f22ee447a4de19bc2001c004800b1bc6383c400880d1016006430680070012002c48e895511aa387e3e88bab1219378e7078de29c3b009c012842d0852043a6f1c8071bc5383e30b8e0e9c371f444868e198bb62eaa709c82b112a0e5a707c8f51c320b143c28781122a380c7098e0e9c07002c00480070ada380a70cc53f012d383e00580070012383a70bc3ed1c2b0e941be4e138016002400382ff1c260fb445f4e138016002400382ff117e23c4708c39f06f9383e55d88d09c1b0afc17e4e0b87ba1fd2704c4250292107a703c7530fe1381630684f29c0718344584e01804a362a6ffc21307de0cca6fec3df18721fca6fdc2750de537e608888e89bef0f3c18e4df58fb237ce3e586530b0137c63ec891c97a32f444824ded804a00a46f64def831e043a6f6c2f904b537ae34382bb05f537a631f86411039379e16e82349bcb1d343ce4de39002378630b861507ea025a6efc5db121135ce2668d7309a1377623e84751525376e0c081b88e531c5c1c987e08e4f1ca439380729bb301bc036873e9baf0f041bf429586fe0a541c24dd585ba1acc3cf4dd3872a065c2134d918fb61f641ca83930a0236420dac181036937461fe837c9b9f2624007800d1251373638b87da9b97116424c4dc98f960c7c18e864501b2036c5434dc7830603d26e2c6c9009213326e1c00f002200e26e0c7690d0d36fe050809b097625fa6dec5610c7136ee2b685b29b7316946884db785ee1efa6dac1b3089d36ce35289cc9b631c2c3d04daf889e0aec6d6c29b05f936ae2ea85d71989) (ReplayFast.packedGroup 6 0x34a433d401b83ba076c549400b869e0f9c6044009869e0cca003c06b00160024003801b11e2009c1a6859d11a508be3be8dfa803701ac00d88e90016001c0048027069a235204bc1f700cd01a63bc88008037388400d40259006200200dc8f500160024003802700d623c4725890d0696230c356834911fa009448888e30036247404b839500d208bc46c85530bb6178c4848a95117208c45f089190d7e38a22a9c069000e00240058df08463392c48688e30036154c6c88525180d08be03488f1012e001c004800b123a009c035834911fa0e5447a8e4b121a0d2c46186ad11c6236c00d8b4708f62b24320863f1a22030c3ec8501152501a64788097000e0024005891d004e01ac1a488fd072a23d4725890d0696230c47188db00361c043eb89051a9a01a446c4097800e0024005891d11ea025c013806b11e2392c486834b11861ab41a488fd11c6006c5b48905045e08c46e9893d0fb61c2c38a865d00d22a544808deb917223e60208d111c9212da034c025122201ac01388f106960d24725890d00d21bec38589190ed21afc6f58e5c8463002c0048007123a009c03588f1069223f4725890d0696230c5b48905004a244416782dd12321da43ed86fb0462397446c423180160024003891d004e01ac478834911fa392c486834b11861ab416e822f0462197468884b70a46392c486871511ea238c00d87dd0bb617946c78550845f0094488800b0012001c48e802700d623c404b8e4b121a0d2c46186ad16d224143ed86fb0e1624643b488f9059e08bc3318e5d08f6240272ec02700d623c41a488fd004a244435f87bd0a82158c484819d1243176c313422f812e0094488800b0012001c013806b11e20d2c4618e4b121a1ab45b489050fb61c2c48c876911f20b3c37d86530fba176c484822f046e010446c86bf0ac61ef2117c1f7045e1a3c34384910d7e12dc48048f99c962434356800b0012001c64a823511b207dc59448f580160024003802700d623c4725890d069223f4710891d09af1c5c1c987da85af085c1b041538d822bea012c02700d6002c0048007004a0d2c46a406785ae077411a402b88f62f1a012c025005617e4484402b8016002400388d51cba23f4013806b00160024003834d0f9e234c48e85db1719009672e88fd00ce23e4012892111e100960058009000e019c47c88f51c96243447880250e2e3902012c00b0012001c46188b100ce054c47c88f51c96243434c8e5d11fa19dc013809700d6238c46d802b004a006c1a688d31a92076c2b685850b02031c06185090b8e2a5441c8909103a318446c85a709ae124426484cd0ac61b3a26bce4b121a18ec47188db17ee118c0ff822d09ae2a0c1e3841e98c30104630415391f2392c486863b11e2054c1828aac82a723e40358e5d11fa392c486863b004e002c0048007069a054c46948f59cba23f447888f51243002c0048007071a390247ac00b0012001c47a41539c96243447188db003615b423e84750f960c1c412883d0ba604740cb80c702a5019e035806707820ff43fa89209cb70e546edc5d70fb9019e00380670cee376c09d800b00122354003800b001222c43e78e5a9cbb009c035800b0012001c1a488d49cb70dfc48e8e59870e37e26edc06b001202440798dda9caf03cc19a483789de20da72ac2a70445394e5ce80189bc3088c1648de09ca315b471ec5d10b013876227844b0f6e205a700c5411bdf0b3c3de447188e218fc3314ded8ab61ee2014cb170de5009e0058009000e00a401388f1062a1f3c48e83870016002400387dd0bb6174471e890898c3124c25b4c258ef631825e8c3fd100123b61e98846906f1db43784097812e242419b802700160024003802911e21f3c18a891d08470e1c6ef4097866e392c486806b00d2009c012800b0012001c0148c251232025c46886950c76108c4988e0111a60d1447688f105f237b43e7831504a21b2c48e8387073e07dc109890116d209e433d8bd1168d108e725890d0c761a5448c861b066e009c0058009000e00a41a0834311e223b447487cf062a24741c384230d9624045a3847b0e2a37bc33c84b5096e14942a88043106e22f26f7c06b092203b42d48590884701ac012802904b6095c1678cd100d6009c01283c1065637bc2114097866e01ac0128029012e23f41a088ed0d82085c12b4097866e01ac72883ef07e2025c3b98e1d11da1b046f64e1d80d60fbc1f88097066e009c014834511e223a4630831506563872728c06b066e00940058009000e302446183451b1623a2612ce4b121a0cdc013800b0012001c01488f10f9e0c54612891c9c0338040354e4f8a7e1bc2726c1710fe9392e0058009000e1f4446a4e4586a2390e0768afc9c7f0b1c1114e1f8366112a6edc22306690b4640583f31001036e15982ab083d01ae4788e1f0016002400380db1c7e01ac47e8e4308420b4446c8ddb00d623f40058009000e16ac2d388d3033a242270dc3030ae21f2a168ce4305a2002c004800711e223d63ed8e4085a31aac03588fd1c7e036c47a8ddb0b26390c210841f11c6236c00d82891c8a052c284883d107221cc70d8323063a05bc3e3830306022094238866303be08c416884bb096e148c4224e1b91c63914284801b1c7e01ac47e80db1bb6164c721841f051210840a58a951172221c3558e1b0556)))) (q (q (ReplayFast.packedGroup 6 0x262404380850112134c7258063130912ce1a4873a873b03543e7899d1312176c2cb897901aa2624492809911c234f46aa406781aa26242cb80d51312019c4c886950c760e744b4819d19da197c259850519fd12ce06a898900ce264434a839d12d20d0c0ce8ced155e2d7c3f887630ec2249404c88e1096630ec41c44b380ce264431d80d513121a54676865f073a25a41a187f10ec61d843a6892501323aec396819d0c4a35f42594ced81aa26240338991073a25a40ce83430fe21d344cc87630ec21d5c3a184130fde249405480a701321bec5a087bf10321f545c7871b118230ee75d8844971f0a241478426968314242818626873b3a34076839d01aa262403389910fe21d8431d809911c216ac4c08b7b168e1fd41468b41191633dc54a439d810e02140448c3a80cf1fc474680d51312021c0428089073a2e3c576806707a20abc212819d12d203b461dce711a9d2bb606a85971311019e03387f491570a1c1704067873a2e3c1e4897907a61fc406a89891d1a1d0c7478677124a02644708c8b1156019c4c0847b19ee2bb44168845119e20e41468285168e2dc461d4aed8a863582033c0d513123a343f887431d1e249404c88e1094a2be4328868f0d8626640fb896d0ea6019c0ed80c4915722ac4c084a515f2194434786c3133207dc6f3896c915703544c48087010a022423d8ab11a461f143e3863d0df637cc2c289950b8e03044c286f30de209dc27888ab1d4e03c405f439d9d1a021c0428089073a25a407687f507820cbc1a68d4e873b0e744c0859301aa262474687f10e860c5c20987ef033a0d0c75c89991d4a1b044b68041020203fc0568ebb1a8a33b41e88aec9d770f4c3fa4ced924a02646764eb981aa26240ce8b10873b03544c48e8d0fe21d0c7478925013223842528af90ca216ac34786c3133225a40fb896d0ea61d541a182dd1aa6019c11a83d307393ade10b86d49d4b3a945a54e8f8d221ab4747406389e2018a75ac63b0cf53ace2e386209d63172c5a14eaf839e07c2756c70f10713aae3a38c069d5320643df4063810a018c753801304ee04e2753c08700ca22ac09b8278891711a42454ea581aa02a405387c10f7a1c7c40c4ba5837e198241fc14b0841035606a8087010a02242b685f91309035641f85a901a91cee1f3873a81ab2e9406a897d107e2d6c4ce80a50146021c04280890bf226142e8858301823a9408c4ba581aa25f45ad899d107e021c04280890b26166c2fc8981130a17442b68ba51d4b021c042808906ae353a5d2c0a9014a028c08c81170182163c5d2858681ab20fc2d480d497430e542f287dc97230e4c3ed8289084d0efe2f184770b01035630189a116b6104c41f80a5014601940318b91109e1fd44ba80ed069a04441df80d517412e4605280a30232045c5c88e8c9d470ce41914c8385aa320a750c5b10fb2134c37d86f09d3f37d423f4e9d8eaa314a141c39305053a6e143879c9d330d3c6044b41924a02641e883d3150526361e88af6907f25a45a0883f13193a5e3858e78907f16745ad899d124a0264043808511c2022430185f9134226142e8856d0b0616043f88475107d3a2e2788e8a9d2b0e343ed4e938fa2353a53ec6bd14f93a463a38b0e9d1f2bec4b64e8d909e25d2745c1bd11552f663e78d4e971f0ce45c7834317b13a260c986209d0f0a2420f4245866a09141974e8581e20cd2741c85501913a0638a87d89cff17543ec4e7d8e02198273dc5b10db21fc26c7cd8f0a9d39e62e887d89cef04dc2e14baf8152029c37d8701175d39d63b589949ce7308c1104e71814a028c1a681168613209c1844e6f868a010407e473b814e029439d4e6d87ce39b40ab8a8e9cdb1f4403683e706920c54196837d06fe074c0aa81f1047a112a735c2f90f7539a61db872a9ccf1bf43704e658b362e125eec9f114322f745094e63866238fc1974e61802a034a72fc2770ded39761d383a900e5392e2e585b49b2f0ab46cb4e498fb21f743888391107133be28d816700e515ce2b98cee8d1b158c35f8975094a315472e8e49091a146434686011c951a363ba868d05761ef272ec6bf1aba2c643ba8e4b8c0a367a724c0170d0a1a2c3ba8006907f16c46dd87f50a5205d40578141056e20fc4248a8310ce209443c81231c530c143e54c1f8b2e1fc42c0847d08f636ec3fa8d250c3e05d415b8c1e996316e42d88175028a32c2710c6c11bf708543434b6d8e2a2db26f8ccdb0c3e18842a18149108d374e3c28dc387ea20026cfc975001e0034008892c9b23204417c87c29593166c5644d318ac6205431c4d2f804600843324d179c360c044124ca180c2231c38c4bdb87b22a345ed831c9917066c2ee862099131d144f44c8385b6211a621c77915f1001e0038d9e981b001c6e14727800e1c9a569c0071a5d2a6e0038d169533001c698494d800e322a48cc00719410236003808c9223001c644408b800e022a01cc0070071023e003808e8077001c01d490d800e320a01ec00700792426003894c8e63001c39845f3800e17ca480c007181923f60038c428e6f001c39b48f5800e2b4a478c007153501ce003807291d3001c54c472b800e1caa471c1590271236e3a1868e91b31c2c55748d3852609e2104c0070411154e2cb85828463057422842098e861d344a688d080d70714104402783fe) (ReplayFast.packedGroup 6 0x136031804c954f018c553407380c601ca474c06311d11cae031872a9dbf0a3c7094edd8ade15c45434edb80c60df41bf826f025e01ca76cc4a30d113b5e31d86950cbd2e4e1a98b929cfb18f473e4ed5853e07ca769c35319a13b464008bcf06693b3e53883cf144d051619c81449cbb018c72e4ecd85460a8418a4ecb8bb62d0a764c0630e561bca6a3c0630022351a643c06306621a2c6438686988b06346224ec785920882762c6f70de20b1413c4ec380c6003c0068011117d3b06161827888d314d423484f29d7f005c276827a957f1b0c55f4ebd83c6323a60fc7f10b8e15b43a68c1e8d4f060c3534eb98df639e2753c6b90fa51bfe37f89e897ab166c3558bd48dbb1b7457289ee9d4b203c3dc4e8d825e0e0a745c36b0b6539d63ab89e897b71b2c5ed4e05867a27626ffc38d1bf11b7630a87ff031a18ac6a789dd05860ffc4ed86dd13d21bcc37d8dff1d2a27b26ffc18d1a9e0b0c3ff86dd13d21be4379850f1cea27641ff89db05fe021c3e689e51bfe38143478cb313cd38162348e048dbb39d44ec818d1a9e0ffc4ed82ff0dba3a2c4f646dd831a353c1ff89db1cea276417f862b13ba0f041c68e9506e21b746ff87ca9d171f344f28dff198539d620284031a9d2ad617f8aac84cb0e4c16d841e828b0e3417f8adf1d2a25c4575837306e214240a286ff1072036c0e282648ff3176c56f47eb8d961f0a3d6c2eb0f7d18ae1fb83f51a9d10b6031842d0f5a279c31587ed0e3e1cdc4f481b10eae2efc227462b80c617cc315843d85ee1152216c063074a1fa447a89db0ac21fac0d5842d088210f43df87430a7e2f3c1968a8d13b11fae03183a513b623d42b087e90fd61f344f287ad13ce1a5431c8e8d0f7e1d0c29f8e7508523ad43fc858b03ee2ad273ac4531cea0b2c6a747ad8f5a1dd47454e75835606342294ab5866a39d23d6c7cd13ca2ad435f89df0f5a1bec38f89e91d1f18f45a347ad956a1afc4ef859b0f9a279423d87ad0f7e3a361788e8b8c0218146a747ad80c61eb42b088f50fda17142f48e8a956b3a3437d86850f9a279458c86510956277c23d86ab156a31bc4f44e8d80c61eec3dc82f70ac217cc47a87ec956b018c38f86f10f72142c27988f5156903be077808a9aa314b46a84e8b8b0215b44f04e7587b22762192c3d905fe0c92738c0e30115399e0d58d4e9c972e744f54e2585220bea710c0630c6206c447e87be9667084c5994dff8ada18344f04de78422095a6e3c21f0d0d35f60c686870d0a14ec0434d4d8fea1fc42d882b70a522cea63ac63d18e9352e4ed82ff13b134e603685f6978b28543858a0e8d4f02f409c45958d4e11ec2ca8bc4981b018c0068c0c97bf18ec5ef4c8993d632244f341bb8bb6174451e41b984260cb20aec1b90376057402481149203018c13a89009a2f100c67bc7811001339e031800f0022003448e4ca9899a133c288848c992b0af412c4c8783122a9a63bc04904b52f6e0248258979f0b24042c06301092ebe03186171952003c0068d9f007600e419a4bad85fe2f6a46cc6d718ed1e2634988d88f0f1e1c04a8788824315b40904b9b8f8e345a00dc0210035067e04e819e96c3243c6734b5b8c7a399a5a7c59519ed24e634c8938965714fc6434af58d6e3252576c6991a952a6e3ba8e2093431de4347499d869e37fa4ccc2c11a71122e29a848a91a707444694995817a371a4c8c4cd0a5e13424c4c063001e003400888d09303018c007800d002224c2484cb2b0113018c0068011001e2422043c06315e902160078a9a80c70224042808700c6353a4bec34907e60cb24bcc3d915d5018e0318bce92eb03042c4496d832a2d824b4c7dd0c420a3c7268df0924b172c30f48e187fa0cb206ac0ed069a0cc2053c0150271028e0e881f080c72d6c03140999c4a0e6a031c063133a1c2c5a7406581da2c0a031cbaf00c626844cc880b12fa01941a08e4b12d901966f38999133a392c6be8baf00c62684405897d169e1c5c38a8701132a029c6358b9b12d22bb405180d512da1e943d586f30c9a249404c806511c21f7456f8387072a25e44158a9504ee215c41881f1062a0d344ba8d4d130201145d686bf1c36264406482010b12197411b40d5973625a406a8989124a0264043808511c2022406080cd0bb62e842c18e3b107233e474589849c972e6c4b48de715da26744cc80a701461b0436583591322260431d8d7d0fba0e1c558847b03ae162406083149bcf021c04280891a9d02a613b86f2814f2d3c03189a10152029c37d87011cea1ef25d7cb5b175e26726e6cc1708a92ebe5d78b4e9afb03542ed89889ac3083c1964baf80c626843858baf133135162e0837e99ff172c5c64ced8842109c15682e098771dac4058c3387da20025d2c695155d2e6e5ad899d01aa26242ed8b9b1332018c4d08b4f175e202c5c6897c969f03545a74b9b81aa26245ad8e1913392df661985809697005c2464b298c822e9239dc6fd0f351cb61f98b3289671a945be439d8ee22ca2051c6a513321aac4c0869513221a4405480a315f212943b48b4b099d018e0448087010a018c6a740a58ec61fcc1598eb480cf0e3c6e6406381aa26243e7899d0bb62eac4cc806712fa02941ce839f096625d45728b1b12da1ab43ec8b430df626541be8a8f00c61bc43a1876917362642031c11b01aa)) (q (ReplayFast.packedGroup 6 0xc9e053851708da3eac7d8856b091e130c26287ff0c1a063447883270022103429f8fbd05ee0ee2193c8f10d220b2c16382bd0d1e1f9436782cb058e1a3c15e82c307820c9c20488f51f1a0a92193c2cb058e1a3c15e8591064e09443e781d713d636947bf47e58fca1efa3ffc0a70ad63ec47d583c108da1a447c985c50d2206343fe87ff0c22021c008868f057a2f943df8fa10fb22a82053c66b014e0f0459c86f10ffe2c747944fc7801a3f1a7e5c9fb067a26ca7e4c2cb0de1029e33580a69f8f1fd44934fc5801a14dc73b4bf994da29cc51d8a7114ce2fe452a4bdd94222f744e1487d90fa27ba7e1ca1914561fe452a4fc180ae239a7ddc20b14313ee604a84069ceb39d44f34fa98c162436008800d12193e765358f978eae29924a8ca13141e2d8c50a4429898214442b240a7814e10a40c68f9d12a23b56305801092a32ce402784c30b8604dc48645fd801a0062215c90511962d8c00c4429814e0f041ff84290f9e1b72214c46d1f2d029e0c68fb108da029c4a885fd081a3b54214853f1f7a20441dc842b0fd917f659c818d0bf925460c683c108da1a444a88f929dab2ce42e14951967217f630885c30853004400689510919029e7d88fab16723e7404882cb058e0af42e18fb3098613142fe80a707de0ee434786cf1f521f3c3f68ed5085209427d4c43308723ee42c843b990221efa053c09116723e742e185fd014e10247d984c31f560f042368fa91f361b2c2c883270d4e01b40ac81f1062a1b72053c09107ea1ff43f687cf07720564053848c8bfb3eec2fe846d1f7b0f047d44f9b81763e6a2fec2c7059617f423686911f7a3efe5f28aa115ce197c5a68a4a9f7b3eac3474fbb857a0b2c7d8846d1f761efa7dcc0bd1f7226527ddc69107821ff47c94fb99f360462550ca5d14d62a845374fb795ce1f6a7dac59b14693ece027848f002a25427d8c4c10a22123a7c6c1d71f193ebe28887be877701bc03883ba9f5712f4232804e9f4b07941524fa195ce3eac52e4f9d8c163e747d0866f1f4a0b1c7d6c27103a93e867ce860b078211b459c8e5f031a003c04383ff1f413eae53586fd14dd3ea63fa8fa794be29b45b18a709f4309c434881d503ae1fd47bfca5f1efe29b27cec60b1f3a19bc7d04fa5831a003a7d1c2cb05861bca7d0c18d001e021c16181d49f3b005c2468b3900de3e727c6cbe51f193e7e40a87be9f1b198c7c68a5e9f3b063400981390b853e6e0ab81389f33082c50b4f978d223e4a7caca7314d62dbc5324f938fea3e3a7c8c8d913d13e3e63c8a729f1b2f943f986631f1729643ab8a569f1329cc7c28a549f0f198c52f4ea985f63aa25f2cbe514b2190c52b4f858bb616027c1ca6f14d612cc52e4f818bb6292a7bfc63d0cc53df63ec85db143d3dee5378a6b16c629727bcc9eb13d22d8c4f24dc9875a01ca542cdc90f960f7c5424f778e2a0a3c4234f7580e63dce27489109d1b1bcc39088fd1cba3a327b8c18903060e127b7c2c7081d3db634a8eb487af165c2fc8a5487ab0f541eb8a8283db07b47b5c35506293da60ff875b0cf53d9e30286011e4f003c7934dbd902a36f27b2c3ef08a53d8e17c86c104b13d863b6876f18193d7e24084cb1ebb142c2354f5b83c2379a7acc6850d1e1af41104d8183d20c5244dc19b033a36021f2c89b07c93d5e3858e949eab1af43434cc1823a330266ac34119a93c1e2528f069ea70b1c1104f4f8c2e3d3a7a8c0e7017d3d3e30a80849e9b03941b04f498c2a3d243fe87fb175e3d2e10f83351cae163c6464f498c2a185c7a48801080602227a4c6150f0a1ffc5d74f4786561a3a7a2c0ed06a20cca012c77700493d0e17682509db31e0c76c4f41842e2afa718c7711c613cfe255803c9caf395c19a8e851e0a343c01c4f3d8b3a166c4d64e57880a395a79dc19d14a93ca67928f289e732f3c3454f378d7a1a2a790c4ad07e20fbc7904f35869e2c7a799c3e706fd3cbe10b834f0d823cba798c8f50fd93cbe6438e989e5b0af43df4f2b8dfa301a794c18d0a7e0b2c793c00d0022249a792c53f031a0b2c0074f2387e2021c1a483ef181a0cc2790c00f1e313c7e3be877b18193c763b98775181921ce439883c9e3713c47624c098696302278cc4ab095a003401e4f1786962c7a78ac0ad01c13c4e1c58c9e9e230ec40db4f0f869606e2786c1bb0fb92f261a28bc89e171a1c10f89089e130a6417e4f078d861a22782c7830f0a30325bac59716e93c0e17787bc9e030aec17e4e2f8ebe38ba77fc3f710013bf606a8cd117ea3bee30080869df317442db4ef78f6e1eac1524ef587620ebc0394ef383ee080406a89fa9de325044cc4eef87563102776ceed13560ce44d34eed86860cf44f941b5836a18e26a9c2dd1aa536ae6cc87f51c0e0f744b88dab108a39220a2c3c3028909ce139800e9dd70e8c1d080729dd30eb41d580729dcf0f9c1964e87851e3a1a71bc28b1c6d0dee1bd8ec09dcb1db43b7800c9dc73b844e686a114ad3b8634a86ad139d39a652e86ad13a9018e0318e6899df018c677400780c6001a393c0630e4d2b4e0318ad29533018c54c494d80c6253248cc063123124460318910801f018c007400d80c60032008c06300211cc6031873097ff018c5ff45f380c617ca47ec06311f91cde031873691eb018c47a48f180c623c2025c0630095) (q (ReplayFast.packedGroup 6 0x280a68dc01105f627fa25ec37d1a360ae425e4d1b802e346c13d4e778cd61f4a68dc01113fe2356148837c8623013c23385c31ada07d4335812f014e2354188848100e639741be8267052227fc0084311814e11b434886d10c16004417784bd06fa39741888fac93ff14c429f87be91ab013c23381f50cd61bbe23686911f2227ba260ca25109e27fa25ec267058a3ebc03943118a222e8a0facd6d2042405c008404fa09e013c25e80a70cd60c440fa846d20aa143477488d51af241448054311814e12f482788d503ea0c447ea850d1cee170c1bc86f50e861dac7c2431183ea029c25e904f11aa19ac02783110da2130437748d59cbe17047df46efa0aa1434774905320aa17041c2826f04ea1bbc03983a302c6235468d8fc483eb413c25e80a7183a413c25e8311014e07d4829d05111a935e682a85c11f7e0e14137827500e6058c6bc90531f8935166a2878c83eb35140fa50558b860de437b5053831602fa828c613026e31c47e2504f809e1834188902593de3fa673a87f09f5b297c53688d914e53e464688f9113d93eae3bb880b1efd2ce681287f0891327fc1e78a24809f12f4053804f18b208bc3358b39091209dc007813507092ce635f86c11fd11226306866b097a122459c8e769b0b3c9c6cf884f1301122600c8927041308243f841f59cee3eac378404f8cd612f402786bf1b0a35b418886c11cee2354244807103ea3eb2215c53b0a7e1a3a027c66b097a0c44236848d009e2ce403886c31cee35b40fa842b1f5b182c7d6821b001d413613581d4a09309041664ecf9d9e28027edca23079e27f27dfc27707093eae3a18f858fe2249a6d1cfdb0fb60f3c461ca210e022892188cfd10cd63eac02784bd014e412473b87cf11861afc2fc860d1b46397c7c2860b06213e160498091026a1e2c1c281d30d1d368e4658019123a38644944311801e086c1388fad06220df2461c66b091a13dc25e87cf009e029c8248e7708da1a442fc8fbf0d96230c72f860d1ada182c007827106fa0e1c7c788d11f2e368a468cf8b0fe1230e46188d1011a232c01688a9123a023c04589290c76165c2ed8f850cc615bc2b8801b209716240a687dc9f7f17e433584bd0f9e412473b846d0d22402c72f8fbea0170234047808b20153eb67d6800e8f1b1bc480b878ca09319ac59c4d79811a023c0458d78a08f087c1964d839b0627aa822ca6f0bb6294280cd01914c912f633584bca0871f74796cf2d13b541060748c0ca07f285456f8a269f773eec81ec9eb20772dfc4f4503995aa40de69087f0a06b2f0c4ee503394520d044ea4107865a041c19a50318296109a812cda30eae29946ef8a4c9b47368c5354fa98fe21fd48128fa8a05f02146068332a04b1d5c8134c7d98fa4094509502d817a00e237fc6ff13d540ae1058a0c9a6f34dc50c5029942e176c506502794220f24511502596fe2852126ce1d049a1142811c2e90549332e17f833b1995404e80987f09f7b09cc7de4009807200ec004502189de393a690cd21144d3ef63798bcf1f7a1e32144c79f05121e6a624c15918913e166e78f8519cd08c60b18230a03f32fc4c3501d889a11441ad817a90e721cc0ef414f8b0a053c2c0501b9a961f2a05cc0b900713fde7fb8fa6a033176c52650178de20b1437b5015941e2a344fd5013a01e1d34808ca0117722852807ca11177227f26bcc00d201d2ed652f8d791769403e4c4800f1ca63c9a806c20d03a9402e0068ce71312003c46580190e163b5a099c133011540261348998a00f2c5c7d35005991e3232801cffb1f1d40065ce8a009fff3cb43ed4ffd9f4e3fee3ff87f09ff33e3c7fbcc7d12a13fd650383cf13e13fce0d58d309fe309cc3794d1b9ada13a40488ff1031617fc05f8d1b1d513fc609581331a3601ca7a6c335065a3d3401c4fef9f36170a7f4cd850da21da43784d1b9a36022a2b5c3c314050866197832d0072086460644bd8ad6013c261848d1672170c03784bd1fd10f564cf891f12c6297c50c8a6713ae281417f820106761f2c331856f18da3ad418e81db104214ac1ea4f9b830e3e6a7eecfdd1f253e5e46c8f970fe13fb63ba82f11f3d3fae10f83349fd31a9c2c84fe78692131263acc751f1d3f763f88fa91fb21d5c46c8a6498eb3f7463a87f49fcb28242cf8a0c9fc73e3c7f0cf9318ea3f7e50b83d9140531d67ed83d918e93f7650b8a6514d6280c3ab8a8c98eb31d45074fdb9fb627ea63acc7514253f6e4ff8c9718dd3f6650783c914413f4e50b83c914513ea650983c914493dfe17887be8273003409c4d5f942e27545018a2906760f0c6af4da39bbe293a534cf290fba2d0c5f947ff9b46298c3ab8a68814f19ac053432785860af415240a79fa6029c7d18a81031a3dfa053c0a70a2e123c2618fd3064e06343ff860d1f523f641f48ed49fb323c41d5840f058616f41c14fa987f23ea27ebc26f0ded2ed652f8a71176a29ca7eac6c70d9612227d4c3fb0c16003c7d44fd3814e3f46335856a9f9f06246064a9f86762a7a7e6c5eb00e53f264f58b3f967e27a2204c09308110c9e33583269f7b07540464f8d967e24127bfc53f00213cb61c689dc9abf285c5018a651abe2752794ca0f15be2882193c327014e145c0c685bb0c163f24008848c9b4b3e843ec8f7a8fcb0b2c79644c58416276a204c0950821) (ReplayFast.packedGroup 6 0x1a447f488d91da93a062ef8e809f0b018454a88bd1506153c7268624973f1a442368b9f009d3b564e88a6114b22f943e78ed481470a4c0514ed594d61fd43f887631616244c4ab899315da394c73b8ecf0bf2293a767c597169a176c6018d551d4f3b7c3ee4e77974223b2729c47d0e2a197a5e1cbc3141d23667f480290d222eec4e78a571ca6243c4a9898f1cfa23645a18b6903ba14140a8882b112a20e43f887f50eba38bc66283d3072d394e3e78a649c570d241964e1d874a1fb26d1c49d0079360e791832e9af3166c50449a386820d0c4d14d39a06a276a333c3370cce326a59fca15151a2802369c341144900a63e8802913dd19b62f285e31071039607280388ccf034418a40298fa200a46bc86670d9234e44f58669973a2842333cda31af219a46c186670cda2cfc3698e2b0782091407880f3007240847de4d839af2360c70e4e2b919a1fca70ec02913b5368e7fd8d798fa235e26c2c08b126202341a4902e9af300a43638d3913b535161a289a49a7317e41054d1b93860cec4f846698cd2013a014c667005132463fa87f11d9e1d347ed4c31947230162ed8a2e97f31ddc17882cc80531f340144aa387f60fe4007478d8c163c9a014c02915461e348108bf91f460634793478d954600a4810878d0b7613c45fc8fa3031a26247e2800f1ca52fe6810878d09e216ec2748d791a892cfe278846b0de214f43c64aa3844600a47fd466b8cd60eaa4b4c3a1184641322b5c49d08d500a601482238fa227ba014c56b0d8e184c01482770446183c41b8613005209dc1378011181a1fc43a18fc70de23dd41e085c106fe0cd41d18d848f5b3e8c616466b8bce3f32309cfa30c231dbc480456b8ad61b1451d86c714da299c34889d70c860f5c7b48a7312c6247c4cf83630bf229546018cdb0bb61f743ec86210e1237c40ca8ede85cf0fa4173456b8fa23fa2261c9d5068a26ea214c7f50fe20adc80f8957122629ac51a8a4f0bb625a45a642e3908a221417143d580e234e21d5c59720150e061bf8383058609ea188cc051a6d0bae2b58a1682c31c04510410b9dd60e02053ca0d15be287a027cc310c1a029c02785bd02c223c45fc88e30622042c232846d0cd63ff47d38c7d0fe21d0c6b44167858a3e42085cc3102ce029c02785bd02c223c45fc88e306220bac2f485ef08ca145c2e286910cd6123c26186bf0d96042c5f2846d1f5229541eb8a2b0b022e342b889bd14fe0f52085c81111ea11442268c9102161642188c3ab1545059e02781610bd223c45fc86110c26200c21480110eee1eb20b0cc31009e171423681611b4a1f444f58b3f13d9058602785170bf217dc0b3816118622fe42de80a708da1a44306860f0cd6123c7c786bf06fe0c447ee4c7b8b3628ca63aca5314522e344dd4c3197f2013c2dd901711c52fe67e8804e91c7182c30780108fcf14fc3c547878bf617fc008466f8bb627e2260c5db149d12f61be82b90899119e77584bd00e50b9e1788450849b0be41a7844a809f013c233801505ce09342e18d6d03ea238c3f6866b0f9e18346b685c31f6613042fc866f0d863eea337c46d1ff9130640186bf20490936306804f08ce170c17381f51fde35b4053846d0d2219ac260824d1ef63e847c787db0fea2fcc6378fd8849b005463d815500da238c00b846d049a07c47d3903d18fa0d2418a424d8d2219bc40b824c8cdf17ec00882ed08960d3c7fc44c188da029c02782e708ce35b40fa85c3002a238c63d81550cd60c4403684650d2213043608f8f0cde206468d80950eea10a47c2466f8bf600443ba8d691fc1130623686911fba3eb2188c6910982387418886bf0d9613141a48c748623387434883110d823e3c7f38fe0898320542fd845105e20042188c6910da20be4225834f1fc50b9e306804f08ce19ac0fa8d6d08ca11b4260848105ce1b54366860b00220854803868e85cf013c260807108ce0b9c3358fb103ea35b42328017014e0c443378ed50eea1a3c15d87e70f7d19be3f687a51c561a3a260c04f08ce170c09782e71ada029c03983ab0cde0df2188c04f08ce0b9c3e781f520490b9e306804f08ce07d42e1812f1ada029c236831105ce19ac3c38bf909021b543e98c0909823e9a5fcc66b0c160044053807304ce1f4c72e837c8f0f19ac618812f0cd6182c00880a7167201cc24086d505da17e43c34b3984ce0df23c3c817203913063fa84c116fe3b3a25ec26720450b9e188804f08ce07d423686912006013c23381f506221e1c2e1812f1ada029c24184850da6182c039801105ce39dc1c385f916722fe2188c04f08ce07d46b685c3014e11b434883110f4a1edc25e86b91f2e0e1c1bc8ea7073e20642fd8011059a087c6d14f97897a1e940978465002e029c1be8fbf00e209ec7c8c2c10d1d1bbe510884f13f512f609784bd1f2e1bbc1cf8f909f2f12147758f90897b029c2368691097a3ebc7c7837d097a11b43488fbf09021b447c888151636063c4688f971fa9402e2cd8a2e9fab29ac5278fb519393efe33780729f5f12f43774f918bf2206273bc26720920a92337c2671da912f633784850c1601cc00882671ded0c46027846703ea170c0978d6d08ca029c18886c11cee12f472e83a7073e144468d87751f0b1efc15d868e9b47368c7c74a7994f20ce419d89c49b473e4c6d18a29109e))))) (q (q (q (ReplayFast.packedGroup 6 0x2dec5a3828d19fa18ec23d8b470b02162438d857100ba151c5a084bb01f20322678c9f511ea0d3c7114b498f9e277a471c14b19d910a647180c50d9600a421448d18e2e198414587da885323446188be5085228cc5a48a6088531fc43ab8fb50bf210a2618cf9d0fe123fe67889da91c700a406286cb0d2223fc4f388e313ca279c4f689df0c762c2c2cd847b16f600847168b471b7e3e5c3fa87171ffa276a5f8cb6d0f8a0efa471cbf10fe21fd43a183c112323b6c46584f10df209d44714bf193da18ec36587910d222fc41d58ac7014a3e5c5858fe31ff21fd45858e2d0c762dec5a3828d1fba3b3c4f14bf18c761b2c3488c31014a2c2c3f887f513be3e5c3a183c1158e18ec2cd847b16f62d1c6df828d0df63f744ee82f91dd620547cf837d08a2156c13a8e6691ff1b5c01480c50d961e447de88ff12be266c5328a5d14722fc450b863b16162dec14687f507823f4c6ac900310fe294c5a7871a91ff3ef401480c50d96408447f898f12a6243c5198a110b36019c3f887f507820adc81383dd200640645268df10fb94086365890b1316253c5188a0f0fea2b541e08fd92006292c5a78ecea00730c47d748ff9f7a031436586910c7623fc585902107562b1c0528f97203e400a754c0671d51400e3fa8e2d0c762d1c38b8fdd1d9e400a810c8ff1f7a0314365869118624084039813f16161fc43fa876307823ebc31d859b08f62dec0108e2d168e36fc7cb8717198a408a810c27d16161fc43fa8763078240848118ad5127e25ec47d8e2d1ff9408e47b893b12ee3f74503502185ea408247fc63b1f7a03143658691141223fc6188ad50fea286c1e08faf85f20d5440a8ef5089930c62b08fae91ff25fc4a188ff186228bc56f8e531d9d40861aa83af102a11327dec0c51dca1fc43fa874307823dfc7de4ff998623fe45174ee58e463b92805c59b1435401e41b9007001d3c6e00b8f1aa00f1dbc7f84fc5902a0c6a5c0c4f108d62e044884fa586b606cc22a4f9989e225027c2ca1115be288a5f8ca6517e228e272fc4e91cbd24a62ed89289eff01bc7ba4f4d83ee3db2772c3a705ea09bc0f482a491b322e446c4edb826e182c1c2860f04ea003273bc3d11ced2d160fb832c91b32a0c2a781950c451e8e1368fa48b17027404f8424818b236401486d1018a295c2c587878f9e279a2c5c90f12a6263c258879114ca162c27b872109d2157c027851d1f5e1714526859718062d343f887f51a4a1e8a2c5ca65121e254c4c784b10f22162c5118787149a40642cb8c03169a1fc43fa8d250e2a1e8e38b82b71f091e1e40a87870df61ebc3d187f50fb638845a24787902a158c2ff85fb0fe226243a18f7e8b172b5450887f507823b6c72e89e6818b00a446c86d10b161c7c0279007018a1e1c7724c6b9dd21c7c3f687a51db620dc63587ad031a3fc42788fc511953b963fa83c11dca23d43e78edb0416283a772c3c11b923f623c3c71f009e401c2f4880f0ac61fb42ff85fb11ea3e643b78ee50f0e003c46540c58e3e013c80384b10f221a447a680c51396165c8054d47801a351a805c9cb12d624bc475863b0fe22c2c3fa876307823fe42ec85dd0f9e3e14105827d138601cc1d68eda818b3d3438f804f0d2203127f0c5230cf1031680384b1018a3f8c31d87f10ec63e5c7f040c58c761fc43b18ac71f2e3f8c06250078e3e13a42af85ed0a393f863fa83c1161618ec38f87911fc2165c7fc85c50f9e27744088f309ff3188430f8e4d108a22dc2a7847d0a06197a7f0ca1f11ea1f3c76d902a818b1fd41e08b0b0e3e12c456a83d3055a03147f084e90abe14727f0c7cf13b6372676d8eef1b9103162cb8845105e0d042e288f10c422e3413e8417008a03140ed823a9e9b1c7c34885e9101e158c3e787ed1f5e17fc2fd88f51f321d0c3b78ee5179e1fdc75a8787001e351c1e082011e9a24b27ccc7bf0de60ae414d82fa8b1700a436884b10f22162c485898b129e29742fc8a4b1f02165c6018b4d0fba1fc4585861f051e1d8c2818f848b1700a436884b10f221a442c588eb125e25ac4ea85f91396165c6018e2d169a029458587171f09162e2fc8fe30b153aa669e8cc48f6b22dc2a7458b9d5217e401488d90da21a443f887430ec23fe47b987f5078218ec5cf8691200e182c3078ce70b163e647758c2c8b17183c3058ce705e20f0477a8fe11fbe0d247ea8cd115b21134025858b0f6a13227b9c06f1ee5401e3fa83c10c763e5c5638e2d15da3b3c4f18fe1200728347feccc519e717946794ff98c762b1c7cb8a29143e3f9e7168ece9d5317e401488d90da21a447548fe3a03e3efe2cb89869d53104c40c87f11f7e1d0c038872109d2157c75487bf05721bd27f0cef51fc62a3a7dfc4130fea3f845768fbe9fc70df40978fb29fc3104c7e3863b1f2e2b1c58587f51fba3efe7df89ec9fbb38b473b4d29833a168c5a0862709fe3b5a159c7cf12dd0ab63e789e2846b34a43f982ad056608d25b2c1db0cba16242c0814d16c93ebe390804f1f5d3f561a484a1093a3c8c4ae82189fa3028404e8921930e165c4904fcd8bc20e543ee4fc783fe1d8c75a4fbf87823f4c7dece5d1db53eee284865e9f6709bc0394faf8e4213a47d6c5e70a3920fe1ca883f0fb938b638a8e2d1dad3e5e01a80330cf93e462ce80fe9dab13a428e48d98052) (ReplayFast.packedGroup 6 0x27a283ec0f3181941ee3ee87db1f121c047c046978d2e2ac283cc2ef04b141de26784cd0a2215a20dcc3f9037141ce82a89ea964303b45904e8d8a32123a6e4c27720e63a343b6800f026a0e0c6e48e5ca0eb033407180bea0e71dbc13a8e8c8e7b01bc036873c9c733974039812f07011a7634e8e3897c702146068be31b3d0a5614a827aa0df41bc3125071832a1892837c7f7082e1e7a836c2d50f3941ae1ff8781120141a652a8a7318fe2d32833c455057a113a832c25b04ae0aec1144f7d9d2a3df267bc3f519ed418e28a8568a0470bcc0f58c7698af16b42b18c56960f157c5834e4992e23922755c6fd1d5510b6409842c803b027400e4e2188063882737c5a51cdd3d2e35b8bc89df315b477c47458f221d12736c3a91cd935563bc860d00d2185430b808905861be47d1850f010e11a43474cbf997e35526f8ccbf1be1355e2d28d5687af0bb41eb442d8f9e10b210cc3490431031634980c4913723dc81142e3813e0b8a25ec3e90979007600e889a9c431e147a546338c6638825d7c615175d318634a80a48d471a8c6304b4f8c662d3a7e3c6991f8d199e3338caa9b0b023c6c24f698c863da277ec34d1df92a6610f8a988273204409c442985e610a23a2c6770e892b4e10f8ad286230d8c1884f678c063d9a75fc0951d7d33be1518cee98ef0d6c63b5061813a027c213505f832a188206dc75101b619ea82ec74f15051d6e3ad820515c1416e5f287ca824b21840924d2183ae0c52469d01711a61bda069ca4d1a42295205dc0bb02ae034a82cc6991cf9415e28d85130f8541564f286fd13d1301e4f289bf180e2772829c2c704514146537874d14e5413e52d874d14bd405628d87408fff405452f47458ffe1d1453645fd801e17f2826c47b147541268248a189f7b00347de5049973a285281ac1cf007508667918218a05f005407a502b9cea27ba7dcc2ff196522060498fb88553107c21082a902da22027ddc5051f75409e4f2863b13cd408e4bb8e12a04313bc4a441459216262c52d8a0f144205144fd501f82fe062408b50039e521f643ee8bc50e160e345134fff829a160a7fec35503c20c527fcc2f3089500a630680289fcf1f444f6426b874e09aa7eec8fd106d3ef6007801111953e262608a6a9f0f100c4004f7f94d240a47c084c10e023a547658a1e9ee70d6c2294f6b9ffe276a7a1c00d00223d0a0fac4f103e93d0e498891c97f30fd45fc4f318c42029a498c8bf15be24c277bc0e700710aae43881de818b1d4475a82ab0f3900a6062802913dd0316062802913cd3b6e2cb89b09857278c2d189a4818b03140148e4a958f0b040e9822880531f3c01441af8b5a0d6406881af18a100a65638029018a297c5388a730bf2386452a4b65878230aa563c029158e2d926e7ca530b4626ea563c029018a2b1c2fc8dce9dab27ac767cb9d13cd397e5ce8a649b9f373c5ce8b809b9f29bc528841314c6256c48b89971fcd34865ce8a5096cb03145b28a5698d716744d9457f8afe197a106c20d1e85237646e8250973f177c3ec4ac78bf203140148ac71703298c52b8a6520322eaa563cac716cb2e7452d4ac78d222e744ad8b0b158e18ec3f887f51a421d343b1899714de23447ee4927935226ac56f89ba87af0e941f4901d06fd031606289ef0f9e00a40628a5f14ce18ec53983d70d9628ec2fc8a55124e167c2ed847b16f61f742c481d7070e03047b589ee924f03141eb86cb147600a452f869114e6299c31d85f916da28ac52a859f14e6247c4cf85db191611ec5c68729107a3e242c488550f1b15c406443d7818a29cc01483d70bf2295450c85db16ca1f721ebc0c514e60f5c6358a550052031452f8a670c761a442ed8b9f168629b44f7839f188a1e34097813711fa2e0480389268f1b0e7c622837f07d21e32635c3d7018a00a436885fb0bfe20542b18f2705e227bc2fd85ff1e4e0fa452f8a670c761a441cf84bd18d60d242488c6c87af00a436884b1018a275c5398a5f14ce1e443488a2b15da17e452a863b123e267c1eb8e530bb6322c30f8a951172153c2928fe096cb29543488d3d14be299c31d8e53123e267c1c7883911461f642cb89630da2275c2588b651f0e11d45b581fb83f6361c57f852b09312dae67c8b6b103937263908e5e9adb1f3c4f7426b84d6079477b4d5985721efa68cc18d1a3133c6161837e969f0bc43b78e2082731c7c41b8b4f0fda170c6b69055202e0edc09c4c6b88a218b40d9804b173e13225a7c71f09d23cc2478c0111b9d21fe77583e908a110a61aa81e904a10316062842901f303e43c348538b3616ee23d8dbe81f32eec3e789e8818b10a4062802901f216ec5078ad517721fd451089fb07820d3c305860f166640ba2ddc71f009e16ec635806f00e23b543d38f748b7723c42dd8fd681f321fc07c8b4f14221c7c42940f98d962d3c34885f90fe21d0c7b9871f0f9e1b5c305860f01f12d3e3f887f50e860f046e48eef1efd23b677487ec90ff23c42dd87f10e862502429cad50fe2288c3a1881105f21fb41dc86f10a1623d207cc56507561fd41e087f10ec61d0c585901f0c763e5c56387d50f2223b456a8bb91ab2214c43f89e301f233c450d48ed875628247618b4716f60bbc14683b9203e28345038b4f191623b2733c34f1ac2257400445478f9e279207ccac70c76)) (q (ReplayFast.packedGroup 6 0x215c45088c70db6032400080b11d3d1b6e2b685810a0e11ec38c80c9016202bc3e586db1df136960578dba9b47309c3068bb49a6f19bc5014c7f8ba2282a63bc38306fa06146bb43119a6e0c447fa4c63992e280a613cc7f14e52ed651f8a470e02290a597ce3b165b1614553ca3908f62972550c561210125564fb83cf14391ea684d8b2e8e5b080424a874f0cfd1a0e109872c8ad71f643ee84fd02863b7a296c70d1d5908b6557879d16520a1411688728a2306ec52385c714a5132e198832f0c0a3bea14fcafb14fa0fc4553423f893e120c265416380920d6c88282f91ec631dc04281a702c60a84149829f047e16ac80f41638092038c17c835b1ec631dc1088511034e2cdc882807303e614b481a849f0906132c2b58f7308aa06240b1810e8ad71ea47ac452d86b6032c613451180de01c42af81f3090e1cc434184ca81c716ac0714429923a232c00c8955175507a61ad804921ba0962071c0e300920d6c08a80c1165a07a4653853b0a621b2c3618029099211b430a80d30b2e16142b68a49148208365ce8a4483d3038c63381a700920d6c08a80cd03d2368c071859083d30784106800e81c71f3c5da81e901d6039c0718511005216ac7d8813b01da0d6c024852d15420bb416382510852078403980390902139c2b54aa1981a1044250839f070609bc13b807300721204631452d87ea185460641e9976a16ac28880e30d9203ac07380290d961a441ad80490e7207a401c90f903c211b41068c0d17ca18046d281bb154107a62d58fb101da038c28880290d92012400b849d0a5a13242408ef500e607a4214832704513ec61ad80d1035a3142296cfb108d6142c29684f4976b03ac07385ab06b601245da90f9093a13247ae85ab06b63fe462881ad1b013fe61ad80d102063fe287cc03903c2083460684a10a6213225dac0eb01da039c07185110d961b24348835b009243e408181ad176a30346c08481007207841064bb588da02545da8017090208a4884c42900e52ed601c8ffd073e18548098bb4a1f31444364846d01c603ac01486cb0b560d6c0248c51018203447fc8481017206f40f0820d181a1854300881701a6113c2cb839f0b0a38643e2856d0ade291c4a38983120629145b58d888a2303ac28885ab0b1e43e2288c0e30b560d6c02480d1020643f405c8511220f127426650fd802e07843e88b23001e128465445118172120477a807305e643f2071c5ab06b60124361910501c6303425184cf0a662be2071c6c306b601247ad85ab01c606240d3808b18a2127c06884cf099a14447fccef51ff201ca882c21505da0962881c23d0d1544062518555099543fe405831aa1fb43ec12c844b065608a287dc09501220bb412c8087089543e61ad804918a2133c26681ad0a22360677a8d8100e5095e0f0820f04ad43de3fa83d91c31309e07181a7184d43d6058814d152543ce2b68a48a1e3039c79f868e82df05c40b7831ea1df1f3c4f5504da09a297a4acc72312b21eea2fec0110bf93e3660680851f1943b638590eb8fa227ea874c7070e1220f2482c011001a003c48249c5938a0d144d54e0f8e22383a873c3f508993dce0d38f72a1cb1ddc7c34edb8b3a3b6a871cf811e5143863e787cd1ef139265cc89c28cdb25c43368e489c33283450b8a0f1c32285286fc1d30441437663b81cf04510ef600883bca1b70a4c13d488f911e21d286cc2171ea942de07490b6a1930db43e54f7993be3de423d89e49b6736cc8648a5a9b671acc6d950afa15e296c3558a3695172a2c52550d78b2e283286ac7e30de516564ef859513c9434e50689f90786287a857c6a5215d3e366a78ad11a8d0ef6006800f1f19057e22684531dd63bd4151815f077943468588a33219f1aac52b4489859e122264ac6c3192942d685a8a330d62298a3d9c7b305721bca76cc2171db1433635f8028a1970d4c0248f30a1931ab44e950c793aa1c2c4e950c594ba2c045324e059c0a2692633c35b18cd2ce61ff8b38a187064c64f50c18a0a13fc30f50bf94d618f452e50bd893e11aa85dc9eb0d4a279285ccbab146142de1a6832ea16b1a6c34f8a36989f0bcc62750b385ea07a412d4b838a822e0a858c6950d3e28c27b5c7011ed542be3588a30a15b29bc3528a5c847f0bcc225823f054942ae53789d5170e28a2854c9cd067627ea6e9c80b1ba52a265448010979b069c5e650a78aca1ef24e3c6ab0d5a271a852c2151ea9325610a868891031c2c4fd44079102101c0438c949bf71df46fd50a38efa1be2850c4a90d092cd659a800ea13f28a41e78a02a13b14ec29f8684852b0a541c2509b857e0aec343509985820b14343509784de1c8c37950919cfa424268fcd1f14bd1a0e34187bc98d301bc63445358a7214d45bc5095979e021c55386868f170b2c3c55093807600f43454a8989522a22848cd2314692f3e3458bcf0d0914f6343853d0d153d867b088fd0de92f4e5388bd314bd423e32186e29d5729cc52e8a6f145227547558a6a891309741664161992e12241e78160a11b4124508508b936a2e744dc5001940a40044fe508994e21c2c52f4e4b93ce392c4f7508780de01b43a050859226255c4c98846a107242c4a7898b108d3cc6177821304b1249e2ed8927033a3cc234bca6514ba18ec34b4cf199e20e0a840c7c30f720afc17d507f8e02) (q (ReplayFast.packedGroup 6 0x19442b2450b8ed21c843de82ef8a161bc20d2c6c10ed20bbc0d287210ac21ef20d2c1a5101e0bbc53986c112521bec5db880f0d820bbc54d89290df623f43b48685118a00342fd88f0918b2314478812b0b8524a63b4862f8c5e1ef2478ca731cf22922177c7690d821a1c1778211000d069636081a505de23c484e800c91e31da436088f10d0d241639085610f7123c645f81a505f20bd4360876911e21c7c2f986f30de21ee43f689990a163ba2478c2cf140a28ac19c8a731946286447888fd13de0ea462248f18ed21bc43dc850b11e106963608769185e1f042ad8a9b001a06943b486f911e3231468141a58d821da43e0855b0f761bec47e85630e3a297c38f8a9b001a28ec3918c2f117e281434381a514e607dc108899911e204a45158339120a2d1a48ec4ab08d524163e387db063a0e1c6eb48f1812209e4465ceeb07d61142462c5ff08d122fe10b86c11b8122c62e88a4891531dd43b9800c913f204c47a844e913b1dcc61d853708563bc45544827894632123b2c6ad150620b454a88cf0e2a38b43b287d90fbf14045f0472d812a10ac84e86c1044117f630a8617094a13e664a800c85230a4417e445d869a3342202c7710ca10ef62d680491fe9039e24e80e68413100c2028ed9001907664cc86f882bb01240768b93030205720b9c7f1056e1fd2044c35b15c50216202800c807b11ec4d64011994e41da006c00d001e004422e8fbd041200660b9898900220764793800d001e00f404480190c1a261404289a10ba20ef222ec1d91e4e003c00680110c1a261401e8173131202144d0890517b2339c2e88b4281130764793817313121dc404442e38bc6086638387d883b31fc43a18eb302e70044007800d181a02140b9892d153a13e20e4d0c10b0105ce01689810392213c793402d801a00440078f6303923c9c0b98d470022003c006802d117e353c6658219125900b60e48f270fea003c008800d181a021422e81c91e4e355c0b98d470d422c2c3f887630022003c00688a9005a0f84541820106762e741b185fd114e2174209889d0fbe19f470d872d0f9234ec2b783210932037c0208f4b04720764171472d9aae05cc6a386a103923c9c0078011001a386c100867d0fe21d8c58588a9113a00b43e58b9b08b2117c2c08cb10e591f7e44e802d0f8a1f1c3238645064220940568e3b0b061cb645885f9125117f62fe8d4e88bb117449645fd83923c9c20987f503923c9c008800f001a22a401683c11b0a367c1ef83e11616212227cc1c90fea3c9a22ec3e706690cce56c820a839318344c2856d0022003c00681c9119618ec306898517b2339c3e581731a8e2bb43508d571152227401685d11c76394c2c084750666076c32e90f50fbd0cce30689851aae0044007800d0392232c2e88bab0bfa05cc6a386a10c76394c71d8aed1152227401690590cc2241437d876b0de21bcc26984f31df201c40a08279107a2e6c5f141c98022003c00681c904131f3448e41c982e6351c0078011001a18344c2856d181a02142e88df9066622fc49882090392367c1008aeb06d216ca199c00f0022003430689851aae05cc6a386a11bf238ec0a685d10fb20a3c44e88a90ada16042838841118a20e4457883d113e19340168be30b62116c5cd847f15761c6439684de84130044006800f181a24c45818d4e83930cdc19d8333125905ce1048f27001e0044006860d130a05cc2e88f6282e708ac008800f001a3d9c008800d001e05cc45f82ff04123c9c30689850012260419c856d11e2355c454889d005a1f2c2c08f430b6616c47d8845d15d6134c27c8989039218ec3218cc11f7a241413e87251d8905ce004898106720824793860d130a15b41158d570022003c006889d005a0d8c72083030602160c2c08e930b6616c4465814108b611ec5cd8827103a219442b882f02460324023819102e603fa720c0111a9e0824793860d130a355c007800d1d26232c7208f8d8ada37d27b3cf8d12593d8e5ec891c91e30824793860d130a0024008800f001a0f045ec8ce70ba237e44988429870e0dfc08d8dba841300244c08011001e00346068085109e1fd454e892c80130044007800d1a9e1f44465820911e210a479387cf19ce00247b18d9e9d6702244c4400988523c9c008800f001a2b940044b8b9a4a067c3104429971618344c28209001e00440068d4f0f9e339c3e88df908520e1c87f4df18b56319a5c5c209031e18344c288f11aae3aca486c1931be108261048f668c5b1f742e28dbc84131fbc10485fd102a08ac486862d1a9e3e347e28b8b04650826008800f001a08247b34ff58ac61b2c2674fb1801e0044006803d010a268434589050d7a18f44654f7785f21b2c607433387e60cca7b9c5630991355e2c9890d801e243246dc8db0fe1333e66d8c03199e350c6ab88449ec7186c006800f002222a444e802d1252165c3fa8c3707be300c5a687dd1a4a3dda073c5ab00920d6407580e721fa00f27acc5db14e500e607580e7166a00e278ed09d1d8f2f3c0c585909d7b031c2c146a98a961aa46884ead948e14445d54e859d8e1a2a29ecb270ca203ac78e440b94fa12ac10b86bd0a7a4364742909308163af483e475989b21d6437042d18c1a27dc50e8a4514861dac1684e9f930618344cf46db8ada37e43ec8581051e0534283882b00c2) (ReplayFast.packedGroup 6 0x276c7a88f590fb21f445078a0d0b2e176c47b89770e161b6c7b28a0a8db71b6c71d4f658fa2283c38a8a0d0bb6281c394859711ee25dc49d860d143234947b1ce770fe93d664ed87d1141e165c2ed88f712ee104c3ee8b4d0e2a300c76f4f519e9628342ed859713b61f4450786ad13e223dc4bb80fb0b0632dc06387d90e2e249c2098e130fb9249e07b8a0d0faa249a07dc0f70faa28342ed859713b61f445078b43142623dc4bb87c50ada15dc70c87dd1ca6282c37d8717106e03ec493c927140d03ee2098f2315b2384c06b80c701f53d2e50b8f498f9e276a0aec3530b56057207dc14901f5345e4028d169e8720341e24f3f8b4e062a093c127017d2a4e00f8a92845b017c1164de38faa378a793c7d51efd32463f78c908d2718ec3494f1d803e43d23f0c5db0fc11cee352873a9b1b0c5c7a447598b3636320ecc77903b1190e32187588f67167c58842bf857e1eca09dc769122104b63bc86f0811704b40454127824e022a098c131011503c6078808a8197032c04540cd819a022a09bc137011502ae055808a802b005409d4013802604ea789c5d113913c267968df89de3078c12882530d92013276cd0510e862004766c60310353b062e3905e9b1b15b46c64eb58e4a3f9a759c56d0b9e13fc2c04eab901a345e68b86068acf06c42b34e93a13e29ca673cce713b13a162b68a1c9c83294c514819d1375361622a8d85089d378e7be90289baf3d6452a4d9394e641443f949099bf624224aec95d1ac2022a007c00f04e6428a484c00d0ef624222a9c7c90aa5250619682bb0c0d15de3e287d90aee197a0ecc94103b1361615e8f08899703b42654a938b6616c40a0845b1525353e1f6844e9a8f3c841f884689a83063484a4d3f949a350452a4ced83361892673c9dd079e27ba670c4ab0d09089e16382269997422c4de477f8efe1e040064cb184222afa642c5f111e931f617883b8987715b44e44c1b943a0f2450540bf817e022a012c0250c0d304669f89e4981b0b2415d87ba97db14fc7634be38366205422a4a9981aa2fd454c4bd9a1ca181a5dbc2f107ea114a221c7bd08861ee25c9c9d10e02273246ac44b11aa0bf415c837c876b0ed42f9443d8b5218e21dac3b508792cfe1788f64878b06cc2d6863887130f141e383891e252cb6742868496571884861861e95c7204c3f6411d823a0dca304c6151a2e1cb2067c0cf0115181e3038608953b113c22a82bd05f91826304800c8f4f21144428cec83031e9c3d281810c712a1e3b6876f00191a4e349874f1fc21e6a519c6f30a721bda4c4c34f15f926061fc8de2926305240cf492d8126025420648c5838e1a4c31d85cf0ba608b46ee88730cc508b6349870f0459103e51b8b9d146506161c1837d030a103a3b1ca871d691cb630b800c8ddb09dc1c146eb8ec60f6c3f946e993f22ee450642978c8a3382016c3f707ea00b210dc21b191e1a1a127c4ab0317180476340f58b3a26e205ecedb049e164c2c8818b0bf2180430180bd001a03d46b487430b3a1fc44de40bd9e7a1bac3618593049e1644078818b0dd20a5c05e80130b1a1bb43e788c502ce33c43968f1f0de52316006822108551cb67d08c7d1fee15f42b246ed8b22062c2c6838703161f3c376839f1cba1cb47db8eaa8e5b3c7c378822f09ca0032376c18b0dda3c7c59586f30d1e402400646ed98fa3edc53946eb8b26093c78e46e98d7e11a22c6c6bb08d10a5e2c9824f0b22062c79e8297009611a435d858d0a32306a2c6c015031612343e784c90e7214c478f8d928a5f0a840f84469a13a2f3a14bc0130f9e0a5c3e88738852f164c127859103163c7c342868f0d8608540038b3083b31de40ec89a0849f129479e424b967e29c2123c8c5147d090e79f84ad001a0e7c1f5813106fd08f628784690a5d07b6697890a80771f3c0f6872701c60d5411e80c1019a00ec123808b042207840ea82970dda09dc3758687202a3fbc25682730496164c2d482430ada28fc7568a44849703ac0d38117031a093c4984247895600ea121cb2d0b0a38ec2c6403b847a033407187cf03da1c9c74682430ef61a3c1088c110075090e3e7835504961a1434782150486091c496800d203e069c1fb84550b52205a2c6cbed147d092e11e80e30f9e07b43938e8d0dd21bac066831308d6022c10881d48493092c881424187d60df211ec355062a08f40d3824904820dee3bd877d0019092611e81a703660d543e781ed1b02143c766853b1ffa0d5400689810efa0bb410a90a304ea113440b860d027a3cfc87880be847b0d543e781ed1b02143c18a87271d9a038c746837b049608f4124868b021e163408c437b86aa3ff4225872d131226043bd86f906f63d42120c68504821a3a4c0c981214600324c4c18520e91cb67fe872d0115260676082c30e830fac00641ed80de01b41d880d103da1d02498c44b021a0942496c21504862f340064929937a0cf450248f194020cf44dc48c58d4a2912259ca3f148612cc522408f8d820be4129408d9e463022045c08b011e0234006472d9e7e11aa297c6e90d0906960d28a550a5e1bec38f8a731eb21f622b2c7d914e514be3b486c10a5e1ee40d286f10ca23542297cd6d14e6069440c852f0df61b0445f8a9b1b8208443968a5518262924307800c8a5f1b0417c850b034a1da43de86850a5e)))) (q (q (ReplayFast.packedGroup 6 0x62344c3c10faa100c7b145098faa006430a8f62832741640c983c10faa1a3c6b48f4f1ec5064e82c81931d8635a4300860500310ca65bc868883271f5482c83170326309c6b48bae83272fb42cf8193118641643ea8d691fc2300c0b98cdb0fea2ed41e985cb1a4a39220c9d05916f22fb457387d51f1a035c07980ed01e226dc67081530d1e35a43488b93098607dc194832b0032010428f85a5047203f407f82cf031e051c229844b102a202c1c38ec3184e1f740c98509209705cc7244f8d8faa3e3482550598faa2b9c819c771162e309a344c689043e001a5f6ca3515ce1afc2528b7717da03cc8194bed8faa1bec5738bed094a34d44db85910b4e3b0c2ed8b8d1186412e56c8d9097db1afc2528b77031a22a4344821f010e001c5f685590c2a206421b87bca0931c0438a89571326244c7548a12a06b42c48674fe18c1e182c006478f8f76316c3c74a6194ae1c045304ded902a22a46f68fe0a0371bec80d8ae6a06722a467080f0a037205430086051fc322a400c82f10f753ea625584ad01e62cd4078464b8602192a047c1e1011d3d461a98f509f2b16440758468807312ac25680389ea303b458f4ec39ea2292a724c6d314b21c5c84246d38e121c0484144c3898639245c98ec30676318c22e8e4917260cec63186d31f1b0f041f98f638fea309a7a8c701149d3d262d68d309e471c0438b8993108e2982761cd911c9128d651a8701146139264f689d51c920cec6314e498da6130c7d08e491016309c73dcae508b9392626186d31c9239ea752c3ef07e2003273dcf2308b9392673d8e491f42130c73486fb01aa07dc29f8bed1f2939ee26180650da5392626186d3006e3924535845d1b162a641f98bb50a22309c2b68e7a9c93130c3698a6b14ca11741e083f31572309a369d03317261b4c1a08a208da72e4c38086d29b2341fc4f244c389862e4c1a289b7936e1c044d94c7f902a3bd4227844d036230ce17b807297db1afc5bec5590f712bf6405877118652b0e736834907ce2bf454781839586060c0094ac3a05a060c00a496d9f56181a44dc61f0c42140c4b64405990e0cb207dcf4913b6285c07d8405205103ee07d8a090b361f4450786ab142e2fc423d8ac311ee25dc49d858116fa16243ee87c90ada15bc2b88717018215ec1c3889b141620f40eb801b0c1a209418a89c3143206fc19b834b1bee27c2561c0fb1412166c4ed87d10f9e283c50b847b0bca412a3b0c761158505b636082f91cd61ef440a8d5081f705b407d8a110d7e285435d8a0f13b61f3c50b8e19175610162fc8c7e81f705b433b802914161a4447b89771276276c3e887cf141e285c31d85d11bf2394c3ec828f0e162f1407d8bed13e2101450c8d91140e226c0a68e3b0b3a3bf44d44d9196163d8a5f6c16d0cee00a450589db0f9e285c3e88a0f0ba21f645e286cb13862d0c50986fb0d2218ec2b68b990e861bc426985b081f7174447b8977141a03ec86b8bed0db519a62b18d9100131fa4004440590123d420b6c405142212c40b68a190cd23e345078f49141a03ec47b89771276285c5ce8e2d18c230dc5858a83105a22f42a78e49152a17843ee814921ae189a724ca170e2e2d32334c16d143219a418b8c731f1a3922044c1b3102a0222724c669062e1014508816d141e18ec7248d4b0bf23f82724c4051422283c34a863b08261f3c50b9049102a158c7168ea50df61ee43e1874305f23922752c695155e1f643ed828b0bca226a334cf4b080a28444f88f8d141e19a47168c151352104c47b89770b3a17e4505856d1cf237e47b38ede982b0d442654669880a05b43348a150ac61014508816d1432281c300860517763ea458587f50fe205cc7618a8707820f4c7c68a0f11ee25dc49d8c150f9e3c3c50b89c31742135c3b24c158fa6305475246698cd228627c6c7d113b505b6301860d14163d2486b8a0d02da285a5f6c5c70ada23dc4bb893b0b06031c4ed87d10f9e16045078a17196e11d43ec8f8d17361c5c41e4af995f212945f64405880a3cfc4ed87d10f9e3862202caf90e8610143f88a189e7f129479f5015842e3a641a78c86a01317448014ff98ada406a7fbc1b306a2114a7facfbb19693f865568a0a9f7b0354109800682db23dc2b685c70b061f740a685810fb2141c4bb828f107221842d980af024605b43104fb18ada16cc2d88da5024601fc26f4f1185f2202c1f98b031efe08cc0be8f109eff0fcc1a7844c80130be42b186cb1eee1f0c39b81b10a7e346422882cb00113df63558c6e9ecf179475e4f6597420b8c41c8e771c5e1fca423ce2d18c2211a7acc75507a21fca7a8c0fb17b227c2753cc191429236e2c788da924f393431040fb9e9628344f885db0b2e3d447ac8f651422276c3e88a0f0d2a18ec72987d90e2e03ec1a187dd1806226a07dcf4b141a27c47a88f591eca276c3e88a0f0bb628442cb87d90d2a18ec72988f712ee03ec2c180c7124e104c7534f6593b6085c2cb85db0fa20d2c6048a0f190e1a4436086c3178a282423d8b7c853f1af414f8e989eb3276c3e88a0f1352165c2ed88f712ee24ec3ec870b0e2a1c5c36d8a0b0c1a28646928f591ec6281a7acc9db0fa2283c2cb85db0826038c50487dd0d5611ec5f88b4d051e226c0a685889ea33d2c50689c31ea20d047ac8a069ea3270c5068f4b0bb6) (ReplayFast.packedGroup 6 0x3b0c51a859f1806309c230800517ca3e5c5798f2303fa26dc3ea87f5186e0f046698c6283fb00145f28235005a42c43ea807f1d8628d42cf8f9715e62b9c37d85570e02150c1868c270fe2300c3fa87431e4607f41e090491c9a3a2463186251902150401484430f721ef41be82f705e2111c4a2827a861b155c380807f1d8618340168a350b3e320430f85410619150e7618235000a2f943ea87610a86309c3068c810c3d155e2ab8a59046a00b485887d500fe3b0c2308c270c1a2ed42e587dd070e2b9c4058f690eb62e4c63182f91efd155e52c8235005a42c43ea807f1d8628d42cf8461184e18345da85cb0fba1c240028be51f2e2bcc486862088c329645dd8234805b08d43ea802d184e1184290c69509c514262d5804921962e540d38ca70019118601687d5184e08d40028be51f2e1184271cbbb14b1118603f8ec30faa00b46138235161612c4579817715ce1e4438087171326118420a8e4d108e17840a487dc88c301fc2cb8ec2882b2c2c6018d8f0c4900b603f8ec30faa18345da85cb15ce202c11a830d0a8214c4016817505e21f741c38cd8861b2b9c37d8fab02eb1854396407f95ce1bec03f856312da1bec5738005102a01fc2b187d502ea309a03fcae7146a180c03f82f9146a1f543018c270fea0f043f8874300fe2b9c37d830d1f3d0fde40a82f907ed05d63f88175176a1d0c01487b883ff00145f282351f2e2bcc0bb8e491e463da452c407f800a3b8c3ea84c3184e08d45858b9300fe26dc573881502ee1bec25885a500821b4420a82cf05ee0bc457a823903fe1184233cb170f71118614685410ac2156c6888073001a197409f816b210510560028be50faa08d457388150df61f0c3dd878f0ac21d0c1658b9918c636441a48c7e87ef158c3f5430d8ac23ebc6c84235800a298203fc0f715ce1bec3ea807f176a013c2b1896d184e05d62b685d102ee1fc43fa81731b7616c40ba8529061a392203fcae7102a001437d87d50c1a00a42ff85fb184e00341788b170f75013e51a859b0faa00145f28af3176a37e42e8856d1c761f2c2c0814d016211ec0648a59131621548744005800a013c3ea807f184e2b9c76187d50c1a2ed40c985d114d1064e4048beb0c0d051e170842480ff001446187d5028e213c631407d8d5612ea027c00511861f540a38c63009e01f43ea860d000a230c2cb8bb50b961f741ca838700fe187c3108195082a14240bb82a719e2392408d85210b6901f63ea800514d201f42e58da280ff1f540a38c63000a230c30b804f909e309a002c7d515ce40cc002804f20363b0a027c00515ce1bec3ea807f009e309c306880b176a064c3dc404f8bb61f5411a8bb5009e1f7403e838706eb0fac626423580fe1f540a38c630b96300c69281fc809f013c00c8ae7000a2c62027cae711521bec0028ded1d8601fc3ea804f176a0bc43de81938a82249203fcae70b3e194451a404f8faa1834613804f00fb1f540a38c631772064a027cae7000a013c1f48b190031013e37d8ae7000a37b4454804f06fe3bac221855f1aa2144c2e1404f9152338409b8b19166900163ea814718c61a4457386bf0d822e4c261807d046a1834613807f0df6013c00281770fe21fd45dc83e103260dd438487010eba420c09f8d91073e2a3c1be813501460064544813712d201cc2ab84e30a3a3eb43358c031d850dd63ea814718c608d43068c270d222b9c3608b9309861afc03e87f507c21fc403f86770f22255c4c983750032147c59d4375846a1f543068c27028e318c5dc8193000a04d454789e8846b1f5403e8235001a0dd430b8c2686eb01f411a800d02d61f545da8ae70d7e28d40bb81730fe20c347248aef0a561d745ea8a58861b01442eb87dd028616d42d984610a521b6426f895706e901fe6fe83df05fe1fcc0c9875f00fd08d63008ec30faa2b9c35f8a350b3e147c0a38c63180607f430a8c2683fb05dc61b904a823b15b423d8e3c800b2b9c3ea83c1000a2bf47b1407f94b228d46fe81fd046a0abc3e4823903ae19746c88041073e26dc1ab83151f6a3672002c3c115ce1b045c987d5098601f40a38c6303260bfc186800515d607f47b18a590e2e0f040bb87d50c1a0fdc5da80190a3e42141c8811c800b296438b891303260f043ea8c6302ee05ac208860d176a047c03f82ff06e60ddc575831f0fae0e440e280dd0b6a16cc2308004861b1f54631819305fe0f040bb8ae5184e18341fb8bb50032147c186811f06e60ddc3eb86df0b690c36380898b1216253c38482ff0c922bac0fe81f90da633041c8837280fb1f5457386c10d221a0461382a70d7e28d45c98413028e318c0bb86fb0fea2ee41f080fb061a3b0c2cf8c0300fa3922186c2f1102a3fb42b0887f1dd606cc0d884bd06be0c34233468195ce1afc51a87d50df618347d58bb50a82180c761859f1249064e5098701141d01f62cf807900fa2acc3f88ccf0eba1c5c52c41778e2a1c1c52c41478faa1a240a38c27062e38845d7414783261a240a380f3066a085c5c98681092241645f680f3066a07dc197833715ce1bec0bb89b708ba36420bbc6b70b4a010411c8e010971051e3fa8689032612b42488bed15ce2b4c0068335065a0a9c06b8fa901da0cdc34886c1136e2e4c2d280411cde12e407f81770a062bbc0a38e488d13064c2568689031a)) (q (ReplayFast.packedGroup 6 0x25bc5a1805300aa01d403b807900a22de484186ad0afa075c4298e7d210915fe4b9897b00ca259a2bec96f00a6015403a807700f201443e8908310a61f3c4cd857f018215f48428e3b1d96260c2fc89868aff2d0c6268967068a15f4029807900aa01dc028807510a6421404d809d02021f448418019146a1ab431e857e989b214c626897b16860d04830858b070e0c543e8834d146a25cc2e883cf1d3d3136029807900aa01dc028807510a642141ab87cf062a266c3e8838716d2420a5cac5d10fa228d22bec57d0d5a2eba2bec8530afa2d0e3e7899a8afb014c03c805500ee014403a90850fa2420c00c8c6f0afa2d0a51ac0190fb1214e159899b10a63f4451a859b1e7e25fa51ac05300aa01d403b807900a225bc3e890830566266c4298a35172a08ac7e8809f013602845f689970ed237046818815120a07dc24889591dea01cc11c84b91d5e06c419b866712fe209c752844e97db027c0508db097d3165c2ed8d5a972b1acc35b8b95132d28d64b78a35175f1f444c54b959a0a25fa51ac2b31336027c05086ad146a027c4bd834101361ab4429823903ee3702429c2b300a6015403a807700f201445bc90830d22027c050899b10a61afc51a485380a6015403a807700f201445bc90830d22214c4bf441d813e02741e1841c972703cc78f4b798fa225ba59dc68f1e3e0cc2591cd9705bd2bce6cd879d050a384a573c7db155e15dc1c8838f0f8621ca17eca5f05fa1a945384637835618dc5438f9e95a70d5c5f14ab38b2e29522eacab30bae17544204ab38fba1f641ca871510812a26179807294d32edc3034a61a13a350251acdb1132d26de3a6879e92db262c14f898e896f1adc25b496985e220540d98be308a633bc3f2494594e617444cf891f04461e4436d491380e201b42fa490d81aa38fc66848cb862a23263e881f0918716744de48a1940a0cec4eb48838a8a187a3f5c45b09bd088e1118a711ada29cc6eb8baa8447088c52f45278932149c2d847c38c8238a23d3c63d108220f4441882508b62d6c372874b04c51d8641e882508b616c23a2c0ed066a087c396c60500191bde8239041065d121e0a4814d020109a63b786f304d23dd2093c55d090e1342077c0ef024d1b7e15d844a8da7067419f80fe8d6b06ac46545398de61bdc29c84f28d130df463b8185058e1a1a340c37d07f60fe4006420984123022335cd7d10010b6635a82d90e262dc2324ca1d0b9628a22dac74514cd155e8288a648a8703b46688e6304ee2a8c79285370df10bf63268c930d2a0694533429b87e60d440d98ff7089e0a6c17e8e0d1f0d14861e88d0688ff3aec71787f088cb1b0c57d44618e1e2a42214c429164d110e59384a50853357435d80eb0a7e3ce2203c40704ae110c3018428888716ac25286bb0c2a3b1a214c9e30c1a278412b80f712de23bc4ef859f0f9a27b42888b9703fd095e4ec842904ae27ba214c429088627821ffc80107fe05d2221c9a513ba180c5fe89e288531834203c9ef061b339c3fa4257909e277211ac9e10bf2278a0fecce70fe5065e537891514d505de5908fbc828f1d4482e404f8ba227da014c2cb1f9d009e40083ff0c0d00660278235000a2f94579817715ce1e443ea8029184e18345da814700322e4c2618ee31f2e07f40cb85d10ada16746fc85810b061f2c147883900c2232445085b108b63c7423f81c31b0e1c0401385290ecd065e0a381fd0faa00a4613860d176a2bcc5738791032e07fe2e886da83fb05dc03a807700f239220cbc7d50052309c2cb830c80ff0b3c3df401983fe00b43ea8029184e18345da81971d86172c00c83fd14d1006601687d50052309c0cb8ec31b2201fc4db835903fa013c51a8049203e2b9c365840707fe00642ac8ca483ff00b43ea8029184e18345da81971d86172c3ee842914d107f60cb8ec300fe07f44db407f8faa00a4613860d00fe2ed20fec04f0b5628d20cbc7d50052309c573804f146a0586365880901cb158c5f48606805300b4461804f146a08d40028ae70faa039434880290d962c2c5da8b931d76396c0ff40e5809e28d457381611d86158c01688c3046a001437d87d501ca2e4c2618ee3028e2c2c0ff83d31c9a1fcc21287431bdd03960b08ec3005a230c072834303fa26da0b0c235005a230c4c6817716163aec7e68e4881cb08d429080e4828f00b45d088c281cb08ac11a802d118626340028be502ee2b9c3c88f971616051c1e980e51c9226dc02d8051072a065c3d34147846a00b4461898d15e605dc57387910b1620fc7438a951c92221c726814681cb095c6c8802d118608d4585898d009e28d40bb8ae702c20f4c0728e491f9a3b0a12bc3591b21039e24e84a10092164c0738115022e03340d481e11646355a0fec04f146a00b44618ae70faa0cdc19c8c631b22039602482570ac616b462b84d108ca03340728114809f07f43ea804f184d07f60fe830d8c063b0a0fec7d50c1a2ed45798ae70f22167c2e58d5b0db601fe0168cff1185013e0028be5046a12c481a802d118605dc3b0898d00fe1f741ca804e80ff1f543eb807f0c3641ea03fc7d5046a12c4002903517ca1d8403f8bb50bf23b0a03fc02d118605dc2eb8173009f1fd41e98e48805b07f4016807f0c1a013a03fc235005a42c43ea8a35000a2f946138761046a00b485887d500fe) (q (ReplayFast.packedGroup 6 0x1dc03c805116f2420c01281f701c225cc0138b611eda1d0c050897b02ae25dc4bc8aeb133e0f04405880082af02844bd805300aa01d403b807900a22de4841802503ee009c5b08f6d0e860384563809f132e15f44b5822920a625341d1896f0706055c7fe422980a6015403a807700f201445bc9083004a07dc0138b611eda1d0c0708919120208a2050c57f004a07dc01380e1158e25cc5f7906111be2d944bb4027813e265c050897b004e02744cf40a1804a07dc07089730afe02844bb897915d6267c1e0880b15b902862be896b0d820be42858d03004a084410a8eeb188a3c6204fc05300aa01d403b807900a22de4841809f01421e8438582b2813b00942be896b042a3d3c012409b97de25da03ecbd70fb500962d2896704b202744c3802512fe03844b9857d12d6026c050859b00fa262c79b8f5509221d0c25c86b1132e38c422c87f3133d1696012897f0b4a01f4311458b8ab6003212cc02512fe166c12c4459878215f44b5808912f60f3c1e1866884b301d403b805300f2014402a8b6110be02744c3858b0b76265c04e89870afa25ac03c807700ea01540288053004e25ec40a825907822ae44c987f30e8639ac38e845921050966012809d130e15f44b5808905f2013412c835512dd217e03a807700a601e4028805516c216ec4cb802512fe15f44b586c710bd16ee012897f013a261c491858b8c06267a04ec02512fe167c22c898b0142027431385db0f9a266a22cc5bb004b00944c7857d157e25aa09cc027133d039636580e4804b04e44bd8025130e009c74f809d0142165c626402781c225cc2bf8026804b25ec07089730afe00944cf8027879e162a012c97b004e20144cd857f08b20092402c0e112e615fc04f809d084a328c1e7866992ee064c4cf402792f6027c05089970d363f8c01386691335188e5d7896e804f1a6c0708973013e028446f83c3079e25dc4cf88050f3e1d0c0134139813e0274050813912ee22344cb869b0f3e1d0c3a6899f1d3e0fb44008807101a266c4c385cb0c452236159888d12dd248617c896c911b15f44b582f90d9601e403b807500aa014402987d106aa420c129869503ae2abc37d83f71fa104e62be896b013a028409c899b111a265c36589b7102a24824dbc57d12d60be4070897300f201dc03a805500a2014c4b78355159e094c84181d70d2a2abc37d802d1cd61d0c3b58a8d133d223604f80a10d3619a64b787a10e162eba09cc09f00f201dc03a805500a2028402987cd21061a5409c89970f3e1d344cf86031fc504e6029805500ea01dc03c8051111a03844b9857d12d6027405086cb0cd2261c2cb86270b8a171c4c18e9f02720f6455c9084911b20444038997111a267a004c00907ed25b61ad8bda911b027c050888c9247027c050869f136d237e2bf858a911b1d3434d879e8117022c039487186b636d222cc3c10b1503864b7857d12d601e403b807500aa01440298b4301c211644bd80e312fe1f4442fc07d21051166070857f013e02744b6842481c32ebc5a185bb12ce2d0c2bf809b00f201dc03a8055013a014402984b108b22d8434a810101fe02b407044598afa25ac1a5821718121b0c64340e180ea01dc029807900a201542be896b01ae3c5c5b083171246237c0708ad110b6217c0fb887110f2223457f8499000611640ef866280fb026c050847b00f92d0e5a1859d12cd2d0e2be896b069605dc7df457f92de15fc4c38be9168525b61e0845c8aff0cdc2be896b0afe25cc19e833912de259c4bd81b312da02241e08b090fea267a28dc51b177a1fca584c81514d125b62be896b01c625fc4cb86b100f201dc03a805500a2014c3e7899b0fa22fb4841457f8afe0cdc04f80a118ae259c1a1896f12f6318c584899712da1e7a584cc630afa25ac40a8bd90f9e267c4cd8233161102363b9808c8467205417c87f3078208cc63f844d03560e1c54387db005a2c163638b04961320542be896b17b2267c3e7899b05f2318c3f983c118fe11342b0838716121efa631c57d12d61d0c631899705f23ddc4bf804d18ee1a4434f8b37131d31de2be896b18c6265c3a18f7712fe01e403b807500aa01440298dbf0fa211ec8414c638afa25ac63b899f12da318a63bc6830c0d315e19b8c5712dd318e3a1857d12d6026c050874d131e085c3478afb09221b0c25c897e92db15f44b586a50d3625b262bc57d02ee25aa2ddc97f0d5616ea2bfc3370afa25ac2bf897b06860ce44b3897302ee25ba2bfc57f0b3625fa2bfc57d12d615fc4b9833d12de038c4b3457f8afa25ac2ce89670092362a2bec57d068a259c19d897312de39ec2bf457d80ea01dc029807900a201542be8b610d42027c04d809d047207dc100897318ae259c63b897b084a0f04631833498ef01d403b805300f2014402a857d16c2027c04d86a1047208044b98c77069225ba63bcc5712ce01d403b805300f2014402a857d16c2027c04d86a1047208044b981f7013a0cc4631c0d71f21315e03a807700a601e402880550afa2d8404f809b0d4208e4100897303ee03544b742b38566266a2bfc99f12de315c19d8341068a15fa62bc96f133e01d403b805300f2014402a857d16c21a8404f809b013a08e40fb820112e625f44bd842507820cb419a834d01ae259c30180ff0b46261a626c5c70c4d214e2bb87ca8afb) (ReplayFast.packedGroup 6 0x1e44012807b067607d44fc859711e603dc0ff832484b301ec19d8259064b1f3c5014259831e01ec19d81f513f219bc12c429d983243aa12cc5970c4108e603d833b0766280c0fa83871a6e1f720fac07b067607d42fc89f683eb01ec19d81f5102a28043e78a031d2e43aa0fac07b067616b43e78a0303ea28141ab81b3047228046988bb304932b942274239805e009403d8791067607d450283570b5a1f3c50181b311e6038c11c8ef5073e157468d86390bce36ac4fb423981fe361454e844f064e06346cf85310bf6244c31c42378fa22eac4fd41f580f60cec3e78a03034720341ab81b30c0e0fd422783871dea15745d88f4282cf20340d98a6882af1bec60940ff88aa0a7454e40e18b5a06cc0708d3081fb244c54e407b81c601ec2cb89cb0bf2038c03d85930b2e272c0d980fd1a621f3c4ea8f1301fe275486387d8827306cc1ab8605078a18042ae800d1dea419a07fc7d1139903f6071807b0b2e272c3e7835701c206cc4ea85f90c5227244898e59153903862b18969013f1804396407b81c601ec3e789d480f703843e8807b01c6273404f8bab0fb2274c6828018813f03dc4e680fd0bb6027a03dc0e3139a03dc4e780fd0c1a275c5ce8b0b13a601ec0178025139a18344eb8b9d13a623ac3ee87d9051e1bec00c90071b9205ac4e18391108d03f601288eb01fd038601280e30fa2273407089c111d60d5c07e87cf062a27540eb80a30a5e04e430689d702ae273c770863b0cc2386c331801908ea2c2c3798743186e1d8a0abc0e3138203843e8835701fa1f3c4ea8315027218344eb852f0146075c4e681571cfa27443798c590e861df4546800d0482346a0abc0e30d2212945964139804a038c4e688eb01ee03fe4e48f13175607fa07ec7d101c6038406080d1019a1f3c4ea80fd1c76272207ec0e30f9e17e44ea89cd1396176c5d589d30fb2006437d8fdd04d207d400683d5188a3c6a070c0e3076627541c387dd0bb63c4c04fc5f9139501ee2e285db139600d60d98f488067006460940318d622dca017c13912a6055c03d892f02ce24ac017893f068609644a58933006224dc10b87d106963c5c604894f01e600d44a184a51e0e2cec30088a90f1500c60ab8963005e24fc0198031013d00be07081671256167403d892f02ae258c09c8953006600bc0188035128612947a08937067a0c9419180fd01fe24ec49983c10182063c1cf8355062a092422541678272254c03d892f0afe250c07080358b3600bc01a841c80f701ec35680e081432fd404dc8a91e1501ee0ab896300f60cec1a28937125639ec499407b926600940b38937005e00cc11b81d704720a1409c895300f600c446b84171276028449f83490f9e257c04d8947153202f449580fd01fe031c0608315070e3bd43ee84f70bb620ac0d1409b82ae258c2b685d1013637e2050c15712c6105c49d802f006604e44a9803517120f244ad87f30e8619440508942882f059c49b802f006608dc0eb823902ae258c09c895300622b9422e80bd125603fc22c893f082e1fd222cc39f0692390c7738e6d07ce0c54197821d1cc203c20b3c02f006608dc11c82cf0456055c4b1813912a600c418b832506420c8c49d89330f920f041e7893f073e11644a181670b2e02f44a583571c3d059e09c8953127624fc25287d1129e0e7c46b87cf06fa257c0b380271ce61a3c34587430d7e256c5d5870b0bca2bcc3ed4459805e00d4050c59b014212da0abc9330272254c22c89430c06252c239894f0c1a251c2d286bf12b630640ab45a58272254c239894f0c0616944a54473894a357435d87830c2e2f3a22cc93308b218344a3856d08e5169662189570c1a251c3e78eb112bd15fe361857d894a16ac7ca44738b3602842c044598c1a251c2e88156814311ec050429b901a0a6a20ec6ab08e50a6e5ec829a856720047d1817484b300bc01885a319c508a61a98b2082af1f3c4af4139806600d45fb80e1926602863e8894e813f0f3c751409d8d762be204dc5b300f30da43fa4077942e37e4505407584ee09bc098812909ce01ca02ac09101261a040c240538d9639aa028c70b1495009e2f18cb4804b3f8c029805500ea01dc03c805116f2420c01386a5132e1a544c786ab12fe15f44b580251336026c4bd82f9102a03947bb83f7133e1d0c45486fb035601f204dc0251336014c02a807500ee01e40288b792106009c3528805132d0096029805500ea01dc03c805116f2420c01386ab12fe1a944cb8563004a15f44b58695131e084410a869101c2203c004897b013e1ee438f8735187e027404d866b0d11026e029805500ea01dc03c805116f2420c01386a5132e203c2be896b0d5625fc004897b004a07dc07089730afe026a04ec0e112e615fc1c38ee90139027e029805500ea01dc03c805116f2420c01386a5132e1a544c787710271027620e8976804f0acc01281f700a6015403a807700f201445bc8027210a02745b7898f003215f44b58025042a39e47f08982813b027c4cb80270142267c0ab897b11be0f0404e80250afe41841c380e1158e0df20abc99f00a6015403a807700f201445bc9083004a07dc4058afd07da2d845d38f6c8143014c02a807500ee01e40288b792106421431e802503ee03844b9857f12ee0bfc4bc87cb0ada3a7a013c09f132e15fc029805500ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20343e882370c0a18047fd87f5001a09d440f409d8f9e06cc071835701fa04e203cc0110f9e013c071860300f202743ee90131161027680989d71492286453390f3116216cc17f8369153d01e65378a1714ca33ec53940118b56013c03d80e309621f3c03c8011070e3bd41cf83b1075e13dc081864d013a00bc28887dd148e246c5298a1714ca07d42b6859705fe0a5c3e585810212191c0568cbc82070e1c081807705fe041425282ff070e14443ee8a4714a629742b6859704b237cc5dc856513421de44cc88e8820714f428887dd00ee291c5328a5d05fe040a084c7dd064227541008a64820b14445c087dd148e2974081c56d1965004603c87cf0b56013c0718357027a004418a81030922129424e84a1019a1f44082810d0212044c622861707a9044e006861910162eda084cee300e22a7440b8617021104167718491020a04240d380eb022d04260378013001a33c464780fb17020bfc0f8905b04e61be42878ff0820b163c08b81a70c32003440582f121cd040e1ab8011062a04f403887cf0b56038c081859101d6041408484150fa232a43488113099211b428c850d039e1afc14e83c1044e3c940ea86f1058605d47c941cf953a1b3c40b87fb191a05d2089c5550abe003480286ce821312047ae84c8802304f403880e31192075c0f381d1039e0c4c09e806f00f21f3c2d5804f00f6038c1ab81ef002607941c1817507ea2fe407d82ff0226163c0088f050d1d00462d58ee30d9e0424008844b007e0b3c5c0823b13a627543c489cc82272fe41fa85ab02262c9c2c88ee309222e040f8905b0f0233dc22482cc83e31f145b38c3a83df069c075811283cb004c1c186190a6e14fc21586f906e904f603c85ab03de04f40f281f1034e18641e28ca683e307942d5859103ca01e40f7813d0b56038c1ab80eb0c32329c2988105098e0c540f88357062a01e403682990526060c22583830811079603c81ef027a1f3c2d584a106ae18642c781a7031a044c227844b01a230cc40b413d8b560d5c30a81750c2e0fd411281ad00e60ba4226880b0ad2042424e858f167204f40f2810d09a21f4424641e5862a079405f41098b5616440848010844b05d41fa86150b56038c1ab844f0896202c174856900e6034408983150b1e131c0f8c7d1169607c20f7c079009e01ec12481ad00e608940d6807301c60d5c30a817505d20fd4226880b0ff615a413382e906ae06b42d581030b220a4c15081ef03ca035c0848183059a3bdc2648a8f03ee11b4540832105fe2542112c1a700f21f3c2d58357044a088c40b86190fea12841e0810305321132133c4a5059508960d3807906ae0bdc11286190b56128408182a113fd089617b86c50d7e1a4403c81a70b56013c07183570f5610e43d282250c3214dc08182930dea2f94133837d17b9099e17f8bb921e61f2a081c103062908963d286c50d7e124425083d5001a09ac1338225059909263e785ab06ae092424e84a1097e105408b811901d60344006807305d207942258455064e0fd43d58816849301e43e780e306ae03dc124817507ea113c225829d0ff60ba4780868f05971f44367424984920a741e087f5149229542cb8944853b113c3db844a8493088c40b824880f301e4866829c80f30d5c1bb83b31dea16ac3e7860f00f21054305800d01c60a74178844b07820b2c192807301a2232a192c60d1f321f443fa906880f316ac3e7860d06ee0ecc77a83250c1e013c0718357002e1f442be848d098e01e41ba84170ab214cc81044178ad2003480382f10f6211521bacee317ba2ee483443258c1a013c0718491094a1f441ea837506490ece1bb83b3053910560668ef702250ece1ab83b3073e01e603c8fe0876714f42af90cd0c1a16ac02780e306ae0ecc0898417098e124420a441780de1a9c28685170b850ece2af90cd0c1a16ac3e883d50922131c28685171fdd0dde3e7829d0766129424890cd06ee013c071860d082b1f441eac0fb1dc62ee463643b3a19a0ddc2d583b30abe133c1e2c1090b210ece0d685ab06ae3bd42fb807307660c540f2859102121a9c77b8c9909990ece2d58103820616421bbc1a7064a3f841cf80e306ae0fa4678837d04ce09d41388e39119604dc0868f5e864b0e7c24e84a1001a0fa4678837d04e204da14ecfe10c1a1f3c40b804f06ae0c9414e860d0446404c21490f6864b1f3c40b822306ae1294809829d873e12f2134c80b0c1a0d5c1cf8adb07da09a4624844d034e0bdc00a8013019a232a148c2b9052109a61cf8d4e84b31f2c3ee90be805b00b43ec4239805e05cc6018b8a846f292453981a394e2050e74b8a5e81670dc41bb8143016501e61f4837d0572112a027c2370bf227dc01282370f9e280c02787dd0ada23cc20981a30b6216cc50280790ad5013e3e78a03009e17e411bc9f90f9e280c07189c1082634dc11b8a0121da2d3211bc02513f2165c47980f70f2207fc4fb860d140a2d343ee8d250fa227ec38a832483eb15b45ba407b8b5601ec19d81f501c60d5c11c8259053a27dc11b87cf067627e4501826916990c96012802f051e1e4447984b113f6325c68289fd1f8e1054726893084d31bec3e88c9704d20c4c05181130de603ac5434269906e199c134860f1b3d08de50087cf140634dc11b429d80f60cec0fa89f90766280414e83248767) (ReplayFast.packedGroup 6 0x278419b89030fba0e1c126847b145a038c4d7833d13ee22fc7888a411492318458589270f6215542bdc1490c4d09362c08589018234842bd417b82f60932319cb0b0aa9138617c8be2879b0f3411244978c0e206a246cb2906020c72231cefd0021115e0a68408888b2d3451e4441837e1b4a171c80321ca05d20dac903051a079442b813d117204e4457865d0cb619343ea8bb50caa1c0452289e103ae12dc161822b0b0216143e585c50bb606ec06080b11136089c07b88f908ae012c51685a70ac6341452084630922125c7b9848d00de06d46988ff305c62a1c31942e38882111418a41b5943a06d440482e288c7118c580852909c1191e3238236917b1a5451f48b1866e0d0419c89c902ee27da32bc59b0b3a28b400889ae877f11d432b83090f95068638586a50aee075c481859b077e1f6c23d8ac9168e0e1c1458581029e0304320863f13c212dc00d83150342030c50e8357135d226e2c2814f0191043e1ad80cb021d223684c827a90f30cac643487383c61af46f3486b8ed21ef21f1c9271a4a0f8a42fc275001908e6493823882ff0be4226831b1cd605fc45443e581060f9212fc7cb060e097a424c5cb172d099e601861f0fb21f74133850306e9211e43187e6908b2fac0ba48418ee21ae466b4839934627123efc20507960c720b7c3cd02de1082292c7d113c10ade2ad8561102a3ebc77a831b02fe06c404391088507169c41c426583e20c0c42e80de83430d042ed87d50a221acc16e8abd056e1f7c141841f04ca10943eb813d170e2f8443588b90a4a15340d08e4d10810a0e1a082dd0fbe1f5428882830fe221023efc39520610a0e3598341056e0b7455e828307a622c43ea86030a210ade38887de85070adc42281ef050604e2422c7d50a221d4c420c6031161068616e86b30342210415a883c90831e4c29287db03de0e4c09c483d868a344a41dc1b3069a0e7c1f3844f102a235241cc4a50d7e2ddc12780f10b2120de5dc8a0a905b1e040ba482b89aa173e2e785b090530d6c62f4825869215842ad8ea518fd177e34a8e871c6e2aba10cc5df0431208675d8b0b03dd02b6056831e903f01c4550481d8de638943df48058c0200323fdc47b0d5e31ba1e2c023003e161a084c3c502111f9e057814102451b862e38b8484bf1f2c37086e3060a136c26a825f0b4104c6098837e8f6f3aec0b982248f6b294c2888be68f171e2c53747b195de07bc3da47a787de3d1c752877b0fcd1e962a68061117914ee29d8331031a021a3c5ca530a222e5a3c1c2c121bd1d966d6844e8ec705640c14155944e0ce450041118222055405f47619dae29322ddc1d51115128e2518559099d0b8e1718ebb149113de3288a4085c72e8452489030fe205cc0f789e10b76017c17184f70e6916ee48185bb0e6b1f4451f472d8942003237ac0371b151ad67cf855b0ac21ad400646a98ea608922ccc59908f61aa236fca6100d11b4e0f8887b040d06a60d48e7102210cfe47a8ae28203067419f86d31e2a040236dc0f11cc51a2e34584de8d9f1bf451046a78ef61be2345c8770449021620180848cdb07bc6d0466b963222a46e3800c8cd31ac43d9862316e1199e47f89ee8c5310a42128389084d188e0ca84288c33397467845f794be3db453345d58e121c1c09c41258336065409281388b77135c5d0813884db09b403945a5846e07c225fc5b30b622ee425f45a1844e04e22c6c1ef027100960128ae68afb00942ea4573804a32822b5c025197100be012802f0f4d15a601780250ec107fe01281fe8abb00bc012889a88ff00bc012847e828f00bc012814687c700bc01283e28aab009401788468a6f00bc0128a928a67009436d4531805e00947b2422d804a08b21c4c02f071114b601780251189145e012852c8a1b00bc59544f7805e00943b244cd805e009478e44c7805e00946ee44bf804a15aa25bc02510e511ce012866c88b300948744449804a20ea215c02519d510a60178025190510760178b6a882f00940178ea88813009470943f5805e009446c43d5805e009473b43c5805e009466043b3805e37a21d8c02f004a38ba1d7c02f004a2a121bbc025005e36aa1bac0251dbd0da60128edc864f00bc0128d4c8133009404c4325804a00bc60f4313805e15ca184c02f1735006e017802500350ba60128d88824300bc0128120859b00bc01285a0859700bc69d42c3805e33e2150c02519f90a760178878853300940178d26852700940178cc484e700bc0128d42833f00bc0cf426b805e327a133c02f197d096601780251975092e0178828849300bc4104237805e2092113c02f103908960178025150507c60178025109107be012802f1089079e01780251059020e017802501050796012882a83ab00944204061804a01820e7c025107904f60128a948273009441c4113939e2e744e9410d9bc61f62084c02f061104164e38ce51399040e2cd8a3081fb39f407e4005800a1f6207eca5d217e2a9c331409da01e299a03dc6cb098d01e6361890880ef1f64125870b0ffd00460088603009f004403c860506ae03843e7804f00f602741c3839f0bf212942c68237175a01da04ec01100f217e43e784a50c0a0d5c07086010b1a003411b807906ae038c00881b3094a1fc43a1868f191a3d4c36f4079802217e400887cf06ae038403c839f013a)) (q (ReplayFast.packedGroup 6 0x165c356804503b606d2022cd2b0c42011420d823a896730741bf837d188a01d43bf86f08833200c422426b8d7219aa059c26b0ad61892035c06b01650f7e2bf8a2c8787085c6128ea51d3100b601689e0875f20040ba82c51c2d0e5e33d867f0c8a1262168c28905bd0ade0b983e281b303641d7424387be2bda110c28f112630041cb402d8f9e291c0168a450e6a02341e1402d8442290416889f7005a290c2448a49186e2c2c1218a0b073e0adc6228a86856f122452487cf05a227dc61b822114822c2c1218a0b083200b452184131416291c0468a3d12061f4451f85111c5a2d343ee86fb06ea1bc409f84e509da0ada20cc39f005a290c0d08c1d1c222a3c13a8075130a04a44884243844229043e78a47011a28f44818d3d0b0908860168a43083229143b482211ba6202c44e8eff130908860168a4305a227dc3e78a4714922ee45058419148a023411086fb088908866828769045e1bcc378827702da0884121868e88331f3c0468a470a222eac39a42d185a2363452487cf148e104c04684191db612ca168c7cf148e0c5c0168413011a28f4481861114920b441f9845d158626bc50585a31a7a25c40ba82a70a221432308c7cf148e29040468a3d1616240c5618a0b1a7a382c2c2c2ef0e69122640581750eee370a222c5110fb100b636b87cf011a291c0dd87d100590f0e385844485df019c2aa415982b2004a126c0191d2905de1e18488811b09340bb808d143a027c3018a4905de291456a8b7f1416240452145398c5e1eea244c2ff071a2fbc651837103ee1222177c2ef13c1141634084238ec60e12177c24d013e180c524808d0fea255460d860105de0cd419782c106161a02177c24d013e180c524808d0fe21fd44aa8c1b02ee163c3088a430eae35a452042bb9fd6087c46d424d8c0609320bbcb1702ed0ade7d98538848f0be4582408b8de201d613a826f00ea00342728ebf0115023604689e084671454177420d902623d444f844d03622a220d0c3e90e81023604681778c062922046c1a1148a205429282b713ee209404682f904663e7c3e086550d8213dc7e28a41078206c455c88fd1485023639a8525056e27dc04681a10c3608345168177083226bc4e4890308f6108c5f88585029e23e406188b711720ecc09e8b47051a198a046c2bb0342291417c8247011a29043e888bc89ef0be41aa844c85772724356873484670d5411942b7962e068452288150a4a104c48182bb09ee195456989af106e0d8c35085410ac628b402682b7139236e428286fb0d6a18c417345058fb21f6c282815108120a2c32b46a18a4a0aec0d08a450caa2b4c41b8363135e205420987c11f3e1bec3ec87db0e6a054448186a10516178c20446a182a2240c55786651482141435f86c1081228b44e48657850e2bd232ac3871dea1f6c2b086fb1f3d15e638a813c89ef068452282f1013d0aee0d08a45048e0be44e486b70d4213dc51642478d22068452288150f8230bc6078ef5145a2b4c35b804d056e27220d0c60314922b943018a490a4a091c2bc8791057628b43e881a08af315e45618a0a8af314943018a490af2290432a87f4848f1e443e882468cab0d2448183c107ba411c56c84730a3e41f22bcc603173a2922292c7cf148d0aee52282bb173a290215dc5a7057600442528a8f132a164215dc83713ed08363f78525148215e415d820c8af3180475242bb904a1fbc2928a4106920cb456c8ac318fe03cc038899905762eec52142bb80de2a1c3908f611f3e139415d800c8a4b0d242d38283094a164404f87a7208d12ce3ea8903147a1444133442388462b941f98a4888471adc1a4832d15b207dc06b8bc91cde075c060857916a20c5220cc0ed08ba2c0c126c3c10fea29220bbc597084628f2012c24d13c20cdc0bb89f706720cf419d8a1d135e27240088657036628b420c8a451f8a1f4477a8a3f0ac22c243558025149110660bb89f7067a26bc4f08339143a004451686b10a4a06860d08a3e82ef09344f08419084605dc39a44739b3207bc23944238b3616745168463135d05de20c8177141609344f08423068a27242598a45102a0be44128bd91492009434886950f820234520402593920be4126881502ee282c4f08337120608cc7bb87c10f7e28b436086fb17e2009452042338e8608ca259c9c90c9a240c3c886a50e162eac2f185e512e200942bb8a410f86302425b83f10966348c03c8a2c8847106412689e11dfa26ba20cc24d13c228741a188b1135d05de4f0873513c2093420c8363066e240c0bb89af06860cf450e89f7073e0f9c0058a410846291440a8b24884718ec34a8e530e162eac3c487db0bca0a2c204417793c2093420c817713ee0ce432a8a1d145a06cc1cf86ab1f8a29140d0c70b0342348a0bbc9e1049a106419b8176883327241a28341067626bc50e883b13ed093619b841913920d141a0833b135e28744fb8e430a4a28fc4f0841913920d1419d89f7066e1f542888a3d0b2e1ab4211824d08f628b43ec865308ea1c5400c87171d5a29144d78903141634f409c841d037a3414486441993c21cd44f0833708321a443558695145a290432a89f7181221e478b465586720cf450e80e3135d106651e85970faa144432a87dd0832188232ac7d50a2228743ec870b148a1c5438b8a3d0b2e3b2c52187d50a22) (q (ReplayFast.packedGroup 6 0x14ce6568a7713ba0d0c4d286dd1da50d4e04f821306a514ae2958603204914ae4f489ed13ce29dc2958bbb13dd14ae0ac839c86a703b41a9833085531a6c33d41c5838a0aa2288ce5f14dd111677b8a96887f3bdc2c243f5865a0d241a7820a86f311b476b433383c24032170c99d07de0cca14ac0f31625060e0c189ec8377137c2db4125824a0de430186150c2e0034638811b0b41060e2e589e282ef080c6108bf70a561d9a092c7910376180c1bc8295030604940bb822b0826183401283f5085e1a544348511087e111438b8a0d21a627e42be838d05fe0ce4445841f0fbe0b82288c60303760de414a8413030604940bb860d004a0fd4217863b142e2ad450144458c0606ec1bc82950826060c3c8860d004a0fd4217869510d2172c56f90d7171a14ca217ca4d14ca172c7c243f594ba283c4b08ade82ef104c30680250a2210bc5298a5d0ada165c5c28a3902ba390431041258ed605d40928901052a0de430183f502ee294c56f8a0c82ef04943c8860d004a1dac0dd860306f20a540c1817502ee0fd4222845d0a0b2e344dd8adf135111164f68adf13b50fd630183790c1a14420bbc2a70826357c1fa85cb14f228340bb89f887eb2b7c3ec83f511ee28345078a11138627c438b820117ee3db4295855c87eb2b7c3ec8fe511ee28345078a11138627c43ee87170e2a12c41008395027a2fdc7b6852b07e904960ba81251f45060e0928183047b08bc0ba4183824a1dac379818304790e7630680251e5a2b144f1423d86f2180c14a81bb073a08f4306842f8a222b7c07d423d8c1a009452e87b5147104963068723085e04946aa87ab047a37044cc8aa8824b10bc37d83790c060a540dd8445024913d62508085066911163068025088a10fc50b856d061511163e986090ffa1172092c42f0df60de430182950c1a009427a8445024a26ea27ac43f14a5111621786fb0c060a543068025087f3a546098a0c885f1bec1bc86030c1a1114422872106f227b472e81750ffa30b214ac29506f31c7c401876b05650a561bc84890376288414a860d145219243ec860d004a0d8c514864911f61c5438b85970fba108e204814d1c750de63018489143d0a562448294861729945018fb914b90a560dd86030c1a287c5108a29140e192474287c30b2e16046ef8583004e37d423a838f099906ee30181ba84e32adc29941bb8ed61c7437884d30566200c30680250a2215b42d8415982ea183418583fd012a1414160827104ba06ec03682951f42009472b860310362b0c4f689eb02b21f642e58aa4852b0c2c036860d03260de428880ed05290de603687d2861705d403683fd065e0cd4160837d06161f4a14acac3146a31d20ddc091012a0ff43068bd11da20b14282415997ca1b8c4f4406d82b237441fe806d066a060e160817482b30ff4036833502b2074c1608379052905660ac806d07fa0e140c3861507fa0cbc768843f1d9905667f38193070e1834786406d87fa1834036842306f901b60ac83fd0c1a01b404a82c505820ae45e888e103060dfc21781bb032603c43e8858f01da31a41b084f50d8e11ac2418671214d06ee30683fd02b201b41628bd10582060c1bf842f1d99060e30683fd02b201b404a8fe7004a40b40c1806f09ea180c2c780ed08d606ec76d846d1afd01b614a827b00da060a0acc3fd0c1a0564138817482b33dc40ac45a18c1a00942888dba82b30df40ac83848117022c3794585819602fa24bc497100115ae24b80688a4b0d0c4de44d58b3a16042c180c7098d042605a84db09aa0422276c5c7172d13963b284528837183401243df8336188a0e8c1d121b50c8e2e38a1e82fb05f40db431f9826278a11dcb0b0f6d037e26d84d50b4102363a5906c805b3a0c0e7402593c200b450e808d147a00944d7819d0686168c06f89031d7608ec1e887cf148e2bc45c8825983de300c6b5813884771fd406f41f996822e7a0dec1bd10a202b4064814d1c6902b605880ac837b212c0f78d7b056a0c8a0dac5970b06154c2b88258804b02343e88a3f0f9e291c28880250fb9037e4f080df0e6905be22e86150109037e4f087cf011a28f40168a1d01be26bc092c5111719037e0468a3d13c206d406f87e10a49037e4f08125011a28f42cb80df0f8a1f1c6f987cf0a21049638a852481bf29240da808d147a00b450e81bd047613942b785710f9203dc4f0890302de10847438195024a073c1b9885d1416037c18f89f707fa11720b7c0f7005a287448183c108ba27dc0b7841b039e217411b80df0642080c0fc81bf148227245bd83de89cb023451e8597005a322c50e423b837a023451e802d143a165c0da80f713c229244818cb70f9608ec4fb8e1b0602106c64582ae88371c5c29242af839e131c42a889a8477023451e8597196e00b450e89031b1a290406a845d03ee0f040428f6d0842107c743851f032a066c157858c837b00b450e89e114920ce41a089f7139203541098f4e836b2784292802581ee023451e8597005a287448181bb07260e543ec8715039e215401285810f1a1622012c9e101ee2eac0468a3d005a28743ec802513920d641c98903072a1c5409c8a450b2e11b423d8475145a188402486cb031e06d40de85ab220e10520dac7d90e2a0b0c6fa84cd0b0500960168a1d0726240c1ca8715039e20cc012808d147a) (ReplayFast.packedGroup 6 0x2b4036806913ba106c3e689e913d6279485d90550b8e02343e3866103862d8c47780c50162154a062c59708ea3b042d240ad8f9201a44ee801d11de106c09289e903ea165c2e380b11d8202b45c685b10b66322c30f80c909b61504428861710c2089c4f287c3024502b620d806913ba186c09289e90f8e27b4609839d0e0e1c240ac827f13b101b63e4841b015a27ac09289e909b201b2056c0c5015a279430d841b0f9a060a062c0ad13ca106c3e4801d172e16c44ef84d90d76310c4f440ad8a8a106c3e487c700d2277435280ad15221e845f0879b03860b6c29485b11f76078a056c41b0c9a1e443e4801d0df641cc09684d300db171c2d8401d823e03743e480b713c601b409289eb003a279403489dd040602b43ea86d713ce1a5481388ef0836097c06d8a91018a197c3d084ff03aa10942138b5f06ca02642e6814d0aa5075627f81950c3a08942d888770fd5036e12f80dd016e278c036812513d600744f2806913ba080c05687d513ce1a5481388ef08361c343878263033604f40ea8897032a066c3e48225028e036c3cf839b0c3a3a2a131c06d0df6037403489dd0406109421383c106ca0e1c25989da84bf037405b89e300da04944f5801d13ca01a44ee89e70d2a409c477841b04be1c343cc83df016e278c2cb862484bf0b7416a82db13c62a4432f81c303be21bc0f781950b2e430431081e38b9a008208fc0b713c601b409289eb0836165c56040dd803a409c06e40b780da007405690271a2e02dc6a580dd8f9615b420d40b780da41ac30340ad803a2794036812513d627b474b841a80db00744f2806913ba106c10180ad016e27b4036801903c502de20d856d13ce007410189e908362aec03489dd015a200c05b884513b502de1b182e31a9502b64f489e713ca1a5481388ef13d632248398f6d152206fc062805916b62aac3218b8703be136c437884d10b207bc113820704c6047c1e38575060602b406e80b6840701a429940df8b8e3992036c9e91ed627b200ec01d0f9a01a44f68f2d1bf2106a00ec9e7003a04944f4806913ba23bc20d841913da14ac036825f13b21c240c989e3030605e43ee839508b2037c3e483130406391c18e40df8c962aec18180df0d1909fe2e8856d13c605e40fa8e1b0c9616045d0851a84bf00744f6841b03c71f640c98182839717442b68ea0803b007401fc60313c5007603489dd13d629ec4f388ef0836186c01f89df003a1d0c64482a704bd00762a5859f0f3e007424a81ca803b152c1448dd50b3e12e425a8549003a1eca0e5c54b0c4a33741ef403f839629ec03489dd13d6078c13f804b137e00fc29989e7171207dc10089d901da13d42c841e38396078c13fc049134a01a44ee8bfd0835072e20d806913ba072c2d58bfd1349098660e813083c701a44ee89eb137e0b7430d8593083623bc3f785ab04c2095c4d283610a8a0c5c6a9893d1d820f041c4838713b60f944708c231ca9072e20d81e30c36072c4f58a7b13ce106c1308541099212445d489e904fe0a9e37d831f1d6909fe03487cd103620b41594261937e01a44ee89eb14f62f846ea86fb0e86322412fc2b30f9a206a0e5c06913ba106c36484d10a82165c2e386270396208a0f1c46d0ada165c5ab41cb8d92186c6e28d731322134424e806f20c619d40f18ef703ea03047194069891201a20bcc59713c501a630189e30b2e106c30189eb00d2060c4f1888313da304c38887dd051e1bec7e4841311de300c1ba813902f207bc153817482f3106c0b5811f0efe359a084ce05011232aa034c7cd00d2201c084862b075e352a084c807021218244f44109900e0fcc400853f0e860c5c3e487c713ca1e4485d88ef08361bf43718b5b0cc209740e5827f09b2136c0848e170b66276c183825f06da098411b814b03e205e40b580d70c6101a620d862b0d6e201c20d8069204e2ab2315c6150c551ade6088aac880b1afc2024699843a1012172c79d0a061e7a163c0d5058e117202dcb2305c9016602d805883f71a640fd40fd8dae03f2350c34912811a363e485b08beb178466f417f8d8205fa2e1c56d165d022e054808a8b5f16bc2fa40138b5e004a00ac5af002913ce2d784f2804b170c01241338266009209bc137004913ae27580248bdf17bc01245bf8b7e00922e0c5c1004904ae09580248b7b16f4012412f825e009209ac135004917b62f680248c1f183c01245ff8bfe00922fdc5fb004917e62fc80248bd717ac01245e98bd200922f3c5e7004913be27780248c17182c01244f189e20092274c4e90049005e00b84ab165915a63c88a748a37007c2b445138ba23ec2116c5130a35016602c822c83f7000c0fd40fd8c9a03f2073c35901cd05fe1aa817e8d0316bc3c5467b8ba23692338c7d520f5105e74084168caf16bc3da4655902a3172050c6bf0141159e03785668c9316747b34631810a3b42317cc9318d9188e2b6882a8a131adc41e4241869a243202ac24100a9131e3658508876b204c1da41638d86058a25bc023098d008601084b687df0fbc599461790062102251c6bf0945082636182088c231b0c80a40e590160392306c3491b0508a61148fbc8013204c00445b78ee6209a2d1c6c92045163e1aa8d80847f1aec11f45858b8e2f9a13bc2830d1901d613b8074834b04940d24483890637122bec8a902a5)))) (q (q (ReplayFast.packedGroup 6 0x1a4434f869513be279402483890b4607a487d87bd035a157c03942d193b200fc4f789e705a227a4815836585562b82168ccab13b200fc4f78109070e0cdc7028a7705f22f8c4f1879101ee104c36b82d102f208fc4f68b0b186e090c0cfc1e7118e07bc2ed8b4d051e088438c8d3d033e2d02168ccab13b200fc4f78109070e0cdc7028a7705f22f8c4f188ef0826165c11f89ed1c5a176c5a68c61161630dc38b81ef02720e4411042ab86321fca11ac6f1212e13a4039420d951a276a045c135150e022a084c23513da04244f58cab007e27bc70282d1041a278c1db8743119a15fc119c68509221f342ca420d93b208d44f6803f13de381453b83370366204c1558a77046a27b44098e0503660424655803f066e1d0c43e820d0be208cc21e42d193b208d44f68cab007e27bc0848e0514ee0cdc15189e30366204c2d482ab0e8621f4106807104660d92155c7f3151a0f044ed83a5089d0a8e4ec89eb195600fc4f78e9d0d22381407b822b14ee104c2cb8e07186e07c40418833114e222c02182ab13ce23343f982a306320e5a155c69119561af436189e5161a277a151c54b05a21a72139c8130bd21fb211ac7dd0ba2377c11a41099956381453b833705f204245f189e3047e377c4f6423f8dba388a084c9d9007e27bc53b810913da0e945dc89da821304246ef89e284331fc45c1861e821300fc4f78a7715ca0422018ce05195629dc19b86fb00620be405c89ed0432278c60b8be2843332ac53b8e05006202e44f681638df62d32087c65f0cca1904145802081730be439b881104e5018e0d685ef00c500c6655803f006215fc7254063825e1bb40b480cb09e20092018c33714ee23bc05c80f7007e27bc4f2816313c627ac4ef810f0df600c443e806301661fd20b1c10f195629dc0d98813054616a40b1420d8dba08320b1c5f310260d942b3851500e5043e4ef89d911de32ac01f89ef017227ac4f286fb045629dc20989ed021e2eac2f283de821f277c4f58cab007e27bc3aa89ed11de02e485d89e50df608ac53b84130fb21f6c0a8810f0f421bec4ec803f13da02e43ed87d914ee279485d81630516348a0b1c50102a227bc477841317721022087c2870892016c5b68479110e19041558664817332ac01f89ef076e058c38e88cd13d61c9453b8e050e4e06b410c86fb066e02e408783e513bd043e35e80490b5a44144399063001a08fc738810e87cb0e742d489e2817332ac01f8a771c0a06b44f7833701722b941f240b98092314463388730172127c24143e593da32ac01f8a771c0a06b44f5833713be0e744f187db1cf20e1c22585ff05da00320b1ca771956276410c8e05007e0edc43e89ef1cea1cbc4f68731027e058c4f4875f0eba0cf420983e5001a05ac0cf86dd13be166c53b8109193a278a1f2ccab007e0edc4f78e750e8642921dbc03f0fe227ba1cdc0eb1be1086601f821885470bcc1518fa4843308641f286fb14ee0cdc70289eb080606b41cd89df073a1c9443e8030873b152c358861b13da205c3d082cf1b990e6e1f286fb07361c945a689ec8737381453b8403195606b410c89eb13de1bec39e83b707360b3c1ce857f13cd100e10c89eb13de1c9c81d43e593c61f344f686fb1cf217ea1efc6b10fb6383c3ce8e9d050e1122139c3b71051086637d8cab0d8e1cbc398871d007e08646558a7705f219544f1421993de27a409f8cab0d8e29dc17c809513b2104c702833d13da2c640f489df0b3e23bc4f38e750d3e08643ed908f0eb630dc140827282e32a6c006414b8b52093a059c3c10a96167c3558413172e1ecc0c7814b02e2112c16787a10f3e1c3c386875501650f562e58238875f13bc378439d8d3637921cdc337195629dc70280490d9243ec2bf81e88713248436582f9059207a43b9816286cb204c2f98638865b04bc012431fa08e0c7a190c335043e027a18fd07d065d0c7600688a91ad10c4e714841c85c71abc5e342d58bce17ac03942b3835622a2123c815048d0a9e17882c50f7d09fe2b18bc084c72cb45e780f30c19089e0068b352132089a00bc0170c1e19aa087c1ad021d097e1ea8ab8844f04dc1c241d18a9e187a009c0150026033202ac09103a20152101c3a5024616f41bf41e381da3fac08f41d595360fe410f81cb86c20cb20c1cebb07621fca096c13506fd048e4088e1c823f183c305800c81bb177475e40db9f360092062c19b032a1632042cd8d010a00fc062817481af030c25b40c58f9e100c7878091012a1bec7d087810c123fc4301881b1bc225f2056ca270d9e2892042c03f024a00641718489145204940ac841b0c2a021422e860314a6171c282408d9bf615aa036c779039500fe01f801d803a02344ef80690a6601b42528d8d13b2095c59380d701d60c847828b14811b023437d841b015a27a42cf806913ba00744778c1313da337406289eb10061b7456e40c58b3e152c67680c4811b023406d841b0b3e01a44ee88ef0c3e18842a0819d01ba07fc4f640dd803a02344f5880315ba1f940ba40db8b8e106a062c6690e9200c2056c12513d60236276841a80db106c05689eb00da27b4046884913bd0236034861b015a27ac20d806d030627b45d589e51036007435d86df1f9101b600e806d0ef202344ef8d551886129436189a11b1a1e0c86a408d8f9a27942c2841a80db) (ReplayFast.packedGroup 6 0x5ac0c889bd08ba0b1c2064191878e16740c8843d0bbe1094210879505ba0e2c0108aae886310c421c441d80ba07f450c8a5f05ae06fc50282ff17de07dc23c8a670c76107223ccd1508631df404f442785fe10763e5856d0bf107f602e82d718e61fc43a18439028f1f3c46641418e9e15b40a3841d0492174c23a85b30282161a02ecd6d0bf20b5c0c590ef0962186c0fe84310a8e0c5c4348f591c0e3aec0f788b703e221ec258861b084e1f3c2b689e70c760174605443188f227ec2188a5688f321a47ac8e071d7607bc45b81f110f6109c3f983cf1fb618ec605856d00bb107402e87ca884f1d343c341fd837e0b5c3e781fd08721d0c5df8426887312946b4809e83fb0b5c0df82c50f9e1294877818b0bf23d647038ebb03de22dc258861b08721d0c0fe44398d1e1e0c3798ec90df21bec09f84d303da10e42b685ce8317169c3488a75094a062a22cc4251156108220ec1ef083a017c22243e5862604e202ec20700ba0f92172c2e508b1107611281ef027a145c23e8bde870b13a428e4207838e081a127c5fb001906fe16b8385015b02b450c824f1456297c5388a6d09623e9c0df873b08da150462a8f2b0d86275a127ca7114da28ac258861b0e8616d43a4824f13ae297c53886a514da18f437e891f1f4e2a4423a847d03b610745f0424f894a093a20ec54d057b107445b424f992a027a056c4950b4e02b43488a751b661a9412784a5196228542c880f11b5102b615e8d1d144a289c0568a070962186c6328d9907ba11e215ec4b10c3612ac24182bd1425120e37e8747090512ae15e8a14892b288468f8bc2870b0e146b641bf94ce29c42da8a6d14be18f437e86a515223e9c2fb81bf00b23cac33c869303be223c6e5438585ae1f3c1c28ffa89071fcc7ac83d308f31e6c5b18aef08fa19b21c2c2c520e627ac4f48747180d0b1625285a719621b0c302809f049e164464a902d01e20b146bb8384888b22dc22242d785ae35b204cce0901310b5e16b846f8f9e277216bc7cd05ae1fc2213c77d0ef60c7c006874506c203cc5a942d78fea0f2407d90e121de1fd41e083d3079e1d0c3a6875302120b5c2378b4885af24644fd8a57084e12ac25687cf01e20c7c3a282d688df166c43b886307a20f4c0f783c90dae11ec2fc856d156e10f4696814f0fce145c2dc8d0b168d10a60f784290a2e1e7222cc7a50f3d111628b8438887b15b423e886c8873153421487a0886b1f3c018442794ae358c75b868e8833107409c44038ba63af21f2c54d1ba90f865108a5914be296c74889fa87bf299c1e6cfdb0fe90cd62e48d2885af0b5c19a43998732287a1e5ca1f109e27e21dbc4e70de10e76274808b00490e6e4ee834313490e6652a83c914190e260e1802085a31c14168436d88421fd479d89bc86cb0c1c1b686e709b613642d243318a6a1a9a18cc69514bd0b7e52a8a1f1a7e2c3c4fc42d183ba198215ecad51a3a1fc212ac761149507863668ac704a906260f0818884a328ac1a089d68313083c6b0833104a2062415e840c859f0f2c1e642ab894a169c3ba86bf0ac6338464a8c8d099e111402542a983ea294a152c6e50dc61d7426e425384a2094c365804c85471ebc3d5844c825b0e7c096416d82da1bc211fc4f10de108ce0d3839a821728cc0854187958e2372007c26109d23b140128187001d042e1378fd7034216fc08541eb874a04b6098822f0ef60684096800c83d308bc04f4131845e02a437884ef09e213a40d0800d1dd604c2084c7550d5102ae74e8c370d521fc2018c1e913b602ac6558a7702120fac0d084ad00621b04040c8a90d0900c611f81e913b629dc08481a103d6277c11989e30b3e00fc4f7808113da02ac0188e0501ee104c19b89eb073a0f5437f82618ef60eba11fc1e913b629dc08481a1015607ac4ef823313c6167c6558031031e10e421a823f162227aa11fc6c118b504260f589df0466278c2cf8cab007e02040558109070e00c47028a77066e08fc226844b179a205c0c788a90d821ef42a08624847f07ac4ef823313c6167c655803f010227b4084838714ee0cdc16782f913d6205c358854b089e1e840c787d70c4d08ce08483871956381453b833709c2381453b81e913b632ac04089ed015604241c3803113d616a4106870b0dfe279411786010d7a0684006824f04c1083673c85f883d732ac055857f1c0907a64ec803f177227ba040ccab1c0a02ac2bf89d914ee32ac702803102120e1c0f489e30b2e07ac4f5803f13de1f54055867701ee08ac20989df0d62152c0408743054608ca040ca8d05121e7c1cc8893112e225445188351112010c16f84bb0972020423741eb995629dc0848387066e08fa0f4c8131f4a1fb417985f28157276401f89ef13ce07a44f588cd015627941558c0a815727643e689ed14ee07ac0558073027e00fc4f781e913d6233453d89e7021223bc2098e0f19f60dd474d84088157276401f89ef03d2233453d89e701560d944f440ab93b200fc4f781e913d6233453d89e702120e1c4778c2119f6090c3f989db07820c641f08c1d055219fc58581f10c8a124411b80ab090a139c23541eb9956276401f89ef03d223340848387006229dc17981eb054a0b444f4826f04190b464ec803f13de07a44668a7b06ca279a0f4c9e702120e1c0188e05195629dc19b82f905a2)) (q (ReplayFast.packedGroup 6 0x1f3c4f583230f9e27640c58109055a042c0318ecf0e5607ac02c406380b20e94031410b86c602ae2cb80aa82130424085818b0f9e1312055c5c7186e0aec05541098f9e0422094c56d0b8e389a084c9eb207605ac0c586d706c61f3c084406b99f625e466482ff07b201aa085c7cf207a04a408590130fe21d0c5aa41298dae062c02c8363074a042409483c682133b6c4f185c7124e07240df87f110c60422085c7cf02163de20f0ca0f168e28220c3ca8b04a9042e3e7818b075a01341938059074a042c09487ed03d6078421984370342061c51941e18d9a01641d28c1d1dde38540f99065088e0782094c10b00b21f8c39583d702520cb4277800c82d701641d2816b0e560f1e3d6811e821701642f785ed0e5601cc137810a875b278c4f584ed13bd0a5e14e865e83170a5c0c580590b3a26f42cd8a3b08c627ba1cdc59b146d0a5e14b805910260e6c1d681b306a218047528ff71b5e3d121d6c18b0f9e0eb21dbc0bd075b16744d2439b80b20e5e1f7809e865335144df4297872e0a5a193c0fb17722762190c059102606847778e150be60c9a0c5c7cd0f9e27bc0c58320864f04a442f43218f9e3b520c5c7cf13ca0c9c0c580590f9e0e5c60a83c308621b546a38321092226944df802b13bd0c861948b9306410e5e02c87cf13b21b745dc89db1c2a09d404f418b831642ba193c2971ad90c8e3e7903a852f1f3c81d90ee84770fbc006412980b20e941f587ed06fe04a439541bb8f8e342432f4179852e191c3e5405980b21f3c01f41538ada160423a8583156e10f43e582ff05a2219445987e70375035e0fb8d1480bf037406b40598f9e01640bc87cf00be27ba03fc5c70391017e0a9805900be01fc3e786d70f22278c11d8323039108ee36b879115aa08ea0e4c56d124e0c9c0e485810b6205cc585845b0d1508ee2e3856d124e08ec193436f86de0ce4054438b8dde0f2c2b683250b8e249c19341918dde0f2c19283de80ff11bc6b6805f02a606441c5807e853307bc4288597126a1a5431d829902723fd4694878c87171c7c045838b0bda0e721c5c9811dd20dfc1c183fb04de003403984ef0bde0cb21b7c59713f106460c88d6c8337066c1c5842086cb00842158ba486132ba41bf41fb83f6076c5bd42d18f92380c18441c98bb2072211dc5c704763aec15dc863037f15b40df4283910a11620a9c7cd02a509163828b5f0cc1081e163811e83ab15c42b781390036228c1618ab103f507463828b5f155d072e31e82d082a7054c6b641bf8b061f9c6dd41538396017c3c8805902e6054c50f8a2514420c8c31185970b0a187c49387b082a7072c02c87f11d762b540a98a4b14b2171c2cb856d0eba06fc2c141538396016475d805f0f22054c527856d0b8e0c9419341538fe2017c3c8847f0eba22dc31181530b8e165c2c281d0839703e40c887f507820aec08f41918fea1f3c67341479db634d41d540b196ba27ea02fc7cd08de1f3c4f280590446017c3e789e314ea051c4f5859710d23434058414780b2088c0a3805f8f9a017c237416b875a04bc062ccf1023d017e2a3805f02a6165c877805904461a943e78d0d11de02c63fb906f19160f4c1e885450851017e0a990ef00b2088c3a1819102d61f3c29989e50eaa1d4c2cb805f0e1e1c343c99071021223bc062405f8eaa1d4c3a185971a5e322c3fa83d303de02c402f866913be3d0468a8097137d06fe6dd88470f6d064602c8223109e1f3c4ec40c5818a0606150862682d71a4457d8db282a7016415640b1991604e42ec8d708153165c50f40598f9e01644f7407f8f9e2b544ed40598f9e277402c81bf016205ac03f8ad501f501fe3e789dd0f9e05040c887cf0f9a1e1c4c68ebb161607c4453871f0c26203c03f83c11dde17cc3f68ee90ac202a4771881f103a054c3a18a87030212c41cb85ad03ee072a054c98d1d762c2c0f8887b0ada08ac1e0831713ca409c3e582071eda1d0c0548905076e03c4122416b80b202c43e7816b11fd02c66b687cd0f9e02c47f441538da2207a058c1bf00b207542fc87cf13ba0a0c3c8861b0162276c1e487f30e86054a172c3dd07b61ab431e856d19860c14183836f0b7236ec27d83650db2136c2e9801b0cc107563e787f507820b940ea809e85cb18043a240b1820a15b44f289e9182226fc4ef870308fe1f2c23d859b1a5a214445b814f016223e406440e9866e0e6c6568b1f01d215f20fec5ff0e6e1fa40978cf1049d06fe3e789ef0f9e277402c81bf03fa0b5e18887f483fb1f3c4ec87cf00620f3c03fc71f101e1fcc3a190970be601fa0dfc7cf13de1f3c0df89dd13b20f3c81587f2837f01643e787cd0bf227644ee83cf0fe63aec3a186510ada06fc60887ca837f15b401887c713ca27a447789df0762166c23d8b7b0eb2053c71b813883231c7c40785e9073a23b20b5c7690e3e203c11790970be61fb47748561120a1b0440e407f8fda0e1c774841f0ac201fa02ec339140901663e6805900ba1f3c0a0c39b06a632b202ec43500b311bc16b81bf031643bc258861b00ba07f452f841d0862299c0a085f70bf207dc02c8b010c76286448f856d0f861f2c4f7830701aa26f426a85d30a5a0b746ea852305c905060fe82d7037e10742188a6700ba297c877818b096217e42b687510c76286448f861b0f861f2c4f783070282) (q (ReplayFast.packedGroup 6 0x1fd204ac0950eda1ad22a2c3e706f9150641683fe8a77304c08f452f8762314c0f742a993120fbc83e400980120aa2296c0090b5d14460048510885f002421742eb80120baa295c0091b9d0c2e004830a82b300240ac45298012168224bc009092d148e004856a8a3b002432b451b80121a0228ac009210d03f600480fc832f00240cb44c38012130a285c0090aad14160048dd68a03002476c44ff8012364a27dc0091c8113d60048e9289e700242b244f18012170a276c009154d139e0048d3689bb0024613415f8012057a26dc009217d136600490c48993002470c44c780123e0a25dc0090d2d12e600490aa896b002485644b380123e22255c009170112560049044891700247ce448380123dea23ec009205111e60048fa088df00246af446980123e3a228c0091fbd111e0049018887300247e943bb80120eea21bc0091cd110d60048dd8886700244a4442d8012246a215c00914d510a600488168843002440c441f8012280a20ec0091451106600489ec881b002440d4401801226ea1f8c00914dd0f8e0048a6487bf002452943dd801229ca1edc00914710f66004873e87af002452e43d380121ce21e5c00913a90f2638b8578840b30e410285f6818b022c06243c7801230c2041c695014a38b431d88d1010639341e9883f077316ec22c40838d2a2c2c052863301060e5444588e30fb90ed61d283ad8722376a1d2c06707472c2c71682930fe90de62b183f700f61bec1bc4327902a2a1c3dc87bb0ab60c9a1b3c8211cb604e2046c0090d8601e4200808c86b7345436a43518e2239fa191c00916fe29aa17dc6fb00321da437986f105721afc6a88d5910390ae637989590f760ae417d42bf8ed21bcc35f856306461ef415f8e24869f13c437c433f8df6006443587690a160cc66638684865b304c2e582198df6086202cc1b100b105260a48374864f0bc400643238ac61afc3dc41798ada05e2172c5d10bf105ee0bd8f328577131c76d40338836049401942a7969a272a13bc81503662cfc04f421385f20d3c1298213013d09ce20d85d1025f049451a408b825e23f4045425d8b4e158c31c8b4f013d08ce40a82f9069e09541298a870426162c7cf42038cc63b5c146838883e71b046fd809e8357043c3ed40b989e22472031c0090fa501661d18232806b0be43608b3680131f343e781f3001206ac03180590e3e204c21686dd006a32142f982f70c6e114201ac05910261fb419f843b0ac22e8a004c009137e06ac01a89e513d218f43568063017203ec02c88ef085a072c38182030df61cdc6378661027e11d40ed8418840717a402c8273067e10ec2b08b171f3d00d601a81ab807e27ba01ac03513c9042e0d0800d0356113a01ac03500b2018c40982030366042c1d281fc821700d408589e884070c5c02c806300120d7c216410b862e352c61440358216018c02c81b3001227641a883b5006a1bd2085c009137e27a4031810b13ca276c47782e50fe9042e4f489d9021627920fec2e7013d042e02c881303fa158c31e810b04ba01643f7881304061b8c37d82a7013d080e13b902a83fb01641d28f3d13be15b43fd847b1b2a1602031c7cf00c506ee76d804f0755024e15d8a5e80c70024049841b00c6016410580fb0376182c0d041bb80b20e94101837f025e1cda0b9c75d0fe1024e03181bb01263b6c29e83aa8127018c04989ef13c6018c04980090416018c3c8807f11de016420980af8fe21d740b987f50b8e15b40fa83e31b7616c4493864b015e136c2d241bb93c6165c031809313de018c04989e3204a1b5c3c8807e81f3164c76d8a7f01da0d4429d8cd281bf16dc35f84a50c1e2f3a05cc059074a07f413940098f9e1f340f98093001227ba029c56d0dc1002606f80f9001207cc0498053017206ec52a8a5f0643161451d41bb83e6002405c80530dae1e440dd40b980a602e20ddc3ab00fe278a091c3ef023d014e02c82f90d96204458388f50e3e014c68c8a868173047c38f80590ede405c6a88c7c801307cc0048059036602e41ad85a9076a36f419f400983e6024c00489ee8127122402c40098246037c0f9809300b20d3c00490d117ca279402c800905f227a44ef89e715622dbc0eb81f704a5048e06f81f300b2002404990d117ca3cf42fc856d02461f2c37d81bb13c9048e02c856d0f9627946a581230b8a34242c0409383e6016400480df05f20c8404985f88643016438f82f910220d3c1f78255150e00342ad83b884ab06ac1f884528127016438f902701262a1c1dc86f10ac2156c279848b067e40bc31a85908127024c1908ff881bf07cc360805905f2204406f84a5160e23d468c88a90f8232542ac800c81bf095406f81f2857727ec5dc8a0e81bf0ab44f2856d13c6037c4ef42ad9536047a12ac1f31536027a119c1a108a107ce3e78063807e1f3c03189ee83d71b0c252860f08d10726752831e80c71f343e789eb0f9e018a0b5c16b03173a9437b416b814628cc198852e821701641f38e14821303b40848233133a1cb2084c5ab14fd018e81d818b00c60164084820b13c6276c1d283e711ca385413a8075025204d4097800d0e56393a084c06300b20f0c76a406b86ce3192031c7cf13d61f3c4ec818b00c613140c5806300621ba4084822b1c0e3a7461b822503e2218c43d806b13b504265dc80aa80c7) (ReplayFast.packedGroup 6 0x13bc0e98ea507e9063e115818f041e438c34a810d21c61c2c10788691f861c5c0e6420f949a176c7c241cd8106281c08a8a1e831f005c20983ef031e29d486882bb01c607f47e081cd00c6047a0e6c695142229340338b4d0bb634f47058d251d0204f409c86590cb6193c11284170b021fcc3e482c305620ad40e6418f87de21a40c78a670446295450c8a5f156614143c8863b11a2047c2b681f503fe1f0c02f8580831f21a4209820b031e034c2558b4d1a7a382c58586eb173a08940fcc3c914b5063e00b8413041621a41a58791041e295c5258f810dd62d342cb8d3d1c162c2c5dd87dd146a1bec03f8225070e0e3c09e850703f216240c780c116360c5475284ef11a5083e00b87910826082c434834b00ce083c5268b4d0b2e176c7408d3d1d961bec00c807f1a4a0a4c3f98743047e25741d78ea4841f0fbc1da811e84172844506847d141e435c6308b4d16161f74110892703dd07f618c8a6683c70ed4510417b9e960f740a0cbb9083d04c66fe8b6080f73db43f981f707820fd2031ca5f14962594021c5cb04cd00c650c8fe5006100fe51188fb1442281c5158a1f003b019c08a4017808600fc4f7830d002e27ac01f89ef008627747ac841911de2e8400e8ebb1bf20e4c05b401d802e010c03189bf026200744ee89eb05ba00fc4f7807b13be1b7406589a506c22d142844131807e010c3334063808600fc03189ef061a00fc4f7801d0086436409887431a7104c686c8a7d17fe102a065c1e307f2047a03dc07b003901a6206854080b70e84620404380d210640658131008627bc4d288ef0826016a098c0cb003a018c2098043088623bc4f789df06a20ddc2b685d11cf237e42cd8fff06e9010e2fc80428223166c4fa405b86ee0d442b68df903fa39e2021c41900d2010c10580170446007447789e313d6276c4df86b31c0e016c4d2807b13be152c16c82d3059901ee088806280b7005c4f589e311de00740318e45088627644ef8e9d186e167c2a582d900f60502021c22b003a005c111841300c60a7c47789e313d627640218c2b186e381c74e81ef110a0ba44ed811113be152c358892500b61d0c43e90a502621bec29d4043802e27ac115867701ee15fc4ef859f0a961ac461b8e071d3a07bc0f8882f114e010c67441419c0e08946ba813c82232c5c6ae40b79c0e0d442c6405b8512016c3cf407d84de0b5200ec01d016e01f2074c5ff049d032e00b89ea803b278c00b801d1c9501f600b8e4a80f717842bd87dc80af283c7538a0c80630adc5064017802e015c01880e900f5015e02b811100f5015e00b853313c6007402b801680f700fc065801700620cdc0a0881504ee0ca417c89ef0832018c36382b9048e01ec815804d1e62313c3c780730df606c403e407b8ac6169c1fb8257042619cc03d4141828200c2065c0170a66015e031823106521b1c17c805713de10644f18c2b0659015e00b83370062018c11883290d8e015c0268f31023d015e00b80310a660ca40bd833705f2083c06580f301e2015c275823a841f083c77840cb8196047a0bdc3e702f5095e24e84a11d4a399a118c063002e14cc01880ed1c8a032c4f7841913c613142cb86c705f20cb408f415f8fe21d5c03f41159a7a0e8a065c53300620b844ed4017807e005a02bc49d188d005e00b805702be181403186b9163222a4006826b179e2cd46ae8a9b213600dc1ae82570d7233842d48039022a032c398853882bf005c02b811180c6181440a86b9163222a4006826b179e425459a8d5d19c21a1c3d482f1153630342b080370e62057c118835f0b5200e4088421981e60fec197405780ae27ba093c59b03fd015e02b821911de10644f389dd0ba215b43ee87d90726263402cc36709fa16c202bc0570432005c302841900c6005c02c89df11de104c1b18127134a15b46fc8e790eb207f63248374824f20542d481b3100a0bc4173887f070e18b202cc6050d8a205413f832700b2012c07081fd1dd610ec82b405984fe169c3628563102a133c09384a10a5a0034178805883fb20540d981fc864f09fc40a824705f23ddc296853f00b1015e02b8605002d015e20c8057080e171410c80630c9a1e4447789ef13ce276c4ef87d90fba2eec1c783910eb215ca02bc9ef0832005c20385c513ce410c03186c500ae0c9a154c2a91d29101e203821900c619343c888ef13de10644f389db13be1d6473c8df9071e0e445dd8572880f005c031821904fe3c2420c427f8b4e205469881b1013e1cc4178827e842b085483c4327977627a215cc8150d8e0be412a805685533a1c55c8572843317e400b40578e3a0c9a00bc9e30552018c3c880170832172c2428057171a23bc0ff40178552005c10c8062844f1da415c4219880e183c13541a18baa39fc09c401793c6106420982a900c6005c242805780ae27ba00bc0630552086425386b91632005c0d0860f044d129e10c84c480af172c1ea805704cd086615489ef00c6121417c86b9043112161d584431db50aa64f789e30a92165c154841888d7260408f42a980c619343c885db169a2b5c49387dd1a4a0a3c4f389dd1742263429881ef0ae621442838b410b0216240ce878c82f70aa40bd8e671dd613ac253848508d508665a685db043105ee1f38e4502f515264f1841311de10642ed85478b2e099a15bc5cb056e))))) (q (q (q (ReplayFast.packedGroup 6 0xdda144c0170fa20a2414f82a98bf2005c02b80bd04ae3f0411184c9094a2eb433789f91402249c6928472853f005c02b8289082602f47e082930fa2095c02b84310533088c73c804300a10a4e00b834904c20722144c017009e34d402b427f802e158c2d687d106b2012485984d10a320f620d4c0170ac61afc2d6835900920ef47ad84a3093e09fc06681a884ff22a4781800c84ef005c10b834b0809095e02b826304ad09be35f88a91bda303c21a82f105ee01cc0068519220109ae00b8f7705663f12131c2ab013d095e00b8257083604945ca4257802e095c02b8d050fa23c9a12bc01700ae07dc68287d1146a141423e8bb90cdd07de00b86bf06921a642528f4103ed08165a689b083ef005c58c826283a30e6c10941798ba240fa042c5d10e261f6202bc1d100ad01ee2e88a3480af021403d841b040a015c2168f4b07e20f7c200852b02f2107427d856d0b8e3b0406e88830c4e3acc314417987e20f7c20d856d0b8e00242c088830186027400b841b0ada0f8c21683d7061614743e1847512fa09240fb88a509322fda02bc0170fa20814042807b0836015c53a88691db612ac73c80510b9634f4562828f0ada38ec2c08507039e19ec0bc8305099a0dac22d8ef882df05bc7a54205840a3d2c03d809d02df106c2b6816f0615081600b87d10409084e48b81fe840b081407b808500f6106c771824f0426094e00b816f0021093e80180570b96294450f8f571495081600b87d1010a081485a80f700f6106c109c3ab1cf2084c127805180a22942127c86900f6106c2e58b9703fd084e5188a37183228ba102c017010a01ec20d80e30fa24022042c08503a3180c03d419b956a107a042c213040a01ec20d808508020f7c5fe841c810b0214102821300f611bc0b7c16f002d021604e8213049e14ac10284fb080208ac1ef841d00f6049421583e30f22106c1eb8695066a07440428f4b085a107c175875b03360ee2042c3d707be3d2c20d80851dae15b400487c300bd093e00b87d10426081403d8f4b08360f5c123824d8a3a0f6a123c56d02ba0c2a109c09d042508ee55b81fe842709cc03d420b80321f642e58a1f049a2832102c48900f5059e00b835502cd073600c81c59cf2106a0cfc8d10811063e2ce89b480f7005c3e8807a82bf0f741ef859702bd05de00b81b306ae16a408b406f802e0d240378c7f0bf63a92070c8f306ee280206cc0170f2203dc1ab80e1177227d44798126813b1f4400b407b80f6036404e831102ee295c52f8a21141e242c109417780f6036404e831102ee299c50c8a2b140a18ec34a838d05fe37e441f8e1b11a22da41b88373038a2baa0bbc07b01b2027416b40d980f605ea04ec07b0126036403d809d14ce2864502863b084d027603d809d01b238b40bb869510d2063a0bbc63b0d2a234443480d9082601ec09885f9027f108c6fc4131802e35e42ce804f1351036600b841300f606ec0988a5714be292c507890b13f61ffc7c086eb186e2e7458582ff12f233243ab87dd033e0da406c413180f604c4533822314aa247c50c8a050c761a5476587911a7a3a0417f88d100c204e410287cb119e05dc161413180f604fc5088a4d13fa019c2ed8d3d186e3a0469282ff026104fe03d863b0d2a24d4468820b022a1ba203dc13f07ba3d2c03d81cd04672b5420e41cd802e0f5c1f183dd039a142c7b687f303ee0f0471541cd802e0d241f183d70c761a5458586eb085a09dc200859d039a169c30285f91faa15b4705843d06f208940258f7308da198c76b814f051a04f20e6c4010b3a1e441f183d70c761a54585842d0c360f6c27684bb168e075c37d81cd0796344435181db0a060af42a841cd802e0d241f182f90466094c2458f4c827f04fc0e68a5714be2884507890b1fb2084e5668adf107e178c15441cd827e01ec0e68a1914560b9456f41cd827e07345088ad5144504fe03d813f14ae297c5078213209e1fc2109c01714ae1bac1a48277136616741068a570bf237e4585856d1c1617441c8838f0b02141c841413f80f604fc5088a67121e019c1098a6304630ddc2fc4213802e243c1a48277136a17e4107c59d0ada174471d87c30186135209fc017069201ec31d869510d223440e68a19027e1c2c53885f904ee15b42e889bd0f861f2c18384d483a7005c4128815069209540e9413f8c761a54729813e83a71bec00c8a870f7d073634a886900f603ec0c7c3b50bf104fe34a863b11a21f6c76b839108ea04e42bb831280f7063c21683e31e960f741eb83df0dd6382c585822500f6107421c819b0bbe0a8414c407b87c60f741eb83df0dd62c2c70581f1114e089419285970c7610b403d87430916142c09183cb039a07ec37d88fd059624e409f8cb70279063e0c78ee310d2074c10790e31f86005c086871718c22c2c0ea8115076a287c1cc8207071a0db20eac10d141a11f450390d70ab9074e0c78ee310d2104c0e98a5f14963e042a341d3831e3b8c43481d314ce295450c8ab313ae1414576863b1ca634f40f281d510ae1f0c3e585830b020c1c02f80c883a7104c0c78ee310d2082c03381d3095629343c88b4d0b2e176c69e8d251d023b2c03f86fb00320a4c58e81cc83a7019c716863b00f604541da87431a7e34040e686fb11fa3b5c2bb813f08ea0f920e6c017069208fc36d86f10de6) (ReplayFast.packedGroup 6 0x23aa01ac9cb067627e200ec017003a03ec00887d1006a24a403380ad93f20cf44d840679a7a382c056833d13fa23cc03389fa815b382c69e89b511ce26cc033cb0b05dd00d600e80350dd2295201ac01701f600d400e80f70fa2013c8688d3d00ce00b64348a6714be1414502904d0c76234470d85891ca600b2033c01d006a03dc07d841300af02b411c401d802e00d407d84130f22004402b80d70fa23b8c43480671dc621a40318109003a010c1a289d681af005c02b8011066e03cc08487d1002e182c06b410993960d144d840d79d4a03e471582c11aca0b2436d834f01ad03ce103801680af005c01a80fb08261e4400887d100ae4344434812301e6018c1d6810900860c82084ca4d074a2952079c86900cf03dc0ff4057802e0fbc07c851f0fa20be4115831708261b2c08481230ba2015c0798a4b120e019c10740f3946a055c07940f9802e41f430640f38ab21db43de40d9936a26f419289b281af176c51a4057936a26f44d989b1068e22442ed892718c207ba01ac0f90376005a00ec8e7136a26f400e89b08023005c3e88011006a015c1ed83d7083601ce301851c80af00441eb80d71e96015c01a8d8d083e0bfc06c841b0022015c2b684a51e96107c17f83d7083610b43e587c309b618fc3bc8d1503b21e0c26986f30a2a143c039827d0241036620d86c3188630a421540d78022015c01a8d8d0836049426d819b1e9500d604e801107ba3d2c0a0801107ba3d2c119801107ba00d41f880d70646015c06c83c30da903c600b834b042e3c5c7a88d0f009a062407840d7813a00441ee8f4b00ae035c0798011006a0fc41eb83dd1e96015c2b6817d1e820f2c6cc8e071c1605a4112417d87ae0fc421584db032e432463241698ada10b42188d3507be002429584010b8e35bc061850d053a077423040f380220f747a5805701e6035e20f8a8d12f21d0c06b40f3802200d41ee8f4b00ae08cc1f883dd06460a4c28a801706923d0425285f9028634d43078b3b08520cac0db821f09c900d604e801107ba3d2c119801107ae0f747a5805702d20f6c079851d02820f5c1ed86ab09da166c2b6814f09e216143ac8c1509da0f6c1eb8791085a100402680c3006a0f2c47c88b711720ecc14b813d051a33d2079c5f907ae0f6c2cd86ab09da0f740a083db028603b40798401009a00d41e58bc70922182c18e416980223d2c02b83dd03ee05020a1c2e1023d047655b82b081ff1f7422b85888023005c3e8801081df00643ed8bf301de0e3450d8e8f144103be507863d03c100ae50d86ab144100460158057000a174402b8011005600142fc80191f02301474784b280633e043558c04805700c40779009005503be01580310022033c3c885d11e522b7c03388fb1436083c09340cf9af2282408e8a0e80db2b2c0f64031802200c402b802b00da1b5406c80cf0ef203fc34340cf80ae00c4008806d0daa036401580cf0565036600b83490d32351c56c831f01e21dec670406d80ae0044018802b04560f0c0b6806d019f00ac06782ab0285033e8088a70806300ac75c80308127005c47e87690d822a6c58c8bcb19c2003406780ee806300ac209879100ae12240088031012615b42e8816901b2297c7328a3a81b3005c2e8856d01b22ee405e89f5170a27ea0b4c13114122e14507409380220eac2e88e7901261c5438b856d078a07fc107813e8063005c02b84890ed21e44209802b062e0d240188815104a36dc7f686f10de609e414a85351fe100c600883ab1cf200c42e887dd051e15b41e281ff01ee083c031402b805605a40be416b8bf205aa0b6cbc50fb21f6c0a890af142a28245078e0f08f6043a0b4c5f9002e00ac00880570836068c74680b901f605b436a822302d20d24572832f0d3203c20b6c41b078605b20d1c057005603ec149841b02db17e40b4c223015a2ee43ec8881140104ae13085f9002e106c21484af070a3bd40868829035a0344176816902560032086c0171dea01cc2c782f30f460332015c057005605b42fc841b08420bec086416d855a015a037c76902d900ae008805700de00ac37d87d9083617e407d80ad0a0900ae00b8057055a04143b4841b0de21bcc11f84e901461e0c347849101f6068c05e802b177228ec4eb904d178e26f20d1c0171dea0d5c18a80cd01a209b2015c9f5138227ec01589a6815b2ee4273406f802e106c1a482930df61c8447e87d91dea01bc2828ae505462c6418f4011813a00440d180ad0836180c10541a3815a004412b80571aaa062e301840c815b015c0568257094a068c02b84a5015a095c00885f9044613248018bad09cd02b612b8011051202b4144818b0022082a144c18b04ae004402b8431049d062e12b801102fb17e4801816ba1c6043406dc70b0929004604e80570022363420d84a501b601ec20d8779134203fe73c87830e65036e20d86c3188601ea008c2891d720a2412b8011013a0f4a008c09d002e036c00882a881b7095c144851500ae1bec30887d90b8a1f6c1c380db002e18441a485f9044610a457280ff02fa2b6206dc017069205ac0c5831509de036a144c01705122e5412b82890bf2088c04e806b946a3edc2648f81092a1304035891485130a7c144801704ae015c25287d10347068c02b82b3175a0382159cbc51cf10ac61118043141a0ddc52842ab9132)) (q (ReplayFast.packedGroup 6 0x74846800f2072088a01aca010676274a007c09d001e00740088337006a00f407d8c9b017a00e2021c9b9068a274a01ec017003a003c021804f0daa00dc00880891142346c19b803d006a06cc2d4814b02ee046420a80eb0bf2015c25686850e862a340704057802e003484a909b04360c3c2254043982a00d201ec017006a003c00e8011211a305423188a101124004207833b008500d600e800f082600441118035007e326c0848edb007204740358163052500d607b801d0992088c0078413002200f41d5806d0112015c01a406d803a088c00883371a6500f600b801d0446004419b8d33009d00e684583450225003e209801d002208ac007861b007201b449480bf00e223c404e8fcb007a1c2c5d586a509621f6c2f285e3071e07b46cc8449027a1e743d088b90ea6153201ec8f1017e42bc7e5870b17561f6c2f285e3021e11ec08b803c80db00e40bd80170fa2005c071822b003a42bc0368a1914be4134538870b0fb62eac1c885e3021d01b600b801d01c642bc007822b02da01dc036823080ef007403b80f7001e245c0b44077802e00e409880e30b362ee44fa407181ae0042021ccf300862ee45e9404394ea298c52b8e0f08f61c2c0d54039872e003e00b87d100860074008800f017e02b47e585db175623c2007c01d0086088c0768017003a033401c80430376088c209811d00d602e400786fb182e00ea007c4e900e2003c37885c50e8601da05cc0171dea123c01d80b9025604340b2815b1ffa10fa066c017008600e400e84130022013c05f81bb023a07aa021c017007200741118c091e6a0f043f987431e423d1a01cc01d002200e40218067a0020cf46654043802e1f4401c8067003a104c11180d3166242d443480430245019e00b87d100cd024e27f83e280cf007411180d314ea21a48468e0b09620c5c11583ef01f2147c25586eb03ce0894456806707ae0fc428584d90c76302c6e584410cc5019e7058d3d169a11cc0fc40438086144201cc039003a088c8468bb9200100e600b801d01c6088c2098011066e33441d583c10fe6142c08e8122803b00e4033801d0126005c0088a791dda03340a081f30fa203ba066c0170d8206bc0d488fd04fd024e008806700720174188801d0842005c0a3801114f23bb43e88011066e2c7400b86c119c22f2c0668093077630bc625831481271b0419887c10f720bd404983d8828f004453c857f1dd901be51a87d90df601ba08bc33d13e900e600b806700220cdc01c8c9b1142013c01b8147102a06cc2d48116828f005c0088067007200d40448c9b01ee228468d84130376015a044c3cb0676107a01cc01d00220cdc36080390112098c0268215013d02260088067007202fc00e809d066e0be43608089009a0cfc10a8e79023d02260338039003a004405f809d0111050e1c38670817f107c19e8400811334142528019011202fc73c860e817f22a427c40899a0a006473c860a8073005c00e809d00ce004419b80e3011200e40d28a5f09ba29b451d904d1ef900e63608039017d04ce12683d6807303ac01c8080817f004419b808f017e03b622887f4811f005c108808e817f005c04e82f901c61b0419f80ed02e202fc58b8ce0817f005c06680bf1cf204ca076c6c11631019e00b8067003a004419b80ed107233441638bfa81db005c13b8c091e2e03c4496802880cf0074008833700ce02f630081c880cf00743c880111e5e051c03383dd123e28644eb80fb068a03b40ff814280cf007400883371e5e34cc01f8017003a3cbc0088413066e34cc05e810900ce2b94305831e807f0f2c1a28400803b004400e803f06221fd402e416983fe17e2088ceed14f2039c80583390221039e00b83bd0d96039a0a0c41d0672107a02ec05d145500fe00e8011066e00fc0a084cb1071050600b803f003a00440a0841d068608a42004141802e1f4400b8011003a00fc114811502d2005c008801d007e08a409081150f2217e40c48869028207fa0c4c01102fa0d0c6ff89a882fb16744d541698d2a055e4d98343144105061a181e3140d04862928a2a822b26d41a18a2281b310741a083ca807f007401f80a7802e00440538838807f005c01f8011003a10741a18401014f0b1c5fd845c807f005c090801d0fa2004405390d102ba00fc1a180d91361029e2e88869085e39e47e190e3014e1c5c58580a5022a0752090c01d002203cc04e803f068626a43fc89b0803b0074008812108020d141e5833d083e0be419b8141102a09541f788048283005c00e83e300220484200834507961f441eb833d083e0f741ef83250245048600e83dd024211443fa83dc8243005c00e8e7b07b9033e4e683451365007600b801d102a004419b80cf0242326c450804f0b5206cc01b8117822e03ac40282f108aa114c77a83c1045a36f2090c017019e007440a8011066e20942fc809d02421b4473c86fb0986074c3dc82f10eda03e2090c0170b4e18147ea8c1500963dcc300809f1d4a359463f84810db503ee4eb83451379033e00b801d0f22004419b87d101f6048404489290ada17440a08f3d019e160401181ff067a0eb44fe83a513f5050658b8f768113005c2d481b3011213840c684111dea15844b48dbc824317e400e40fb802e007417c87d103a639e41f785fb01f1035e4d4833d13e1019e1ea8043068a) (q (ReplayFast.packedGroup 6 0x107a02ec0171dca022c16a8025804a03a42748618805b17e4115801101ee017407983ab00de413452f8a2b14aa28ec35584691bbe06941ca802c80df00ec0358031146901ae00c800f06c61f6c0298a35072a0e4c7c0866f09660ce41e7848d0c7a39f47dd80208077003c045806a8027004c01d405d801e004407b805700de247c52f8505140a28ac5598a5500ba13cc5d087290fba28d438a83c9039e0e1c045885b05a20dfc3108df5078206542b88da680df005c02b86cb06b2012485980110842003c037803f00e208547ad827b02860612038c04f146900fe007808b007e0192037c057002208ac0378019146a2d347c085e50bc619bc2598a1f09ae0ce41e7848d004239f2037c00f0116004402b806b80260196678830880b7020c526405780220572027cf810d2a111a01fc017001e39742af872108cd00ee007808b15ca0dfa009c017001e0e1c72e87dd0ce21c842e2839c8023005c3e88017001e0d5c008803b002600fc1eb805b0ada015c0d9883b009e00dc1ed859b1a5a030461a405780b6003c008803b002600fc1ee83f106c60f7c21480ab00ae107a02dc5f9002e003c008803b00260d5c1cf8429097a047a009c01706ae0e7c20d8adb07da38440518291062a112c06881a7002500fe00b80110076003c20980f7007e20ec027805b0bf200fa00dc47b040218ec6a48bf71c36124c00d403f802e004401d8db3001e104c07b83630852015c02781bb00a601ac0368065007d01b600783631216292c7c08a5b169a152c3ee8e0f0292189a01fc0171b66104c007836317e200fc09686fb0fb607b45a687d91a46054420481dd139500fe6d980d310d2176c01f406b946e28c46028baa80af005c1ab839f07ce113414885448077005c007839f01c6015c1eb83db0076106c1f6806b0a3900ee00b800f01c6015c1ed859b09da00441f883d7085a42bc1ab839f07ba120c01d85f90ada13c40a780c1062a075c25d8d2308e219dc28b87f111461d4c3c9849b17a900ee00b83dd001e038c1ed83f1085a0d5c1cf80f707be146c059803b0125015e00b800f01c600441cf841301ee015c20d83ed00ca01ae406887080cb17440078363075639e40e88bab0e221c4c485813e80af005c00880e3082603dc02b805b8ba2074402d859b2171016e2e8856d001e0d8c5d58581121628c423b8085027d015e2fc80170022038c857800f08260d8c1d5805300ae00ec55b829880af005c20980e3002242bc1d5822301a621a42ed82668087176c692800f06c6298c110824303dd00ee00b839f007604b201fc7dd0fb20a3c00783630e2a11ec07f4039802e15b4007839f1c4e0692008c017001e0d5c1cf801100720f2c1eb8437007e00dc276804300ae005c1ed800f073e0f7c28e8033085603f438181d7062a030469685890ade15c42ee801a807f005c00782691c8a013a01cc017001e00441ab839f01ee00fc01b8105008600e402bc1b3102a0b9c22783eb100900e63c88413001e0d8c01c8053803228d433881ed1f0230140a884c10c7a23445b684088087005c007839f075606cc40a817705ce03ac402403f802e003c008826906ae0e7c209804f07ce39b4050883b1dc600fc02d8c1d11fa232c6f08106807f21a40078363003228d45f287db1f0200d67dd8151033d004600b800f06ae0e7c07b80e309c20eac008803d006a10b41ee83d7083e0f6c1ef84ed0d56147461b801d085605cc637870301fa1c1429781d702720c542ee8974807b005c17c839f15b60fb4405901c806b08ac01a803100de434201ac3ab0f2200d401cc23b006500d63388019146a2d347c085e50bc62a2c0874033803a003a014c019169a061a00ec017073e0312008ce45001f005c3e8803900220074019800f0836055c01481790e1600d201cc033003a004420e8343080100d60e2800e8067005c3e8801d001e106c008803301b24024008801d0066003c09284c3038a0362019c01d001e106c0088033028200f40088033003a00e40a0800f024a00d201cc011003a00cc0a0800f083600e401ec1551d2e051201cc011003a00cc0a0800f083604940b0820a8067005c1148032806b00740774033803a003c20d8033006a093c099403580660074007841b024a03bc0994033802e0074007841b041200cc127816e8067005c0078209003a106c01482471e9500a600781250051007600b87d1002e003c00e8011006a326c1f9803f066e00cc4068eab0d42130c61e40338022007401a80cf001e00fc20d81090b9600cc5d58042806b005c3e88017003a003c008803500ca022201ac01d001e106c008803d0536174401c8035175642a201ec00f01ee00e4129803c8073003c00e841b002204942618e78803b005c3e88011007200747e5800f083602fc2e88bab025e23c201cc0170fa2005c071800f083600e41eb807307b500e600b80e3007203dc0078603007b003c20d85d103a239e45d58051109228c201cc01701c6003c20d812502ce1f441d5802907ae0f6c02983de80530734007401d801e1a0c0ba400f8022003c00e80a714f1007600b8011001e00e4776801d007a302478b892d005203c400b8011001e00e4776801d007a302478b892d0052119201ec121206e0d0c6654039802e1f44008800f0072050400e8155028a1c2c8018e7902d500e67a880170452) (ReplayFast.packedGroup 6 0x16410c83e70156399c79981b9002a047a00bca57002e297a00fca5b14be2dfc52c4017944202c452c4007824a01a2002c005003e001c008c09d0969001e04e801f000e00440028017009212e43a18011003e0014007802d03160ffa024c01f002e0f2c0088005000e05041eb841f07e2003c37d84790e1a1c3c02483c109ea021402b83e2810b08bc29140578c7614045cc40498022007c20e800507e20b74216800f06c6026466a40178092005c1158011000a007c003814107ae107c1f8841d085a003c2b6805701120f8c0c58084811318ec3498aaf17be1f2c70d84750602092c1248875059e38dc0ef4057803e0044003802c8093001c002801f0092003c23c86fb07ae015c31d823d07c5015e0028007003e005c02480570ada0fc41eb870f0e1a107c21680f71c361f2c18082af0ba6053c29b858280af007c2cb860307bd012600f8011005b01241ee4017800a004400f800707e2106c1ee84f5159a0f8c3f9874307ae2d542fc8056800f007c0078011000a02241ee802d07e202cc668801707822b341f18007019102260ac83fd018a1dfc835849680d7296c53187170aa9007e04e806b0112007c002800f0df607a423c4089811201ae73c806a8113007c301800521120014044801119210226044801e80d717e400fc06b003e39e2042c3ff0f0a05d200fc01f012201ac2e887dd051e110c04283ab0ada2adc70780b6812301ac73c80c9003e0044002840d001e1bec23c8541044602442bf87f10e861bcc3c18d14812301ac2e880c90022001407b81d117561bba035c09d01b61f64002849501b6004420d8223001e032400f806b0fb62dfc1c384c1023e024413a877d12021a247b7835a80d73e0400284950d4a036c20d8223001e032400f822b0afe01ac08f87db04ea1df41c380d5069e04dc1c140db800a003c00f80d98df611e4117811e81af036c7c040c9805a00140078cd107820ff43fa8222816f03dc2c1814d039e215433d80c8803f02740088005081a003c06b801f0a8201ea00fc5d1000a004407b822301a640dc2cb81f50fea17d410989271cf2007c1e88713016d035e00280110836088c06990370bb6165c4938d2501ae03cc80040d781ee0ce41e787f3037a06d200bc2c7002d0356199801681a313dc00b40cf82fe005a066ce11002d032e56d8016818b42dc00b40c1a166005a05ecffd002d02e660480168167035400b40ad9cba005a055ce6d002d02a618d8016814f0d2400b4093862a005a039c3a7002d016e1d4801680b30e7c00b404586aa005a01bc34b002d00b61a68016800b005c3e8800f000a064c01683df000a049426d800f02b2107c1eb841b00221074216800f06c615b42e385970f963b041688865037d00b61398004804b39e46fc828f0ada17441e283d100b23f6a00dc2d50049001604e8011005a00141eb83dd008a00dc02b804907b6166c2fc84f1018216a400d405787b60f74008851d01e60122022c00500220f74022808900910116002801107ba10740398017000a1e44007804507c6057c103401b802e0d346574005805a00443c880f7001e001402b81050126016c48f8a5f13ae28ac51d904d140a31e45d0859b03fe2fc4012801b0bd6299c47e87690469016e0168057020a00143c8800f0bf217443ee87d9146a1bec14781e901ee029c434805a814f040c138405b802203dc138900b18f63aec0534007843a001a02bc005005a00442588057012602a448f8a5f145615b42e887d91742016c1e48a670c5e229431d85270f96117c34640a98a7a005c0088a7901ee3b8c2e887d910d202a451089cd14ae27ec7798ebb04862c2c1e78df704ca3a8a054c0110fba0a3c0548ebb072a18cc1e640a993e615b425f4093800a02260078017069a035466882191df500a60458029004b009400b407d9616097a02dc6fb057e0062012c08b0049015e2fc8004808b022400b402980fa0e0a002c79101ee015c02d802d00ae04140088421008a00a4049803b05f6001433884c11f02028604d866e805300b402b8105008a003c0658028808b004407b804514bd00a6009802880af00b400880f700ae297c649804593ae28ac1288a551d02247c2828ab309e61ca43ee8ba1079204e441880450cba076c161858080af0044210802d00ae028405486bf1cf21bec1138018815300440c840a7872a18ca050c017001e0284044c6bf011102862e88017069a003c2a18a3480af0044210802d00ae024c17d86bf0fb600fc3ec8f810cde130404d86ad054d026e31e87d902a2003c1b18d2f1f7623444278408812700ec00c8b4d05bd022604d83fb216d015e00780130ce20e1c02b86bf188a026a02bc00f002e0d3466882410c162a8a024c4f50fe900b600b802d07ba00443fa83c108ba13d2016c02d0f2203dc02b80490112247c0938a3a8113022486885d103e628d2044c79101ee08ec1a9822b0f220044088900b0206135c04481f3003228d47da8d2f0bae11fc0d04089820631ec43480828093015c01686cb0ac616b402484d108da039c728405780ae00b43c8808581ee016e2e883ab04e1015e016879101ee015c02d891f156607fa02dc79100b501de03b80710dae0e2a02dc0110ba208ac07b827101520dbc2cb8907149615fc02d407781520dbc2cb890700b500b601683dd002210740798073909e)))) (q (q (ReplayFast.packedGroup 6 0x294585882103ce07c411287cb118222b445a801f079607ec0008843046e0f3c23a85df0e363b5a000c56d000202d426f85b8803f003c00d87910dae08ac00f8005080210742ce843d068610b420f84f506020b442ef85d306c9007e00780370372027a00dc01b00e600a200bc791001e1b5c001800508020f742ce83df00fe022c00b83e30fea0f041bf80ad00b613a409d401780060f740028401001610741ef859d09f62bc475d86d700fe0d0c1eb842d001e18ec05281ef03ce089444288ad002e0f2c0fd82cb01ba32dc09c8b8f1271005e20e822b08d613d422c400b80060f74016842b00162dfc1f8400b800600b4215801707ae002c40a85f90ada00ec1e58cc30e06072c020801f083d0106001856d0c361e4400284010b3a0f5c2168301060613542e98263096e04f46f583da8077000c40a84db001e01641eb826b019e0f6c37d8b3c8017000c016842b08260f7400284010b3a10b4007836307be02bc00183d7005a10ac38183df002e0f7400284010b3a10b4005841f186e05cc29782ad0796072c09c85dd03321882016c00f005a027c01d4021800615b400284010b3a0f5c21684ed09e2053c0618517052d002e00780590016008201dc003001e00b402c83dd07be04a408f401780060f8c01d80170856000c5dd83dc8077000c012c51107b9005e00183dd004a005a01ac815005a01640228050804b000c0078815003e107c02c80290ada0f5c31d87cb06020014200859d087a386c36b842d1616090c61b822502a609242e285d308ea097410186a307b5007e007805900420f9c06840178f221b5c00183dd000a10042ce83df00fe00ca00ac3c1017213d2001c003083601ec0028015076e000c20d86d7003d000e00b8a350ba2005c51a80030049009e67880e8804b17e4011c22309662dfc24a4021800a003c7998545014e02ec0518092802f001400a83b70dae007c00a800f0006005c3ed8387023e1df413a8cf10b821be200bc01501b2003a009c4130086011a001c013146a17442fc80050026006400a87db146a05440f6800f06c612cc2828f81000618f463782050136072c7dd8409027a216c00283b701be301454580411d760402001c151003207b425985051f0239f431e828b1f7604e401088af000607041524013802a001436b83b7003e008c00a800f0ed2425c00b801b08420bec3ec80130a09008e0028015076e1b5c00b801f002a22fc007805d0075005e00a800508260edc0218005002e008c025801500321f6c51a815103da104c0078363004a17fc2f18409050e0a2c13790911366273457a8a30804b005c00a80190fb628d4209800f06c6014c25985051f0207dc0504023800a00541db80190fb628d40a881ed001e016420983630d82011404780430bc6102413e8381026a04dc4548685111a1a1c25480870199005e36b8005002a0edc007801f0039005600a841b00f6008c00a841b0dae005a011c273002b005400c8e79002a006401387d917ca00947dd85f90a0a21a400c87db00460e4c3ec84b300fa111a013c0150826015a012ca5709c6297a011ca2110d22f9400c800f06c61f6401a87da802b001436b8023199600542ce801e802b00140118ccb002a16744348049107217e403380051996034c111819d1d762e445788259131a3d6453140238dae0094013801f000a17443ee87d9051e21a40be839500c201a401188c280d300140c74061800a31aa013c5f9004a001400989bd14aa28ac2828b8c804b003c36b801d004a00b404f4025800a3b6c00f40239d7618ca00ac015039a005420d86d7024a005e2e88017003f15b42e8800f06c6010c3ee8581072a0e4c0118e3b0fb2141c03081e5116a219c2d8845b0a25005e00280f50b3a2eac4d9401584560054012801917ca005c3c8801f00ce3edc3ec8a91072a0e4c2f180210386214a00bc069004a2f9400c80150456001477687d910d21f6c00b806d02a215dc01388d10cc20e243e54069804a003c01b81b9146a174408f4067a06e28aa012c015000a019c665859d00d201ac2e880430fb2422401287f480d701a400a806700d61f642ed85f901a501ae648908880d300140338869199616740078037043206e4006851f00d217442b680431bf21f646bf8649051e42242838ebb027201ac7ac81ee80d300dc0dc811e80cf1b5c00a822b000a1e4403380691dda21a42e8856d1bf21f64147806d03fe010c71d8d7f1742030c283857309aa073c7328df50ca611d40e388a70602149c33e89fc80db00140be859d137a26cc04189b480d3019c3c886d7001e00dc10c81b9001a147c03488690ba239e43ee828f0ada010c6bf8ba10a0e01842b988b51bea11d426f868c80d3003c01b81b9043200144028eda80cf003c00a808b00ba11ac01d40438ba2010c3ec40158826005402bcbe50032003c1b187d90bca178c43487db081223441408a5714be29647c5908e80a302a417c810b036223f404a4015802a39e4024c00f008f047c016c3e904ea033200ac413000a1bec00a80430b3a00b466540438ada174400783630fba160414780230a0e04fa016cedb07ee3cf200ac00f002a104c115800506c600748448ccb2002019c2ce88690bf2014406b802d1d12381c5d587dd0e223a740f8806d06ea20cc0238486805b167402880d71d12010c3ee4015808a) (ReplayFast.packedGroup 5 0x5e0008017003628d42fc80308037005c00c80090fb60e1c001827700021a4400784a500ca04d40404017801208ac00180010d22003c0d2801b117e01bc210803e8013002400b85d1146a174401c8002802f0be40008691008a0014026825b0182000c882808f001e0164019838104f6015409b80cd1152428484a40098012174451a800d9a0a000a004c2ad0005001e000800513661aac4d64003813a000453a800704e6005c00480030002001c2b48a75001a002c00c820c801700147e08001001e1b5c00d85d103fe35fc6fc8e790016141c32c828f0ae500360038001009e003451a40178002018434a8068801b00740048001000e3b8c115856921a229d4348804f08421f6437d800d007e01dc377400d80021a440078037043206e45438b7d0019002600090d11dc629d4007800901ca00f2004c0011dc629d417c800f00b243443488009002e205460780d10e860f043f9801d83fa000200bc00100e2001a004c005000e003c0008ee314ea00d476d804f082600742b683c51afe39e432c8062800f00041eb869507c5000e000800502ae1a5408a4001813a000420d800307ae0014200859d087a00241f8856d085a003c1b1800b000e10ac0ac8479098e120c5ac8cc3083e070c1df8303005e22ec142879d0f421d243a5854d03e2171c74440078002003c00380cb0c06046c294400b8ada167420140078c060004003800e8013001400184010b3a003c000812502b202fc20d856d083e10ac32584db07ae12240c9841d07be13ec00485c7048a017c6bf400180060f5c0028401000210ac381859d085a005c1e581cb001604e4063801f0ada00a2005c00b00060f74000842b07621fc200fc5f90041002e001800b083a3aec1ee4017802e000c1ee800b003d008600183dd001610740028401000210ac29083d709b60d0c2ce842d07be13ec75d8173048a08941508620802f000c00083c707b9000600180050802002c20e83dd0b3a0f5c216800107e23d6400b861b004a3aec2b68e07087a07bc11280210962100c22240298ba6160a012c5f9002f000c1ee80050802002c20e800107e2003c1a1859d07ae10b41ef84fb17fa009400b83c1002a0f2c6668599070e0f6c1bf837d183a04d409b807506f642f42408432802f3d647038ebb044a1fcc21282db0f2e0602000c003000a1004005841d068616741eb842d001e1e4400b861b003615b421e800107c61da468283db09da053c01483cb05c623e424888b90d1e025c09e40298006002c00083e307ba007e00a87f48003000c0028401001610741eb859d002e003c00d843d0ada0f7475d87910dae0d0c21683630c76)) (q (ReplayFast.packedGroup 3 0x9ac1ef80af00fd002604e8003000e00041568436800f0274003800900322d3451a82e50002292c35689ca8013001c0008105001a36ca003c09d0012106c0038001215e174451a8003001e023403c80591889002604e800700060004857800900163d0451a807b0bb60f8435285f914a1002e0038001000a000c00490af0d22003c02c8a350ba2008c2ff8027017602f409b849f0bf62f3a004c007000242bc00180051e820edc00482fd001639e42e88d7f0cb21bba005c1eb000500260028003076e004c0074007813a09cc00b807b002e00240028003076e1e4400088bf1dda3414015800717fa17440058a8b1afd) (q (ReplayFast.packedGroup 2 0x1c00280030ee2000421b83d70d5617f41ed4005813a001c00480030002003c21b83d70d560f6c16280090006001c000843707ae1aac1ed801504560f740028401083a0d0c3c884fb1a0a10ac0c185210505002604e8009000e003c0018afd07ba01642098791000a10b40008363086e0f5c35583b707b6) (ReplayFast.packedGroup 0 0x40038011013a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438093 : (runProg 6 (evenMask 217) (s2438093,get4 s2438093 0) p2438093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  intro h26 h42 h58 h59 h60 h61 h64 h107 h111 h122 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438093 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3259 u123 123) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,Z4073,Z907,Z907⟩,Z1576,(R u111 (R u107 Z2413 107) 111)⟩,⟨⟨(R u7 Z297 7),Z3522,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1065 6),Z1720,Z2630⟩,⟨⟨(R Z553 u140 140),Z3916,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u57 Z1231 57),(R u6 Z1920 6),Z2758⟩,⟨⟨(R u111 (R u71 Z721 71) 111),Z3992,(R u111 (R u71 Z721 71) 111),(R u111 (R u71 Z721 71) 111)⟩,(R Z1478 u125 125),(R (R (R u42 Z2138 42) u58 58) u170 170),Z2847⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3319,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z945,Z4095,Z945,Z945⟩,(R (R Z1610 u64 64) u160 160),(R (R (R Z2458 u47 47) u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3641,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1102 70),(R u107 Z1777 107),(R u60 Z2656 60)⟩,⟨⟨Z599,Z3938,Z599,Z599⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1962 7),Z2782⟩,⟨⟨Z761,Z4014,Z761,Z761⟩,Z1509,Z2241,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨Z161,Z3378,Z161,Z161⟩,⟨Z981,Z4134,Z981,Z981⟩,Z1627,(R u57 Z2497 57)⟩,⟨⟨Z421,Z3810,Z421,Z421⟩,(R u71 Z1148 71),Z1837,Z2680⟩,⟨⟨(R u6 Z638 6),Z3954,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u60 Z1393 60),Z2011,Z2805⟩,⟨⟨(R u1 Z798 1),Z4033,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,(R u111 Z2317 111),Z2910⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3441,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1019,Z4153,Z1019,Z1019⟩,(R u1 Z1658 1),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z500 u43 43),Z3900,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1186,(R Z1876 u5 5),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u70 Z674 70),Z3976,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1427 u124 124),Z2051,Z2823⟩,⟨⟨Z873,(R Z4054 u26 26),Z873,Z873⟩,Z1553,Z2345,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3298,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z921,Z4078,Z921,Z921⟩,Z1582,(R u111 Z2418 111)⟩,⟨⟨(R u71 Z303 71),Z3548,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1073 6),Z1742,(R Z2643 u113 113)⟩,⟨⟨Z558,Z3924,Z558,Z558⟩,(R Z1237 u26 26),(R u6 Z1925 6),Z2762⟩,⟨⟨(R u71 Z729 71),Z4000,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1483,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2854⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3325,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z950,Z4100,Z950,Z950⟩,Z1614,(R u111 Z2464 111)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3647,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1113 7),Z1784,Z2660⟩,⟨⟨Z609,Z3942,Z609,Z609⟩,Z1356,(R u7 Z1974 7),Z2786⟩,⟨⟨Z772,Z4018,Z772,Z772⟩,Z1513,(R u107 Z2256 107),Z2893⟩⟩,⟨⟨⟨Z187,Z3385,Z187,Z187⟩,⟨Z989,Z4139,Z989,Z989⟩,Z1633,(R u57 Z2505 57)⟩,⟨⟨(R Z442 u26 26),Z3818,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u71 Z1155 71),Z1847,Z2689⟩,⟨⟨(R u6 Z647 6),Z3962,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1402,Z2025,Z2809⟩,⟨⟨(R u1 Z808 1),Z4039,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1538,Z2331,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3469,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1034,Z4158,Z1034,Z1034⟩,(R u65 Z1679 65),Z2579⟩,⟨⟨Z506,Z3904,Z506,Z506⟩,Z1191,Z1886,Z2729⟩,⟨⟨Z682,Z3980,Z682,Z682⟩,Z1431,Z2061,Z2833⟩,⟨⟨Z882,(R Z4058 u26 26),Z882,Z882⟩,Z1562,Z2358,(R u122 Z3202 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3305,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,Z4084,Z928,Z928⟩,Z1586,(R u111 Z2422 111)⟩,⟨⟨(R u71 Z311 71),Z3581,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1086 70),Z1746,Z2647⟩,⟨⟨Z575,Z3928,Z575,Z575⟩,(R u122 Z1313 122),(R u70 Z1944 70),Z2767⟩,⟨⟨Z745,Z4004,Z745,Z745⟩,Z1491,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3352,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z963,Z4106,Z963,Z963⟩,Z1618,(R u111 Z2470 111)⟩,⟨⟨(R u1 Z376 1),Z3663,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1126 7),Z1799,(R u60 Z2664 60)⟩,⟨⟨Z618,Z3946,Z618,Z618⟩,(R (R Z1372 u89 89) u123 123),(R u111 (R u71 Z1993 71) 111),Z2791⟩,⟨⟨Z781,Z4024,Z781,Z781⟩,Z1519,(R (R (R Z2297 u47 47) u61 61) u173 173),Z2899⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3412,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z4143,Z998,Z998⟩,Z1637,Z2544⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,Z1168,Z1851,(R Z2697 u124 124)⟩,⟨⟨(R u6 Z653 6),Z3966,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1407,Z2035,Z2813⟩,⟨⟨(R u65 Z824 65),Z4043,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1543,(R u42 Z2335 42),(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3489,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4164,Z1041,Z1041⟩,Z1696,(R u122 Z2584 122)⟩,⟨⟨(R u107 Z516 107),(R Z3908 u26 26),(R u107 Z516 107),(R u107 Z516 107)⟩,Z1198,Z1895,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z694 7),(R Z3984 u26 26),(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1450 u61 61) u157 157),(R u57 (R u42 Z2074 42) 57),Z2837⟩,⟨⟨Z894,Z4063,Z894,Z894⟩,Z1566,Z2369,(R (R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3313 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z935,Z4089,Z935,Z935⟩,Z1599,(R u111 Z2432 111)⟩,⟨⟨Z315,Z3610,Z315,Z315⟩,(R u70 Z1095 70),(R Z1768 u43 43),Z2651⟩,⟨⟨Z579,Z3932,Z579,Z579⟩,Z1327,(R u70 Z1950 70),Z2776⟩,⟨⟨Z752,Z4008,Z752,Z752⟩,(R Z1503 u26 26),(R u42 Z2236 42),Z2875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3372,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z976 u148 148),Z4111,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1623,Z2487⟩,⟨⟨(R u65 Z396 65),Z3690,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),(R Z1824 u164 164),Z2674⟩,⟨⟨(R Z627 u69 69),Z3950,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u60 Z1382 60),(R u71 Z2000 71),Z2800⟩,⟨⟨Z789,Z4028,Z789,Z789⟩,Z1528,(R (R (R Z2302 u47 47) u61 61) u173 173),Z2906⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3422,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1002,Z4148,Z1002,Z1002⟩,(R u1 Z1644 1),Z2553⟩,⟨⟨Z477,Z3896,Z477,Z477⟩,Z1176,Z1866,Z2703⟩,⟨⟨(R u70 Z667 70),Z3970,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,Z2043,Z2818⟩,⟨⟨Z846,(R Z4048 u26 26),Z846,Z846⟩,Z1547,(R u42 Z2340 42),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3500,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1051 u69 69),Z1705,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z538,Z3912,Z538,Z538⟩,Z1207,(R u6 Z1912 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R (R Z709 u47 47) u143 143),Z3988,(R (R Z709 u47 47) u143 143),(R (R Z709 u47 47) u143 143)⟩,Z1462,(R u42 Z2124 42),Z2843⟩,⟨⟨Z900,Z4069,Z900,Z900⟩,Z1571,(R u111 (R u107 Z2409 107) 111),(R (R (R (R Z3237 u47 47) u59 59) u61 61) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3292,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z913,Z4075,Z913,Z913⟩,Z1578,(R u111 (R u107 Z2414 107) 111)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3524,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1067 6),Z1722,Z2639⟩,⟨⟨Z554,Z3921,Z554,Z554⟩,(R u57 Z1232 57),(R u6 Z1921 6),Z2759⟩,⟨⟨(R u71 Z723 71),Z3997,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R u42 Z2140 42) u58 58) u170 170),Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3320,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z947,Z4096,Z947,Z947⟩,(R (R Z1611 u64 64) u160 160),(R (R (R Z2459 u47 47) u64 64) u176 176)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3642,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1103 70),Z1778,Z2657⟩,⟨⟨(R Z601 u5 5),Z3939,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1965 7),Z2783⟩,⟨⟨Z763,Z4015,Z763,Z763⟩,Z1510,(R u60 Z2242 60),Z2886⟩⟩,⟨⟨⟨Z162,Z3380,Z162,Z162⟩,⟨Z984,Z4135,Z984,Z984⟩,Z1628,(R u57 Z2499 57)⟩,⟨⟨(R u42 Z425 42),Z3811,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u71 Z1150 71),Z1839,Z2683⟩,⟨⟨(R u6 Z641 6),Z3955,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u60 Z1394 60),Z2016,Z2806⟩,⟨⟨(R u1 Z800 1),Z4034,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1535,(R (R Z2327 u105 105) u125 125),Z2911⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3443,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1025 u5 5),Z4154,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1661 u161 161),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z501,Z3901,Z501,Z501⟩,Z1187,Z1880,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u70 Z676 70),Z3977,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,Z2054,Z2824⟩,⟨⟨Z875,(R Z4055 u26 26),Z875,Z875⟩,Z1555,(R u42 Z2346 42),(R u122 Z3195 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3299,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,Z4081,Z924,Z924⟩,Z1583,(R u111 (R u107 Z2419 107) 111)⟩,⟨⟨(R u71 Z308 71),Z3550,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1074 6),(R Z1743 u106 106),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z559,Z3925,Z559,Z559⟩,(R u122 Z1308 122),(R u70 Z1935 70),Z2764⟩,⟨⟨(R u111 (R u71 Z730 71) 111),Z4001,(R u111 (R u71 Z730 71) 111),(R u111 (R u71 Z730 71) 111)⟩,Z1484,(R u111 (R u107 Z2203 107) 111),Z2856⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3327,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z4101,Z951,Z951⟩,Z1615,(R u111 Z2465 111)⟩,⟨⟨Z368,Z3649,Z368,Z368⟩,(R u7 Z1116 7),(R u107 Z1786 107),(R u60 Z2661 60)⟩,⟨⟨Z610,Z3943,Z610,Z610⟩,Z1365,(R u7 Z1977 7),Z2787⟩,⟨⟨Z775,Z4019,Z775,Z775⟩,Z1516,(R u107 Z2258 107),Z2896⟩⟩,⟨⟨⟨Z188,Z3386,Z188,Z188⟩,⟨Z990,Z4140,Z990,Z990⟩,Z1634,(R u57 Z2506 57)⟩,⟨⟨Z448,Z3823,Z448,Z448⟩,(R u71 Z1156 71),Z1848,Z2692⟩,⟨⟨(R u6 Z648 6),Z3963,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1403,Z2028,Z2810⟩,⟨⟨(R u1 Z809 1),Z4040,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1539,Z2332,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3470,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1035,Z4160,Z1035,Z1035⟩,(R (R Z1687 u105 105) u113 113),(R u122 Z2581 122)⟩,⟨⟨(R u107 Z507 107),Z3905,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1193,Z1889,Z2730⟩,⟨⟨Z686,Z3981,Z686,Z686⟩,Z1434,Z2062,Z2834⟩,⟨⟨Z884,(R Z4059 u26 26),Z884,Z884⟩,Z1563,Z2359,(R u122 Z3203 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3306,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z929,Z4085,Z929,Z929⟩,Z1587,(R u111 Z2424 111)⟩,⟨⟨(R u71 Z312 71),Z3598,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1089 70),Z1749,Z2648⟩,⟨⟨Z576,Z3929,Z576,Z576⟩,(R u122 Z1315 122),(R u70 Z1946 70),Z2768⟩,⟨⟨Z746,Z4005,Z746,Z746⟩,Z1496,Z2223,Z2862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3353,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z972 u148 148),Z4107,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1620,(R u111 Z2471 111)⟩,⟨⟨(R u1 Z379 1),Z3665,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1127 7),Z1812,(R u60 Z2665 60)⟩,⟨⟨Z619,(R Z3947 u26 26),Z619,Z619⟩,(R Z1373 u123 123),(R u71 Z1994 71),Z2792⟩,⟨⟨Z784,Z4025,Z784,Z784⟩,Z1520,(R (R (R Z2299 u47 47) u61 61) u173 173),Z2900⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3413,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z999,Z4145,Z999,Z999⟩,Z1638,Z2547⟩,⟨⟨(R Z469 u106 106),Z3866,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1170,Z1852,(R Z2698 u124 124)⟩,⟨⟨(R Z656 u142 142),Z3967,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1409,Z2037,Z2814⟩,⟨⟨(R u65 Z830 65),Z4044,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1544,(R u42 Z2336 42),(R (R u122 (R Z2998 u106 106) 122) u124 124)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3491,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1043,Z4167,Z1043,Z1043⟩,(R u42 Z1698 42),Z2586⟩,⟨⟨(R u107 Z519 107),Z3909,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1200,(R Z1900 u69 69),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3985,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2081 57),Z2838⟩,⟨⟨Z896,Z4064,Z896,Z896⟩,Z1567,Z2371,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3316 u124 124),Z35,Z35⟩,⟨Z937,Z4090,Z937,Z937⟩,Z1601,Z2435⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3611,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1097 70),(R Z1772 u43 43),(R u60 Z2652 60)⟩,⟨⟨Z580,Z3935,Z580,Z580⟩,Z1339,(R u70 Z1951 70),Z2777⟩,⟨⟨Z755,Z4011,Z755,Z755⟩,(R Z1506 u26 26),(R u60 (R u42 Z2237 42) 60),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3373,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z977 u148 148),Z4112,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1624,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z399 65),Z3691,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),(R Z1825 u164 164),Z2676⟩,⟨⟨(R Z628 u69 69),Z3951,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u60 Z1384 60),(R u111 (R u71 Z2002 71) 111),Z2801⟩,⟨⟨Z790,Z4030,Z790,Z790⟩,Z1531,(R u111 Z2304 111),Z2907⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3424,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1003,Z4149,Z1003,Z1003⟩,(R u1 Z1647 1),Z2554⟩,⟨⟨Z480,Z3897,Z480,Z480⟩,Z1178,Z1869,Z2706⟩,⟨⟨(R u70 Z668 70),Z3971,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1418,Z2045,Z2819⟩,⟨⟨Z849,(R Z4049 u26 26),Z849,Z849⟩,Z1549,(R u42 Z2341 42),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3501,(R u7 Z292 7),(R u7 Z292 7)⟩,(R Z1053 u69 69),(R u42 Z1707 42),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z550 u140 140),Z3913,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1210,(R u6 Z1914 6),Z2753⟩,⟨⟨(R u71 Z714 71),Z3989,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,(R u42 Z2126 42),Z2844⟩,⟨⟨Z902,Z4070,Z902,Z902⟩,Z1572,(R u111 Z2410 111),(R u111 Z3245 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3293,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z916,Z4076,Z916,Z916⟩,Z1579,(R u111 (R u107 Z2415 107) 111)⟩,⟨⟨(R u71 Z301 71),Z3545,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1069 6),Z1725,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z555,Z3922,Z555,Z555⟩,(R u57 Z1234 57),(R u6 Z1923 6),Z2760⟩,⟨⟨(R u71 Z726 71),Z3998,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R u42 Z2141 42) u58 58) u170 170),Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3321,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z948,Z4097,Z948,Z948⟩,(R (R Z1612 u64 64) u160 160),(R (R (R Z2460 u47 47) u64 64) u176 176)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3644,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1105,(R u107 Z1780 107),(R u60 Z2658 60)⟩,⟨⟨(R Z602 u5 5),Z3940,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1968 7),Z2784⟩,⟨⟨Z769,(R Z4016 u26 26),Z769,Z769⟩,Z1511,(R u60 Z2243 60),Z2890⟩⟩,⟨⟨⟨Z163,Z3382,Z163,Z163⟩,⟨Z986,Z4136,Z986,Z986⟩,Z1630,(R u57 Z2502 57)⟩,⟨⟨(R u42 Z428 42),Z3816,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u71 Z1152 71),Z1841,Z2685⟩,⟨⟨(R u6 Z642 6),Z3956,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u60 Z1395 60),Z2019,Z2807⟩,⟨⟨(R u1 Z804 1),Z4035,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1536,Z2329,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3445,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1027 u5 5),Z4156,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1670 65),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z503,Z3902,Z503,Z503⟩,Z1189,Z1881,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u70 Z677 70),Z3978,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1429,Z2059,Z2829⟩,⟨⟨Z876,(R Z4056 u26 26),Z876,Z876⟩,Z1560,(R u42 Z2348 42),(R u122 Z3196 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3300,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z925,Z4082,Z925,Z925⟩,Z1584,(R u111 (R u107 Z2420 107) 111)⟩,⟨⟨(R u71 Z309 71),Z3555,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1076 6),(R Z1744 u106 106),(R Z2645 u123 123)⟩,⟨⟨Z564,Z3926,Z564,Z564⟩,(R u122 Z1310 122),(R u70 Z1938 70),Z2765⟩,⟨⟨(R u111 (R u71 Z732 71) 111),Z4002,(R u111 (R u71 Z732 71) 111),(R u111 (R u71 Z732 71) 111)⟩,Z1485,(R u107 Z2205 107),Z2857⟩⟩,⟨⟨⟨Z88,Z3328,Z88,Z88⟩,⟨Z952,Z4104,Z952,Z952⟩,Z1616,(R u111 Z2468 111)⟩,⟨⟨(R u1 Z370 1),Z3651,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1118 7),(R u107 Z1789 107),(R u60 Z2662 60)⟩,⟨⟨Z612,Z3944,Z612,Z612⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1988 71),Z2788⟩,⟨⟨Z777,Z4020,Z777,Z777⟩,Z1517,Z2267,Z2897⟩⟩,⟨⟨⟨Z189,Z3388,Z189,Z189⟩,⟨Z995,Z4141,Z995,Z995⟩,Z1635,Z2541⟩,⟨⟨Z450,Z3824,Z450,Z450⟩,Z1158,Z1849,(R Z2694 u124 124)⟩,⟨⟨(R u6 Z650 6),Z3964,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1404,Z2033,Z2811⟩,⟨⟨(R Z814 u145 145),Z4041,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1540,Z2333,(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3472,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,Z4161,Z1037,Z1037⟩,Z1693,(R u122 Z2582 122)⟩,⟨⟨(R u107 Z510 107),Z3906,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1194,Z1890,Z2736⟩,⟨⟨(R u7 Z688 7),Z3982,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1439,(R u57 (R u42 Z2070 42) 57),Z2835⟩,⟨⟨Z886,(R Z4061 u26 26),Z886,Z886⟩,Z1564,Z2363,(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3310,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z931,Z4086,Z931,Z931⟩,Z1590,(R u111 (R u107 Z2425 107) 111)⟩,⟨⟨(R u71 Z313 71),Z3602,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1091 70),Z1752,(R u60 Z2649 60)⟩,⟨⟨Z577,Z3930,Z577,Z577⟩,(R Z1316 u89 89),(R u70 Z1947 70),Z2770⟩,⟨⟨Z749,Z4006,Z749,Z749⟩,Z1497,(R u42 Z2234 42),Z2863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3357,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z973 u148 148),Z4108,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1621,Z2472⟩,⟨⟨(R u1 Z385 1),Z3670,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1129 7),(R Z1820 u164 164),Z2666⟩,⟨⟨Z622,(R Z3948 u26 26),Z622,Z622⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1997 71),Z2793⟩,⟨⟨Z786,Z4026,Z786,Z786⟩,Z1522,(R (R (R Z2300 u47 47) u61 61) u173 173),Z2902⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3415,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1000,Z4146,Z1000,Z1000⟩,Z1639,Z2548⟩,⟨⟨(R Z472 u106 106),Z3868,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1172,Z1860,(R Z2699 u124 124)⟩,⟨⟨(R u70 Z661 70),Z3968,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1412,Z2038,Z2815⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4046,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1545,Z2337,Z3158⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3495,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1045,(R u42 Z1701 42),(R Z2590 u113 113)⟩,⟨⟨Z521,Z3910,Z521,Z521⟩,Z1202,(R Z1902 u69 69),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3986,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2083 57),Z2839⟩,⟨⟨Z897,Z4065,Z897,Z897⟩,Z1569,(R Z2380 u106 106),(R (R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3317,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z939,Z4093,Z939,Z939⟩,(R Z1608 u160 160),Z2450⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3613,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1099 70),(R u107 Z1774 107),Z2653⟩,⟨⟨Z590,Z3936,Z590,Z590⟩,(R (R Z1344 u59 59) u155 155),Z1952,Z2780⟩,⟨⟨Z758,Z4012,Z758,Z758⟩,(R Z1507 u26 26),(R u60 (R u42 Z2239 42) 60),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3375,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z4132,Z978,Z978⟩,Z1625,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z405 65),Z3696,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),Z1828,Z2677⟩,⟨⟨(R Z630 u69 69),Z3952,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u60 Z1385 60),(R u71 Z2003 71),Z2803⟩,⟨⟨Z792,Z4031,Z792,Z792⟩,Z1532,(R u111 Z2306 111),Z2908⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3425,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,Z4151,Z1004,Z1004⟩,(R u1 Z1650 1),Z2560⟩,⟨⟨Z486,Z3898,Z486,Z486⟩,Z1181,(R Z1874 u5 5),Z2707⟩,⟨⟨(R u70 Z670 70),Z3972,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1423 u124 124),Z2048,Z2820⟩,⟨⟨Z858,(R Z4050 u26 26),Z858,Z858⟩,Z1550,(R u42 Z2342 42),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3505,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1057,(R u42 Z1710 42),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z551 u140 140),Z3914,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1212,(R u6 Z1915 6),Z2754⟩,⟨⟨(R u71 Z717 71),Z3990,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1476 u89 89) u125 125),(R u42 Z2128 42),Z2845⟩,⟨⟨Z903,Z4071,Z903,Z903⟩,Z1573,(R u111 Z2411 111),(R u111 Z3247 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3294,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z919,Z4077,Z919,Z919⟩,Z1581,(R u111 Z2416 111)⟩,⟨⟨(R u71 Z302 71),Z3546,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1071 6),Z1731,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z556,Z3923,Z556,Z556⟩,(R u57 Z1235 57),(R u6 Z1924 6),Z2761⟩,⟨⟨(R u111 (R u71 Z727 71) 111),Z3999,(R u111 (R u71 Z727 71) 111),(R u111 (R u71 Z727 71) 111)⟩,Z1481,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2853⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3323,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z949,Z4098,Z949,Z949⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3645,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1110,(R u107 Z1783 107),Z2659⟩,⟨⟨Z607,Z3941,Z607,Z607⟩,Z1354,(R u7 Z1971 7),Z2785⟩,⟨⟨Z771,Z4017,Z771,Z771⟩,Z1512,(R u107 Z2254 107),Z2891⟩⟩,⟨⟨⟨Z164,Z3384,Z164,Z164⟩,⟨Z987,Z4138,Z987,Z987⟩,Z1631,(R u57 Z2503 57)⟩,⟨⟨(R u42 Z434 42),Z3817,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u71 Z1153 71),Z1846,Z2686⟩,⟨⟨(R u6 Z644 6),Z3961,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1396 u26 26),Z2022,Z2808⟩,⟨⟨(R u1 Z806 1),Z4036,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1537,(R u42 Z2330 42),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3446,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1032,Z4157,Z1032,Z1032⟩,(R u65 Z1673 65),(R u122 Z2578 122)⟩,⟨⟨(R u107 Z504 107),Z3903,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1190,Z1884,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u70 Z679 70),Z3979,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1430,Z2060,Z2830⟩,⟨⟨Z880,(R Z4057 u26 26),Z880,Z880⟩,Z1561,Z2357,(R u122 Z3197 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3304,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,Z4083,Z926,Z926⟩,Z1585,(R u111 (R u107 Z2421 107) 111)⟩,⟨⟨(R u71 Z310 71),Z3559,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1077 6),(R Z1745 u106 106),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z574,Z3927,Z574,Z574⟩,Z1312,(R u70 Z1941 70),Z2766⟩,⟨⟨Z739,Z4003,Z739,Z739⟩,Z1490,(R u111 (R u107 Z2214 107) 111),Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3351,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z957,Z4105,Z957,Z957⟩,Z1617,(R u111 Z2469 111)⟩,⟨⟨(R u1 Z373 1),Z3661,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1120 7),Z1795,Z2663⟩,⟨⟨Z616,Z3945,Z616,Z616⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1991 71),Z2790⟩,⟨⟨Z778,Z4023,Z778,Z778⟩,Z1518,Z2276,Z2898⟩⟩,⟨⟨⟨Z190,Z3390,Z190,Z190⟩,⟨Z996,Z4142,Z996,Z996⟩,Z1636,Z2542⟩,⟨⟨Z453,Z3825,Z453,Z453⟩,Z1163,Z1850,(R Z2695 u124 124)⟩,⟨⟨(R u6 Z651 6),Z3965,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1406,Z2034,Z2812⟩,⟨⟨(R u65 Z821 65),Z4042,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1541,(R u42 Z2334 42),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3488,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4163,Z1039,Z1039⟩,(R u42 Z1695 42),Z2583⟩,⟨⟨(R u107 Z513 107),(R Z3907 u26 26),(R u107 Z513 107),(R u107 Z513 107)⟩,Z1196,Z1892,Z2742⟩,⟨⟨(R u7 Z691 7),(R Z3983 u26 26),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1440,(R u57 (R u42 Z2072 42) 57),Z2836⟩,⟨⟨Z889,(R Z4062 u26 26),Z889,Z889⟩,Z1565,Z2365,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3311 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z933,Z4088,Z933,Z933⟩,Z1595,(R u111 (R u107 Z2427 107) 111)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3603,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1093 70),Z1758,Z2650⟩,⟨⟨Z578,Z3931,Z578,Z578⟩,Z1322,(R u70 Z1949 70),Z2771⟩,⟨⟨Z751,Z4007,Z751,Z751⟩,(R Z1502 u26 26),(R u60 (R u42 Z2235 42) 60),Z2869⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3359,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z975 u148 148),Z4109,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1622,Z2476⟩,⟨⟨(R Z391 u137 137),Z3689,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1130 7),(R Z1823 u164 164),(R u60 Z2667 60)⟩,⟨⟨Z625,Z3949,Z625,Z625⟩,Z1375,(R u111 (R u71 Z1999 71) 111),Z2794⟩,⟨⟨Z787,Z4027,Z787,Z787⟩,Z1523,(R (R Z2301 u61 61) u173 173),Z2903⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3417,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1001,Z4147,Z1001,Z1001⟩,Z1640,Z2551⟩,⟨⟨Z474,Z3895,Z474,Z474⟩,Z1174,Z1863,Z2700⟩,⟨⟨(R u70 Z664 70),Z3969,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1413,Z2040,Z2817⟩,⟨⟨Z845,Z4047,Z845,Z845⟩,Z1546,Z2339,Z3178⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3498,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1048,(R u42 Z1704 42),Z2594⟩,⟨⟨Z527,Z3911,Z527,Z527⟩,Z1204,Z1905,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3987,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1454 u61 61) u157 157),(R u42 Z2122 42),Z2841⟩,⟨⟨Z898,Z4068,Z898,Z898⟩,Z1570,(R Z2381 u106 106),(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3318,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z942,Z4094,Z942,Z942⟩,(R (R Z1609 u64 64) u160 160),(R (R (R Z2456 u47 47) u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3635,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1100 70),Z1775,(R u60 Z2655 60)⟩,⟨⟨Z596,Z3937,Z596,Z596⟩,(R (R Z1345 u59 59) u155 155),Z1958,Z2781⟩,⟨⟨Z760,Z4013,Z760,Z760⟩,Z1508,(R u60 Z2240 60),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨Z141,Z3376,Z141,Z141⟩,⟨Z979,Z4133,Z979,Z979⟩,Z1626,(R u57 Z2496 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3756,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1146 71),Z1835,Z2679⟩,⟨⟨Z633,Z3953,Z633,Z633⟩,Z1392,(R u111 (R u71 Z2004 71) 111),Z2804⟩,⟨⟨(R u1 Z795 1),(R Z4032 u26 26),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1533,Z2311,Z2909⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3427,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1013,Z4152,Z1013,Z1013⟩,(R u1 Z1653 1),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z496 u43 43),Z3899,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1184,(R Z1875 u5 5),Z2710⟩,⟨⟨(R u70 Z673 70),Z3975,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1425 u124 124),Z2049,Z2821⟩,⟨⟨(R Z866 u26 26),(R Z4051 u26 26),(R Z866 u26 26),(R Z866 u26 26)⟩,Z1552,Z2343,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3517,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1063 6),Z1716,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z552 u140 140),Z3915,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u57 Z1229 57),(R u6 Z1918 6),Z2755⟩,⟨⟨(R u71 Z720 71),Z3991,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1477 u89 89) u125 125),(R u42 Z2135 42),Z2846⟩,⟨⟨Z905,Z4072,Z905,Z905⟩,Z1575,(R u111 Z2412 111),(R u111 Z3257 111)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438093 ok2438093)
