import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2472480 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424627) (lf 155653) (lf 155653)) (lf 1400875) (lf 7449862223) (lf 7449960551)) (node (node (lf 1695919) (lf 12482723847) (lf 1695919) (lf 1695919)) (lf 132503030849709) (lf 53332555817037) (lf 139104127525053)) (node (node (lf 10604478619) (lf 128654135607336) (lf 10604478619) (lf 10604478619)) (lf 11584834534455804051498) (lf 106993846205060452603936802) (lf 3244315)) (node (lf 11208532131) (lf 1613893) (lf 16712016041) (lf 3293515))) (node (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (lf 3288703019) (lf 14027448525) (lf 1080995317913796782)) (node (node (lf 10109040946669330530323) (lf 16644104312) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 29140480991253) (lf 105181121531399715726917660) (lf 141304157634800)) (node (node (lf 12684894365) (lf 123157785346106) (lf 12684894365) (lf 12684894365)) (lf 33539064504349) (lf 129757943210180) (lf 3375401)) (node (lf 99517145063587) (lf 14027382981) (lf 1941613) (lf 3391835))) (node (node (node (lf 237585) (lf 11274616837) (lf 237585) (lf 237585)) (lf 12684992677) (lf 12544200349672429617172) (lf 141303419363561)) (node (node (lf 10256524826167014998022) (lf 15033573472) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12819308711) (lf 53332690051161) (lf 3514795)) (node (node (lf 12819112095) (lf 15301640282) (lf 12819112095) (lf 12819112095)) (lf 139100906021021) (lf 1071984270166769830) (lf 3309875)) (node (lf 10846892702916925472774) (lf 12175256455500821782594) (lf 68726792429613) (lf 3375461))) (node (node (node (lf 253969) (lf 15704342533) (lf 253969) (lf 253969)) (lf 16040468655) (lf 15101272217) (lf 1693419987324829752)) (node (node (lf 84628054252200188107210760) (lf 10201235480) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 8120639529) (lf 123710025113761) (lf 3293455)) (node (node (lf 123705863954589) (lf 138553766936676) (lf 123705863954589) (lf 123705863954589)) (lf 12819325087) (lf 128108608659625) (lf 3440961)) (node (lf 26940786647049) (lf 13758980293) (lf 139104396091597) (lf 3178861)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (lf 10994520702001000833058) (lf 13893198023) (lf 7449960495)) (node (node (lf 270353) (lf 737287) (lf 270353) (lf 270353)) (lf 3959857203) (lf 68725718605909) (lf 139104060407996)) (node (node (lf 6241361947) (lf 102266661453876) (lf 6241361947) (lf 6241361947)) (lf 11584834533905444192282) (lf 59930162520101) (lf 3522845)) (node (lf 1351717) (lf 55531042086981) (lf 61030211084331) (lf 3260753))) (node (node (node (lf 188423) (lf 3539325) (lf 188423) (lf 188423)) (lf 3288703013) (lf 15101206733) (lf 1974385)) (node (node (lf 46731190509587) (lf 10201735192) (lf 46731190509587) (lf 46731190509587)) (lf 11363464596172608782356) (lf 138553297830044) (lf 3162371)) (node (node (lf 14832607389) (lf 131953878499386) (lf 14832607389) (lf 14832607389)) (lf 4094074925) (lf 1062977070777794724) (lf 3522857)) (node (lf 125906229436579) (lf 15637995657) (lf 62129722712109) (lf 3277149))) (node (node (node (lf 630813) (lf 12482723845) (lf 630813) (lf 630813)) (lf 3288719399) (lf 1630359) (lf 9445818464107210014896)) (node (node (lf 10671562903) (lf 15436226662) (lf 10671562903) (lf 10671562903)) (lf 12752191638) (lf 53332690018337) (lf 3211529)) (node (node (lf 12819095703) (lf 16643981402) (lf 12819095703) (lf 12819095703)) (lf 1135011022429913260) (lf 66527500755045) (lf 3473717)) (node (lf 127004935774371) (lf 1679437) (lf 132507057873125) (lf 3506533))) (node (node (node (lf 647175) (lf 16643981317) (lf 647175) (lf 647175)) (lf 12819226791) (lf 16711950553) (lf 136904768684216)) (node (node (lf 7969714099905612644488) (lf 126454038577176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416622745) (lf 8302034753247350751392) (lf 3178773)) (node (node (lf 1008894837821505680) (lf 138553901154406) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228325409) (lf 16712016103) (lf 3391811)) (node (lf 89462576903014139050622984) (lf 14832738501) (lf 8855504637150434525356) (lf 3342701)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (lf 129205167038635) (lf 16040714439) (lf 132507192090855)) (node (node (lf 1319057) (lf 15301640199) (lf 1319057) (lf 1319057)) (lf 3959840787) (lf 53332555767885) (lf 901182)) (node (node (lf 4093878293) (lf 125356405981236) (lf 4093878293) (lf 4093878293)) (lf 103366643761306) (lf 57731139018789) (lf 3178789)) (node (lf 29140078370853) (lf 125358017388676) (lf 13355938164705535475786) (lf 3424597))) (node (node (node (lf 1237127) (lf 1089543) (lf 1237127) (lf 1237127)) (lf 7315234853) (lf 51133264076869) (lf 13577312605488510992464)) (node (node (lf 46732801155093) (lf 12080783412) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447589) (lf 6510338079) (lf 3227907)) (node (node (lf 6375612447) (lf 15033172052) (lf 6375612447) (lf 6375612447)) (lf 8389107741) (lf 13208364209916567371814) (lf 3309867)) (node (lf 125906229502117) (lf 1044953874094915720) (lf 68726792478797) (lf 3342687))) (node (node (node (lf 1679505) (lf 737285) (lf 1679505) (lf 1679505)) (lf 4228243499) (lf 66526963769429) (lf 9445818463007429755056)) (node (node (lf 48930482233367) (lf 16107315312) (lf 48930482233367) (lf 48930482233367)) (lf 1515577) (lf 12986944728738600517712) (lf 3244301)) (node (node (lf 1318945) (lf 128657893703776) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 66527500754985) (lf 3391803)) (node (lf 11745419427) (lf 7315497035) (lf 139104127639781) (lf 3424615))) (node (node (node (lf 1302673) (lf 1187847) (lf 1302673) (lf 1302673)) (lf 3288719401) (lf 52233044189259) (lf 208915598770268)) (node (node (lf 1269787) (lf 138548666662936) (lf 1269787) (lf 1269787)) (lf 16711622809) (lf 7181475939) (lf 3227927)) (node (node (lf 3422855203) (lf 136355548954736) (lf 3422855203) (lf 3422855203)) (lf 1441185969646010400) (lf 16175145189) (lf 3227973)) (node (lf 89464347826477860678565896) (lf 5436465227) (lf 62129856929895) (lf 3375473)))) (node (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (lf 129205167022243) (lf 62128917192783) (lf 132507192058031)) (node (node (lf 1812111379) (lf 15704580202) (lf 1812111379) (lf 1812111379)) (lf 31339638579237) (lf 68725987057693) (lf 141304224751857)) (node (node (lf 10537361557) (lf 136351522422836) (lf 10537361557) (lf 10537361557)) (lf 4094124077) (lf 13134550210374361710628) (lf 3211559)) (node (lf 88253503491431971867082756) (lf 1695943) (lf 130857723322538) (lf 3178841))) (node (node (node (lf 9739988966106397196292) (lf 1089553) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12684992683) (lf 1531274456747122756) (lf 13577312605488242360368)) (node (node (lf 99516339658901) (lf 1187924) (lf 99516339658901) (lf 99516339658901)) (lf 103366442524820) (lf 15101321423) (lf 3350935)) (node (node (lf 6375596055) (lf 16107044948) (lf 6375596055) (lf 6375596055)) (lf 103916399665325) (lf 131407277777063) (lf 3309873)) (node (lf 8412526040113757855876) (lf 58829979623499) (lf 62129722662957) (lf 3490145))) (node (node (node (lf 1417373) (lf 15301640197) (lf 1417373) (lf 1417373)) (lf 7449600047) (lf 1549291054346960920) (lf 206716307046488)) (node (node (lf 48930482233353) (lf 16912621692) (lf 48930482233353) (lf 48930482233353)) (lf 31339638497305) (lf 123710025212121) (lf 3162383)) (node (node (lf 2214830105) (lf 126459138850916) (lf 2214830105) (lf 2214830105)) (lf 516127) (lf 66528037642281) (lf 3178813)) (node (lf 8486285992611741450374) (lf 6241755205) (lf 139104127639725) (lf 3391851))) (node (node (node (lf 1433735) (lf 11274616839) (lf 1433735) (lf 1433735)) (lf 62125695672361) (lf 1558296054712582170) (lf 1711436585126035516)) (node (node (lf 10404224882845128286226) (lf 11275026472) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614182553) (lf 6913024067) (lf 3490073)) (node (lf 6644097059) (lf 5033730115) (lf 15638241449) (lf 3227975)) (node (lf 8560081976655523119240) (lf 6375989323) (lf 62129856897103) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3473779) (lf 548869) (lf 548869)) (lf 58827831877675) (lf 14027448519) (lf 61030076833871)) (node (node (lf 927837191354318982) (lf 12483354682) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849705) (lf 68725987057755) (lf 140754468831452)) (node (node (lf 1286173) (lf 131952670539816) (lf 1286173) (lf 1286173)) (lf 11584834534455804051482) (lf 1876069) (lf 3277083)) (node (lf 11476967587) (lf 46734412128323) (lf 9150666052579048063144) (lf 3342667))) (node (node (node (lf 1351813) (lf 3441021) (lf 1351813) (lf 1351813)) (lf 3020251173) (lf 15101206735) (lf 1080995317913600174)) (node (node (lf 1220629) (lf 16912449543) (lf 1220629) (lf 1220629)) (lf 31339638464533) (lf 139103322218701) (lf 141304157634784)) (node (node (lf 14832378013) (lf 125356808634426) (lf 14832378013) (lf 14832378013)) (lf 68723570860085) (lf 129757943210148) (lf 3408169)) (node (lf 125905424130211) (lf 14564253893) (lf 62129722712165) (lf 3440987))) (node (node (node (lf 368657) (lf 11275378728) (lf 368657) (lf 368657)) (lf 15906218149) (lf 1777863) (lf 141303419347153)) (node (node (lf 1252017190694215686) (lf 15301640209) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 12819308695) (lf 53332690051153) (lf 3547567)) (node (node (lf 10671579287) (lf 15435874394) (lf 10671579287) (lf 10671579287)) (lf 139100905971885) (lf 130857387475110) (lf 3375413)) (node (lf 10847144907794593103878) (lf 12175328513094859710530) (lf 110016382146554406048989228) (lf 3391845))) (node (node (node (lf 385041) (lf 15704563818) (lf 385041) (lf 385041)) (lf 11745452199) (lf 2040025) (lf 140754200363224)) (node (node (lf 84628054252200188107194376) (lf 10201284632) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 8120639513) (lf 141302345474265) (lf 3326223)) (node (node (lf 123705863954585) (lf 128658296356966) (lf 123705863954585) (lf 123705863954585)) (lf 105015844126878) (lf 136905372803303) (lf 3473729)) (node (lf 57727649128485) (lf 14832738507) (lf 139104396091565) (lf 3195245)))) (node (node (node (node (lf 548899) (lf 3375481) (lf 548899) (lf 548899)) (lf 10994736874783114616866) (lf 14966972619) (lf 7449927759)) (node (node (lf 401425) (lf 1106010) (lf 401425) (lf 401425)) (lf 3557187619) (lf 51133398294557) (lf 1153060608667254972)) (node (node (lf 2214830101) (lf 12080283700) (lf 2214830101) (lf 2214830101)) (lf 104466222637226) (lf 55531981545509) (lf 3178785)) (node (lf 29139809902627) (lf 11953868503918561476612) (lf 59930565173323) (lf 3342673))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (lf 4094042157) (lf 132506252353741) (lf 62129856946257)) (node (node (lf 46732801122323) (lf 11274616849) (lf 46732801122323) (lf 46732801122323)) (lf 11363446580124630417428) (lf 1826911) (lf 3187075)) (node (node (lf 1302559) (lf 136351925076026) (lf 1302559) (lf 1302559)) (lf 4094074909) (lf 1892455) (lf 3162411)) (node (lf 99517413531813) (lf 1044953874766020804) (lf 68726792478821) (lf 3342685))) (node (node (node (lf 630829) (lf 12483338298) (lf 630829) (lf 630829)) (lf 4228259887) (lf 14966907031) (lf 8892402629997261095088)) (node (node (lf 1253527) (lf 15704342545) (lf 1253527) (lf 1253527)) (lf 12349390998) (lf 53332689952801) (lf 3227913)) (node (node (lf 14966579351) (lf 16912449626) (lf 14966579351) (lf 14966579351)) (lf 1135011022429913244) (lf 57731273498665) (lf 3506485)) (node (lf 11745435815) (lf 5436448843) (lf 139104396091627) (lf 3539301))) (node (node (node (lf 385055) (lf 16644087928) (lf 385055) (lf 385055)) (lf 16040452263) (lf 15101272217) (lf 1153058409375531192)) (node (node (lf 7969822186296669536392) (lf 128653061865496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16711622837) (lf 9445746397715736690848) (lf 3195157)) (node (node (lf 1335331) (lf 131957099724906) (lf 1335331) (lf 1335331)) (lf 4228259873) (lf 136904835915945) (lf 3490115)) (node (lf 89464347826477860678582308) (lf 15906480325) (lf 9298240007368015970476) (lf 3285391)))) (node (node (node (node (lf 10872733828) (lf 3473785) (lf 10872733828) (lf 10872733828)) (lf 102816082649251) (lf 16040845519) (lf 132507192090831)) (node (node (lf 1450129) (lf 15435874311) (lf 1450129) (lf 1450129)) (lf 11289668610479358230546) (lf 68725987057749) (lf 770110)) (node (node (lf 6241361941) (lf 126455917625396) (lf 6241361941) (lf 6241361941)) (lf 104466155389082) (lf 59930162274341) (lf 3195173)) (node (lf 55528357437477) (lf 1630279) (lf 13355938164705535475754) (lf 3473749))) (node (node (node (lf 1368199) (lf 1106053) (lf 1368199) (lf 1368199)) (lf 7315365933) (lf 51133264076821) (lf 13577312605488510992432)) (node (node (lf 46732801187861) (lf 12482723857) (lf 46732801187861) (lf 46732801187861)) (lf 103915996881045) (lf 6376087631) (lf 3252619)) (node (node (lf 4228112411) (lf 15301640276) (lf 4228112411) (lf 4228112411)) (lf 68723570810925) (lf 13208337187768711561254) (lf 3178801)) (node (lf 6641602578041397330052) (lf 1044953874766020744) (lf 68726792478765) (lf 3375457))) (node (node (node (lf 1286277) (lf 1089626) (lf 1286277) (lf 1286277)) (lf 7449468971) (lf 53332287332377) (lf 811059)) (node (node (lf 48932092846103) (lf 16643981329) (lf 48932092846103) (lf 48932092846103)) (lf 3825639465) (lf 12986944728738600517664) (lf 3260685)) (node (node (lf 2214846493) (lf 131956428636256) (lf 2214846493) (lf 2214846493)) (lf 4228341791) (lf 66528037642341) (lf 3440955)) (node (lf 127005338427555) (lf 5436448837) (lf 130307900350669) (lf 3457383))) (node (node (node (lf 1433745) (lf 1187975) (lf 1433745) (lf 1433745)) (lf 62125695688745) (lf 52233044189211) (lf 208915598770236)) (node (node (lf 50031738724379) (lf 98967321215016) (lf 50031738724379) (lf 50031738724379)) (lf 101716973658265) (lf 6778806339) (lf 3277079)) (node (node (lf 6644080675) (lf 138554572243056) (lf 6644080675) (lf 6644080675)) (lf 1441185969377509408) (lf 132506789388457) (lf 3342661)) (node (lf 97318121808009) (lf 5436465223) (lf 7584211051) (lf 3408241)))) (node (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (lf 837765199746654370) (lf 62128917192781) (lf 131407411994831)) (node (node (lf 3422724115) (lf 16107044871) (lf 3422724115) (lf 3422724115)) (lf 31339638579221) (lf 68725718556749) (lf 141304224751841)) (node (node (lf 12684861595) (lf 138550545711156) (lf 12684861595) (lf 12684861595)) (lf 4094124061) (lf 13134568224772871192612) (lf 3227943)) (node (lf 88255274378863047984037892) (lf 15503843527) (lf 1071986469458493610) (lf 3227993))) (node (node (node (lf 9740061023700435124228) (lf 1187973) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906218155) (lf 1531274456747122708) (lf 13577312604388730732592)) (node (node (lf 85772108734596) (lf 737297) (lf 85772108734596) (lf 85772108734596)) (lf 101167217803412) (lf 15101321375) (lf 3416479)) (node (node (lf 6375858207) (lf 16643981396) (lf 6375858207) (lf 6375858207)) (lf 103916399665309) (lf 130857454854342) (lf 3195187)) (node (lf 1368103) (lf 50033081278531) (lf 68727060930637) (lf 3514795))) (node (node (node (lf 1679517) (lf 15301910628) (lf 1679517) (lf 1679517)) (lf 11879702699) (lf 1549304248956297240) (lf 206716307046456)) (node (node (lf 84626873552489231146975240) (lf 92369177608216) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524279119913) (lf 123710025212113) (lf 3211535)) (node (node (lf 6509830173) (lf 128658162139236) (lf 6509830173) (lf 6509830173)) (lf 4228341807) (lf 132506789404901) (lf 3350935)) (node (lf 1384489) (lf 7315497029) (lf 139104396091621) (lf 3441003))) (node (node (node (lf 1695879) (lf 11275395112) (lf 1695879) (lf 1695879)) (lf 7583703085) (lf 1558297154224209946) (lf 141304224653533)) (node (node (lf 10404368998033204142098) (lf 123156577386536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1116994424494424216) (lf 6913024035) (lf 3522841)) (node (lf 3422904355) (lf 6644342851) (lf 16712081641) (lf 3342663)) (node (lf 8560118005452542083208) (lf 7449731147) (lf 62129856897071) (lf 3539313))))) (node (node (node (node (node (lf 286727) (lf 3506547) (lf 286727) (lf 286727)) (lf 58827831894059) (lf 14966989007) (lf 61030076833839)) (node (node (lf 1187857) (lf 688135) (lf 1187857) (lf 1187857)) (lf 797232803100295312) (lf 53332555816989) (lf 140754468831420)) (node (node (lf 2214830107) (lf 136350717116456) (lf 2214830107) (lf 2214830107)) (lf 11584834534455803985946) (lf 57731139264549) (lf 3440925)) (node (lf 11476983971) (lf 55530505150531) (lf 1925227) (lf 3178833))) (node (node (node (lf 1613957) (lf 3473789) (lf 1613957) (lf 1613957)) (lf 4094009387) (lf 16174948559) (lf 1080995317645164718)) (node (node (lf 29138736029715) (lf 16912539772) (lf 29138736029715) (lf 29138736029715)) (lf 33538661720085) (lf 139103322218653) (lf 141304157569248)) (node (node (lf 12684861589) (lf 126456320278586) (lf 12684861589) (lf 12684861589)) (lf 68723570860077) (lf 127558718357668) (lf 3424553)) (node (lf 99517413499043) (lf 13356277897) (lf 68727060930667) (lf 3490139))) (node (node (node (lf 630801) (lf 12080021509) (lf 630801) (lf 630801)) (lf 15906349229) (lf 1777815) (lf 132507057660081)) (node (node (lf 1252017190627065862) (lf 15302008932) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12819161239) (lf 53332690051105) (lf 3383707)) (node (node (lf 12819095707) (lf 15704342618) (lf 12819095707) (lf 12819095707)) (lf 139100905971869) (lf 1908841) (lf 3391797)) (node (lf 96218610196643) (lf 13826097355) (lf 110016824881924623630434348) (lf 3424613))) (node (node (node (lf 647185) (lf 16107044869) (lf 647185) (lf 647185)) (lf 12819226795) (lf 1777817) (lf 140754200363192)) (node (node (lf 101715094462613) (lf 123155503644696) (lf 101715094462613) (lf 101715094462613)) (lf 66524279021593) (lf 141302345474257) (lf 3490067)) (node (node (lf 123705863938201) (lf 131956831289446) (lf 123705863938201) (lf 123705863938201)) (lf 4228358193) (lf 16175145191) (lf 3522881)) (node (lf 57727112224777) (lf 15906480331) (lf 139104127590605) (lf 3244397)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408249) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318609451) (lf 16040714443) (lf 7449927727)) (node (node (lf 663569) (lf 15033171975) (lf 663569) (lf 663569)) (lf 3557187603) (lf 68725718605901) (lf 7449862207)) (node (node (lf 4093911069) (lf 12080332852) (lf 4093911069) (lf 4093911069)) (lf 104466222637210) (lf 59930430971973) (lf 3277089)) (node (lf 55528088969251) (lf 11953940561512599404548) (lf 59930565173291) (lf 3375445))) (node (node (node (lf 581639) (lf 57349) (lf 581639) (lf 581639)) (lf 7315267629) (lf 16175079633) (lf 62129856946225)) (node (node (lf 29139004497941) (lf 11275477032) (lf 29139004497941) (lf 29139004497941)) (lf 11363464594523139899412) (lf 6510338139) (lf 3195139)) (node (node (lf 2214846491) (lf 138550948364346) (lf 2214846491) (lf 2214846491)) (lf 8389107765) (lf 61029942616163) (lf 3195179)) (node (lf 125905692598437) (lf 972891882010476680) (lf 59930565189709) (lf 3277151))) (node (node (node (lf 9887797121271134814212) (lf 688133) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449485359) (lf 122060287819926) (lf 9445818464107209818288)) (node (node (lf 1302679) (lf 15704662122) (lf 1302679) (lf 1302679)) (lf 104465954029718) (lf 53332555800609) (lf 3178765)) (node (node (lf 14966841503) (lf 125359358771296) (lf 14966841503) (lf 14966841503)) (lf 1135011022429847708) (lf 66528037642343) (lf 3522869)) (node (lf 127005338443943) (lf 5167996997) (lf 132507057873101) (lf 3359079))) (node (node (node (lf 647199) (lf 16912449541) (lf 647199) (lf 647199)) (lf 16040583343) (lf 136904298930329) (lf 2072701)) (node (node (lf 7969822190145161576584) (lf 131951596797976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416524441) (lf 9445746396616225063072) (lf 3227925)) (node (node (lf 2617548835) (lf 136355146301546) (lf 2617548835) (lf 2617548835)) (lf 4094042145) (lf 15638257833) (lf 3178821)) (node (lf 89464347826474012186542088) (lf 15906611405) (lf 9298240007367613317292) (lf 3309935)))) (node (node (node (node (lf 1089541) (lf 3506553) (lf 1089541) (lf 1089541)) (lf 129204361715875) (lf 8781650092566125297862) (lf 132507192090799)) (node (node (lf 1712273) (lf 15436144742) (lf 1712273) (lf 1712273)) (lf 1482805) (lf 53332555767837) (lf 7382745150)) (node (node (lf 6241624093) (lf 128654940913716) (lf 6241624093) (lf 6241624093)) (lf 1548349) (lf 13134568226422340206660) (lf 3227941)) (node (lf 55528894308389) (lf 1468216364241534982) (lf 13355938164155175485482) (lf 3490133))) (node (node (node (lf 1630343) (lf 139269) (lf 1630343) (lf 1630343)) (lf 11879686315) (lf 48933972254741) (lf 111225344864161882050265136)) (node (node (lf 83417800140907063963435012) (lf 12483436602) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846777897163456660) (lf 6376087583) (lf 3260675)) (node (node (lf 6375596059) (lf 15435874388) (lf 6375596059) (lf 6375596059)) (lf 68723570810909) (lf 13208364209916567142438) (lf 3211569)) (node (lf 8412490009117514285188) (lf 1044953874766004360) (lf 68727060930661) (lf 3408225))) (node (node (node (lf 1417349) (lf 15033171973) (lf 1417349) (lf 1417349)) (lf 4228243495) (lf 66526426865689) (lf 24831082546)) (node (node (lf 48930482233365) (lf 16644186232) (lf 48930482233365) (lf 48930482233365)) (lf 3825639449) (lf 12986944728738332016672) (lf 3293453)) (node (node (lf 2214846489) (lf 136354475212896) (lf 2214846489) (lf 2214846489)) (lf 516155) (lf 62129454227497) (lf 3506491)) (node (lf 15503515811) (lf 6241787981) (lf 130307900350637) (lf 3539303))) (node (node (node (lf 1695889) (lf 10200743943) (lf 1695889) (lf 1695889)) (lf 7583703087) (lf 1558297154291458122) (lf 208915598639164)) (node (node (lf 50031738740763) (lf 102265856147496) (lf 50031738740763) (lf 50031738740763)) (lf 136901614280873) (lf 6778806307) (lf 3408153)) (node (node (lf 2886000675) (lf 138555109113976) (lf 2886000675) (lf 2886000675)) (lf 1441184869865881632) (lf 16712016101) (lf 3162439)) (node (lf 101716705222793) (lf 6376005711) (lf 62129856929839) (lf 3441009)))) (node (node (node (node (lf 565253) (lf 3375485) (lf 565253) (lf 565253)) (lf 1053937981860438178) (lf 12396644407632502292496) (lf 131407411994799)) (node (node (lf 3422740499) (lf 16107233392) (lf 3422740499) (lf 3422740499)) (lf 33538661834789) (lf 68725718556701) (lf 141304224686305)) (node (node (lf 14832345243) (lf 12482936890) (lf 14832345243) (lf 14832345243)) (lf 8389107771) (lf 13134568226422339960868) (lf 3309863)) (node (lf 88255274414894044026257412) (lf 1892551) (lf 129758144315562) (lf 3277145))) (node (node (node (lf 11342651529) (lf 10200743941) (lf 11342651529) (lf 11342651529)) (lf 11879686309) (lf 1531272257522401300) (lf 141303419363565)) (node (node (lf 98966516703364) (lf 1187930) (lf 98966516703364) (lf 98966516703364)) (lf 103366241058964) (lf 123160269275294) (lf 3449251)) (node (node (lf 10805829787) (lf 16912449620) (lf 10805829787) (lf 10805829787)) (lf 139100906021045) (lf 130857454854310) (lf 3227955)) (node (lf 56627600613411) (lf 58829979639883) (lf 68727060930605) (lf 3539297))) (node (node (node (lf 1679533) (lf 15435874309) (lf 1679533) (lf 1679533)) (lf 11879702695) (lf 1843417) (lf 206716306915384)) (node (node (lf 84628054252200188107210772) (lf 98966247473176) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279119897) (lf 141302345490653) (lf 3244303)) (node (node (lf 6509830169) (lf 131956697071716) (lf 6509830169) (lf 6509830169)) (lf 4228341791) (lf 136904835916005) (lf 3375425)) (node (lf 26940786663461) (lf 7315628109) (lf 132507057823949) (lf 3457387))) (node (node (node (lf 1433759) (lf 12080021511) (lf 1433759) (lf 1433759)) (lf 7583703081) (lf 1810525) (lf 141304224653501)) (node (node (lf 10404369013426501148690) (lf 125355600674856) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1531963) (lf 7181459523) (lf 3162395)) (node (lf 6644129827) (lf 5033746499) (lf 136905372803241) (lf 3162443)) (node (lf 8560118009301034123400) (lf 6375989319) (lf 7584211023) (lf 3359091))))) (node (node (node (node (node (lf 286739) (lf 3539315) (lf 286739) (lf 286739)) (lf 58827831861283) (lf 16040730831) (lf 7449960527)) (node (node (lf 139273) (lf 1106004) (lf 139273) (lf 139273)) (lf 1080961229026328720) (lf 51133398294605) (lf 140754468700348)) (node (node (lf 1946378261) (lf 138549740404776) (lf 1946378261) (lf 1946378261)) (lf 11584825526706189451290) (lf 59930162520133) (lf 3490077)) (node (lf 93469629776035) (lf 55531042021443) (lf 61030211084387) (lf 3211601))) (node (node (node (lf 73735) (lf 3506557) (lf 73735) (lf 73735)) (lf 7315234859) (lf 132506252353743) (lf 1076488969238724782)) (node (node (lf 46730922074131) (lf 10200743953) (lf 46730922074131) (lf 46730922074131)) (lf 11363464596172608782372) (lf 123160135041180) (lf 141303889133792)) (node (node (lf 14832345237) (lf 128655343566906) (lf 14832345237) (lf 14832345237)) (lf 68723570860061) (lf 129757741613220) (lf 3457321)) (node (lf 125905692565667) (lf 14027382921) (lf 62129722712141) (lf 3178845))) (node (node (node (lf 368669) (lf 12080685108) (lf 368669) (lf 368669)) (lf 3288719403) (lf 1826967) (lf 9445818464107210014928)) (node (node (lf 10671562903) (lf 15435874321) (lf 10671562903) (lf 10671562903)) (lf 12752191654) (lf 53332690018385) (lf 3178761)) (node (node (lf 14966579355) (lf 16107044954) (lf 14966579355) (lf 14966579355)) (lf 851282596235411612) (lf 62129454243941) (lf 3424565)) (node (lf 11342766243) (lf 15705145547) (lf 110016824868412175078228012) (lf 3457381))) (node (node (node (lf 253959) (lf 16107217008) (lf 253959) (lf 253959)) (lf 16040452267) (lf 16711884953) (lf 140754200232120)) (node (node (lf 6789122479188201341064) (lf 125354526933016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416622761) (lf 9445746397716005191888) (lf 3522835)) (node (node (lf 725166411895472272) (lf 136354877866086) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228358177) (lf 132506789404841) (lf 3547567)) (node (lf 57727649128457) (lf 14027432133) (lf 139104127590573) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 14966972615) (lf 110620845065368920025317422)) (node (node (lf 1187977) (lf 15033491552) (lf 1187977) (lf 1187977)) (lf 3959840803) (lf 68725718605853) (lf 901214)) (node (node (lf 6241394717) (lf 123157382692916) (lf 6241394717) (lf 6241394717)) (lf 855787295844155546) (lf 59930430971941) (lf 3359011)) (node (lf 55528894275619) (lf 15369609413) (lf 61030076801067) (lf 3391829))) (node (node (node (lf 1122439) (lf 1105925) (lf 1122439) (lf 1122439)) (lf 4094009381) (lf 8855446076609906966672) (lf 62129856716849)) (node (node (lf 46731190542357) (lf 12080021521) (lf 46731190542357) (lf 46731190542357)) (lf 11363464596172608667668) (lf 6510338127) (lf 3219847)) (node (node (lf 4228128799) (lf 737364) (lf 4228128799) (lf 4228128799)) (lf 8389107757) (lf 13208364209916567371846) (lf 3244331)) (node (lf 125906229469349) (lf 1044949476048404616) (lf 59930565189677) (lf 3318163))) (node (node (node (lf 1286289) (lf 1089620) (lf 1286289) (lf 1286289)) (lf 3154468903) (lf 1777753) (lf 9445818464106941382832)) (node (node (lf 1253401) (lf 16107044881) (lf 1253401) (lf 1253401)) (lf 12752044182) (lf 53332555735073) (lf 3195149)) (node (node (lf 8191210140627843104918) (lf 126458870415456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1135011022027194524) (lf 62129454243881) (lf 3359035)) (node (lf 15503532199) (lf 6241755211) (lf 132507057873069) (lf 3408231))) (node (node (node (lf 9961593105864873607174) (lf 16912523388) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 16711884953) (lf 68726792364093)) (node (node (lf 7969822190145161560200) (lf 136349643374616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16711622825) (lf 6913040483) (lf 3277077)) (node (node (lf 2885984291) (lf 138554169589866) (lf 2885984291) (lf 2885984291)) (lf 1441185969646010416) (lf 136905372803301) (lf 3195205)) (node (lf 89464347826477860678582280) (lf 1695823) (lf 1957999) (lf 3342703)))) (node (node (node (node (lf 73733) (lf 3539321) (lf 73733) (lf 73733)) (lf 129205167055019) (lf 1712209) (lf 132507192058063)) (node (node (lf 1543675923) (lf 15704342535) (lf 1543675923) (lf 1543675923)) (lf 33538930286643) (lf 68725987057741) (lf 7382745150)) (node (node (lf 85837127663781805736280084) (lf 131953475846196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4094124085) (lf 13134568226422340206628) (lf 3309861)) (node (lf 55528894341157) (lf 1468229558850871302) (lf 130857723322570) (lf 3539285))) (node (node (node (lf 1122313) (lf 1187845) (lf 1122313) (lf 1122313)) (lf 11611234469) (lf 51132995510293) (lf 13577312605488510795824)) (node (node (lf 83418980732527781374738436) (lf 688145) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103366442524836) (lf 12913153249393756454942) (lf 3293443)) (node (node (lf 4228112407) (lf 15704342612) (lf 4228112407) (lf 4228112407)) (lf 95509714816837451367415836) (lf 13208364209366475784230) (lf 3244337)) (node (lf 8412526037914533249156) (lf 1663051) (lf 62129722662989) (lf 3440993))) (node (node (node (lf 1679493) (lf 15033475168) (lf 1679493) (lf 1679493)) (lf 7449468967) (lf 66526963769369) (lf 2039929)) (node (node (lf 48932092846101) (lf 16912449553) (lf 48932092846101) (lf 48932092846101)) (lf 8120639541) (lf 12986944727638820388896) (lf 3326221)) (node (node (lf 6509830175) (lf 138553498501216) (lf 6509830175) (lf 6509830175)) (lf 516143) (lf 66527500738601) (lf 3522875)) (node (lf 15503581351) (lf 7315529805) (lf 139104127639757) (lf 3359083))) (node (node (node (lf 1302663) (lf 10201653272) (lf 1302663) (lf 1302663)) (lf 3288703017) (lf 1558297154291458074) (lf 1711436585126035516)) (node (node (lf 50031738707987) (lf 11274977320) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280857) (lf 7181492323) (lf 3424537)) (node (lf 3422871587) (lf 4765294659) (lf 136904835899561) (lf 3211591)) (node (lf 6789194545579406164104) (lf 7449747535) (lf 7584211047) (lf 3457393)))) (node (node (node (node (lf 1122437) (lf 3391869) (lf 1122437) (lf 1122437)) (lf 1417261) (lf 12396716465226540220432) (lf 1080995317913796814)) (node (node (lf 3422773267) (lf 16643981319) (lf 3422773267) (lf 3422773267)) (lf 33538661834773) (lf 105180088500219139439820828) (lf 141303956250849)) (node (node (lf 10805813397) (lf 12482986042) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 130307766132901) (lf 3326247)) (node (lf 88255274414894044227608580) (lf 15503843527) (lf 130857655943338) (lf 3359067))) (node (node (node (lf 6198790635083801870468) (lf 10201636888) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12685025453) (lf 1531274456545656852) (lf 132507192107217)) (node (node (lf 1237015) (lf 15033171985) (lf 1237015) (lf 1237015)) (lf 846777897163456660) (lf 1843297) (lf 3482023)) (node (node (lf 10805829783) (lf 15033172058) (lf 10805829783) (lf 10805829783)) (lf 139100906021037) (lf 127558852591782) (lf 3277107)) (node (lf 56628003282983) (lf 58829979607107) (lf 68726792429645) (lf 3309923))) (node (node (node (lf 918828892453732484) (lf 15436128358) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819243183) (lf 16711950553) (lf 1693419987324829752)) (node (node (lf 84628054252196339615170568) (lf 102264782405656) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3825541145) (lf 141302345490641) (lf 3260687)) (node (node (lf 87046200935750735069642768) (lf 136354743648356) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12819325103) (lf 15638257893) (lf 3408193)) (node (lf 31339370061863) (lf 14027432139) (lf 132507057823917) (lf 3506539))) (node (node (node (lf 1695903) (lf 12080701492) (lf 1695903) (lf 1695903)) (lf 91882494582086001678942224) (lf 53332555817045) (lf 141304224522429)) (node (node (lf 102815008792731) (lf 126455112319016) (lf 102815008792731) (lf 102815008792731)) (lf 34638710399003) (lf 7181459491) (lf 3195163)) (node (lf 87650737709102135901454371) (lf 11880144576919061954627) (lf 16175145129) (lf 3195211)) (node (lf 8560118009301034107016) (lf 7449731143) (lf 7584210991) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p2472480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b7e2ab865895bb2304249867095b7057456cc35506e12b5e27885ad0712145256ac1e101c52b4e2d5867295a30bac15d4acf89e2168c2a985148d5b206c3564acd82b626964d2806e959708bc1148374932b18c43f8882b13292b2617781fe958f16542c983d107812b1617a81fe958702b41544ac18c0214c255fc2d705120c5c1534abd839e0b3a366c6cd00992aee1a8869095730cb416b8ab78d7a19d24c5c98b101d2ad6058843a93430b7432e46ab8d562682559c98b0f212abe55788149563209c557c6c108751af641186bd101e197235dc6710d76207a556c32d0ce92aae05882a895531454553c98b0f891fb6037860f0dc21ebc3f6469586aa1a523bec8190ef90d2e1f0839086930d2c02c8348954b073c0fe4aa38c32074c29e4aa1936e0f1254fc3e907212a76292885a953720743fec6c50ffa195254cc46b09d52a5e1cd853a952b12ac4174727837607b235fc7270d7e204c32d482f8bde1a3a3a6c74d105e196a549c9b50cb12a4632882610c8d1aee35d880d0cb12a3e0e281fa951b071c1654a8b89720e642264a8990c216ac42c4a8793f2203252dc24100bd294e17b8666949311bc3344a27938a1f02508c85d13c221624fac1bb0a6927be0d785730a4527b60d7857301a317242914001800221a417180d11422197241ac3f514b520be36188168dc7007400c8a268d7301bc35c86e28d670c8c1814001817e1acc000478f8f1e20843da46b3905e005416a82df108a21044e581c70025000623180bf0d66294c09b835100011ace4f6813706a202fc000c82f106a0054000882d06ae031437882cf0d661b7403789f514b2292442e49ed88c6034405f884d13de27b2542c2eb0cd127be00e8019002e057407186f50d761e3c220847f10a11ca62ee805e81a3034443484551099034e361872881a3034c06889ee94930754009472590221c924f7c44f14e1034606980d1017e000441689ef026e031437886b30dba20d4416835700de27d434785fd10ca292434f885493eb12cc42849ef93de27d2541c14d04d20d8a540c2ef0b0219a24f7c9cb05d6113c3348545037620bc00d8017002a27bc42081ed0e4a1af43b08371062a0adc0c08012947729fc33a49f5908a292442a869b0d3e21b451d88648c87190c29449ef889e27d42be856b13dd278600e801b13c1295e2f08a5694ff26243a34a7d93121e4253dc5f714f313bc2974a7789de14ca53ac4ef0bee151c2984a73839e14f2538c01d0036005c333866305de15142bd85690aea2104432885d10b209f427781f10a3229be3e1872294db18343484a6b873a14ea534c5f70d1d299e134808294cb1af43db4a638ac6198a530c2eb0ccd297e3a2875e94bb12bc26a8a5b87ee1a3a52cc60b0d1d1d1641087448f8720843e14a578bc6017a52ac0e3102a1be63dd86f894a7198c2bd856913df27bc4324a518af6198a4f6c85513da1a4c42e84ab149f0e7422645378c0214da526c6bd101d1bf640c86fc9497203c40887609493114c4264a478d2610043484a4580de03ec36d86ff90361bfa521c5b50a8e2702520c3510d2528fe19e830c9477006c00c832d055e1d1451d8746947b17fc3484a3b8d761af43af88230d220dbc316867294731a6c51bc2eb146b11a43334a33884e1932518c2eb059128be18e8674945b1afc3934a2b8caa1d0c41587fc9453179c02f4a2789261102512c60b144712bc3474a218cea287e4068a1d9042207a50dc01d003210f250cc4630cc5285e2c089f6942b16044fa4a13895a1a4a4e6c9cd03d9277e4ef87269423007400c880d0d761e3c21e884c941f17bc3484a0d862e0c02505c5810cc92826361874c940f117c4e44a0394061e3a502c74514071aec500c80d0cb91e5640688210e8a0aaa360c6c10f2927fe35d87c30a3127f628c843d0f8f1f1c3fc879293f71e543dd874a93f320843c749f788c619a24fac2f50cd127ce4d6874893db1a7c4f649f189ee180429749ef93d621724f6c86513d717dc34849e589de27924f4c5b510b1279e4e2880a93cb007400d8519136a197a4f1c80f10221fd24f0c4ef0a31277e3fc881293bb0d541b749db84aa1a4238dc8090e352766180874f8d8a1d3a4ebc28913ab006c00c82aa939b273439349d38ba21a124e8c39d0a7d1de64048778939f13dc32a49cd8d7e204c32f49b393661d124e5c2eb0595272634f8662938f0a2419182a6938b20ac3e649c387d2017a4e0c4ef0a2d26de1f189b6848f091c10449bf8a4a148c1f585df00bd26ee20889ba937b13c42d185928faf20ac3eb49bb84da020a4dcc4f10b291c863e6882b0e4126de1f28682936b1f0c4d9c821101926c647280b1121d1f4e3fc87d2931f263c00649af814610ea4d6c6bf0f8d26ae227843a933b00340cb899c93530d042eb49a78b32167c12283e500bd269636d86af809a1abc36749a38be214c24d0c6a90019267e006899d809a1aa440c86cc9337154c28b499980de10744cbc6d910321e124cac7cd0a5d175e2ec85d700bd264e2da8991865a19ca4c7c06f0d5a206c36d498d8db601ba4c5c67113131af4411498785da03b24c2c54d0cb5260e1ce81cf0a7d26062a9865a92ff153432c497d835e14924bdc9130a9a245a4bcc9350a9a24e24bbc97712be259c2a3897092ef25dc4ac854d12b925de2a4855312c9) (ReplayFast.packedGroup 6 0x1c5640487148de3202437846ed90121bb2365c8090d951c1640d87048ed7206c3f1476990361dfa396c81b0e591c4e40d87128dd7206c375472b90321caa387c8110e1d1d9e4108b6a86ff20841bf475790421e823a8c8210ea105fe415817e8e8320ac3cf41178ece045a050c76701411cfe3b387568df71d9c37d47078f761c1a370c7bb0dc11b5e3dd86d68e7b1eec3d24655900e195239dc8050ca91c3e40086548e13200c32a45018f7e14021bfc76906fd1c1e3b5837e85271cfc14947058e760a4a373c73d05251b963a0829282ff1c3c0bf41178e12045a370c707022d1b7e382811681431b9c05046d78dca0282037c6e100dd1b4e36f806e809b1b5c02646d18da2013235bc6d30099003635b800c8d6b1ad400646b18d620032596c5471659289e2778a268d030b7434046a980361aa25b7c4ef16dd14de27b853696ef00d45bb4b1d8a962c7213fc08b04fd057e044815e816f006405b419d803606720ccc01b0331067e00d819e8337006c0cd40c580520312060c0290181030e01480c2838300ac0e041c38056070a1cac02d07290e5e0168396871b00741c6438b803a0e2a20ec08d083900e600b8038883f023420f403b802e00ea05ac01901692f462ba89f69647119c5914a9f804a2a7a217c095085d02ee01080ba817b008405e428581260a120b3c09102cd00fe017803e848f088412349bb806a26ea143c093050d06e601181b882d302440b441d9806607621c8c025072106d601181b4836f008c0db41b3804606ca1a5c02506951c462bb86688d5313bc27c84fb001a066c35488190e212f3e0ae82d506e12f3602e834e979717cc34849cf873e150a3ffc8210ffe273a3fcc03d07651f763fc87dc977b207c32e47d9854e1d1e40887468db720843ec46cf9782181c03786db10361b3c5de85b30b6201325e4c38f0a51207e40f880c978f17342e7805e978b175c34246d98db201ba5e1c23b04392f0624c8bbf866a19d25dec6730ce20cd4199849700992eee25886929773044c1544bb783060c2a36ac04d0f5e1b525daca4d0cb52ece2d286729763120c4974b93972618c25d7c4970ce12eb627789328d5b1ab4006477190121dc25d5c7870edf206c3b74ba98b4624da5d3c47d0d112e962418670974700f41da481f9042207c3394ba1895a2e7e300868e973b107c4cbc99700dd2e6e10c830a97330c540c482a6972f15dc3324b2b8b6a2e523e6cb2b0f992e563198b938ce62e4650e87f2971f0e3c2904b8d86260c2c08d89a69717168431d4b898ba21662394c5df0e511dd640c8774970f145c28e84f307152e160e782c69707155457b4b8183aa0b3a5bfc05b00b217a25bec39b0a7d2dee41187b7093219d408684d296f323ec4a9892104fa27725bbc36113752dd625184a500bd2dce23f84ad101d0d1e02d805d068d2dc60a6836296df152432d89e70a652db615d82b7024a02ea5b5c7ff0ca92da60d1852294cf00cc5334b678ade14a25b0c19516c22c725b2c4ef09e2258a5b1ca6f03d91b6640c86d896c327cc1534a278a5e289c28a4b5f85120a9a3e3c4390f8e14625aec5ab0ce12d6e13e863a96b3151c28a479190221e423e2c8110f891bde40886f6964f199c593866896af13bc2a58b1a965b16d453d8b2d0ce12d3606588a8967317c4466467b88960254048804f00a22ce425384a909d61a7433f867b11a22d34348807500a22c3e1e28b0e96ab025404985ef0c0219342e588cc96a71fdc3b14b0f8bde2c3a5a8c5690cd12d3e2ae853c969b0d44038804f06aa22d4080830c969712b434747f78ff21fda5a4c659150e10e25a3c55f0a412ce622e8b38968b06bc5a1c5610a492d06406865e967f168c59ec4f10a2d1b7636e806e9677156c2904b39809e014425347b98f761ee259bc5a50ce12cd650f8678966716842914b31864619d2597c9810b6a262a596c9c510392cae41587f09653262c32d4b278af61a92592c4d30cea28743da4b238122023c0658b2185e203b258fc5f109ee14ba407c457101d2c760ca89c088970144027844b094d2c6e0ca85189633114432c4b178d322c562bd8a18962729a44648b11812a023c580c39d0ad2118c1d94aff88a605742694af581620aaa225c4ab09b2137422588d50cc6280c57a8a6911911f4640887d0940715a4331444b9602112c45846c5940610ea340c45501622abc32f444b917a22e426e84d915fe12ac23e809501260b5c22586c50f3e11dc23a868f0d2603c41db85ef06a20d5445a830d0d0219344688b0f8be6165c4664b01917a22e426c8aff08fa2c02582c3550d252c062558b008897202c582880b0f1a0254048808f0cb615141d983b508960e040748b07814610fa580c091011e2c04362880b160e2c2c4548b0d819603b2585c45516130b8c32e4b0785a20ba4582c65d08aa22a2580c79f08ee1a4c078835116012c0e027883b019602ea580c69306aa28fc45a4aff80a2013c2544a658122023c16882e301da22a2407c2e302ba19742698a65101d2bf618a867495f706541574af984fa07ba57bc27d0c652bd62bd88d095272a4c28b4af3936a145a578c1d50a852bbe0ea853e95db17cc575c3550d212ba62f9868e95cf0d545094765940a0aba361c6c30ec926264c487c495cb0bac15b4ac98126023c5644ae38a921962570c5450cb1)) (q (ReplayFast.packedGroup 6 0x2ac36686d10d561b2c0de803903d9313633d86868a03021c04581f084af093412b81ea86f7114432e880d13f23132152c4510cba1a4c25784b10d2220343a28c370ea227e40c5801b051231443a889f90322062c0ca801b0512124461286d5131a1d9c304860d04a614041bd8301054a10f2628cc4b18a210e41bd876698a31ad435887030dba03ec627c2530611313636c86dd131a1b3461283830d62312e05586c487070e0c21c4c498ae21922623c83509a13116228865c988730e41054c41964622a261fc463140530f64ae85f312b530ee319863104e6106261cc4fd0e1d30de1448321186b02cc1544c318b260f442ca4c2b8dfe1cb41058307013203ea60ac5c91823156c2914c07832a13bc58e860d18211d360ca85570e9a2d7a5f6c1950a392f962558b04973317dc5754b8d92e617dc4b44a4584a6291250cca19152b30544874a19971a24c44ab88fb1432255416d8b991412205c32d865d0a8a15442278455129e23945358a95185d2e6649888fb127e30a44a682db05122fb458284ab17320aac1548189062a274c4a886c5089e11544728c2f0cb620344fc8c07087e253c1c08be38abe14925ccc93f096a12cc255893111f630a44a682db117e21544468289015602c44728b99089e30bc32d880d0ece30244a88be317ca17bc2af8691129e0d6c27c84fb131d302625a84b3181230aa617c8fb0aa2253c1ce80cb08992e6645f8855111a0a2432e880d13f21d9c21c838106f630ac4a885d113a62e642934c2b89fe1ab4617898c97db23ec61082db117e2154446828905fa11f4243848b0d5e2fb440b8c350d8612cc25a8c2b18612fb623e82db0cb619742ac843312a60aa42ed8bec986b22fc44682fd102e1b0c349868f18560d741ad89510c0e2632614c2db117e21544468289032a155c32d880d0f861d143b38c21055613cc27a84ef09e202cc055894f12a21aac36683890a3a16dc4a98c27873a15945f7c6110a7528665c6893111f6255c14482fd18522fbc4a68c1f11ca02c46138c350e861d2c3a287fd0d821d7c21d847d1856254427b894f0aba286261ac28918670c5c1544c31931a2544617c35b185b18243484bef91f630a414482fd10561d0c3a587450ffa1b043af84ef09e2253c4a88c2b08fa30b4472846714c62fba616c0b10876113c5014c2b8d0e1a0c18a85cb16f130a616882d90cce119c4724c27889e2fc2611c94f0bee254a60ec3d309ad2e361448c0d183a0b6c58284ad096212bc4978851111222ec4a58b8d08a2250432e880d13f21d14611898d0dba1d9c6108c25087210ec1bd80ab0d6205cc55f4c25892a12443574c2185b60c7e144831e971b114432b8b8c983b2c14256892f1292308460e4c2386b61a442f7860917c62512610c4ad1842065414482d901620aac3a187fd09de118c50189429843238c60fc46717ad30764a08c1b88c62fc260cc55d0a49305e2318666956b114c55a4c1595ce2432609c2db0aae196c40687451055304628c898d07b61aba607c5c5009a1fa2606cae711f1302e46388931349302627e8766980f0a243ff4c05837e06f44c74c03957e078c1b74c0187021494290824303652ffe2ed864697fb24145ef897097f709f41b74bf981960b2218fc31f17ef06441534bf583e207bc0b681c297e709f440d4bf18aea198a5f7c31716f12fb618a868a97d70b6c32e4be38ba2165c3418685136e2f8a5f4c935173e24da5f3c381031214925f2c5d10d061a1429083e917c704a42534be18ade148a5efc27d05a60dba5eec35d06b626925edc0f7133d2f66046808909a922f645e80110f352e364288889117623e44a4819505b619745c6880c97af0bc43334bd585121d9a5e9cac101f12f1e17886648c5f18bc20f4b8d851227e43a2876705562d7c27984f5016602ac18f86ab0d9a2dae2488b61871210e2560c6ff131929ee17082d711e520ae18b882a881f101420783b293cb08645c64419883610644d248a5943e2b4a0a3c14702012286133826b030d22765e38596913315c429048958aca14ea447c4f71581222e2f88590910f13c428a487b90f625ac2d5895c9107008c01082ba90ff15542ac895e90f716942da895a90ef1e6c24187ea90e70c8c2da883b14fe19ca437c0350066150a40cc1831031214e2ac865a907706544e3483385760ae412081b490570a241698195054d20862ba86689037057416f8374903308dc0d9481183262702404c54b16c1201e2a38a7a900b15244f2401390ce004a401c84f1005200643788008fd7215c3f547e390d61f8a3dfc8630f7d1eee42387ba8f5f20fc3d747a590be1e923d0c8430f411e7e425879e8f37214c3cd40839076020a3adc83b0eb500be00f802e807f007c01f4039810e00e201dc087007500e601380388077009c01d40839066020a008c0110105004e44e80129007221c0094801914a004a3f5c88f00251f8e45080128f7f226400947bb90fe004a3d7c87700251e9644a80128f4321ec009479f9106004a3cdc88b00251d6e439801280f301e4009407780ee004a01ac035002500ce0198012805f00bc009407b80f6004a018c031002501363ad804c8e3f1d6c38f406f8f5e01ba006c7af00191e063d787808da71fac36946b78fd61ada35ac7eb0d691e263f587888dcf202437346b190121ac23bfc8090f35) (ReplayFast.packedGroup 6 0x1e2a67dc3890b6e2fb267cc5a30a2933de243843897fb28243a288170ebe2ff267acceb06aa1a442f785f30bee33cc67a4bfd90a62ff267ac85312da259c4158c0d12bd31e63b0875f0e8e1d4418f8b5f060631e41804cf3902e1b0c678c31717f533be415893299db20ac4a04ceb851212fc4b8889b119e0b6c1aa831719d633b432d880d102e1d143a886c305520c0c1808a470d220dc4085813504a62812676c97106aa15142a88965141e29aa675c97105b60c5c1448ceb0cb620343a28cc7127133ae4b88ceb161624e2675c97105b6203440b87450d86300a5fec31717f9300e601897099d325d44b982db10a5339e2b1866899cb125c2dd867099c71264193867499c30c9466fc5bd0ce53376148830299b715742914c7b85be05741b94c5b872627d254ac0a115290e0e0c68382985313ec0de8530981b17442af8c290b312e1e3b786af03262e1a5bcc6cb0da12866268813109ad03060ad811309a5025e04b80c081430a2450c80a1181a223442a88bf11f62de44ab832319ba0d5416989310d26291c3488c7b19b6316c411881d10521d1c3a786c3186e0c0c1b88135140b28140af4c5b917e0b4c191888d166219cc24485a118b620ac4e3894d03122f8266ecc0d143202845bc86a499b70c8c14482d9198e1d0c504874f10520c0c5988135091231d2642c17d190933663a382a899af107431b4cd588de208264bc6d50e620c8c1448c9699a716ec3184b7991f622fc446828905fa1a644a98355062e0b4c5bc87610ebe1d1c3a8831f16be0c0c180869318f3291c348818b026a094c615c98d0be632d2606cc0d18560d5450983230d2612c42578cd309262cc4348888911760a2440e874f0602094c03786d30e621c0c63c4cd3942624ba668ca7f1661331e16c8aaa992f271c64b8cc6999f15ec3344ccd84f216f43194ccb8032006c1564cc9811a1062663c3070316082a662c55d0cd130ae6158c0c998712b447c4c2b814228646158b05198312b44a54cbf837629d2627c56914d530ae1448699189e0d5418b82d304fa0dbc3b0875f0e8e1d441548b5f063e0c0c3498691148e041c0c58135095a17fc2f98889117630ac4c64cbd85e22d4265dc77707292d462378b509643032c2338b20995f1d043d94bdf86aa0c5c5ef4c4f95ce251a201c403085d028650c80a10cda1a8a619c5c90a4130be29388190b3930a640c85229813156c2ed852298070c5c6014beb88ee0f3c23d4a058da61c3226ac4d507aa134a190c1d70a850bfe0e882c6854b0c5c18140c385120c82050c2a512ae255458288fb05b624c414480a1016211546198bea814312ac49888fb117e21544468289127e12cc25a8c29129a02846578a0517d60bfc406848708e61d443578cab131a313c34840a191f630a44a688e505b622fc42a888d0512113c617865b101a205c3b383550d2217bc1db894f0c1a13ec27c898d0dba1ab437880f70156030c05043b78abe29aa17fc8fb05b622fc42a888d05122fac625880d13f21d143ab8767087230241c089510ba2149c0c4881916be16742cc83b70bde11e417f8690948b0a241548303060202ac09a8a44854b2c142568889117623e4497894906aa0a925dcc5d10d110c861908bb899730f743574cb7931a32d6396820a854b0b6c2288beb101a1d141524c33901a1d146194cb38ba2149a561c28906422b0a658c8130fa614d2657c2db0cba26cc61b4a0585b6281250cca19152932b61928673044e0c02655c35d06b62632654c5c11021327e1aa8c9e994f115c32e4ca386020c1414880fa993f0c740ae837098fb22c400887ba943331f41698a189763124c5d84a19943231f660688fa9433286464f8355194624c449f8289064612245988c7d1045328e651893e994b20343a8830308e61a4a651c955126212245988823149a196c34885450aa217bc535894e993f327c50c4ca18a8a148a64fc28906460d545098851111222ec4978493166220743a783010d221a4c5238253096231d264ec9350bee24e264dc137025e038264cc4ef0a96146264bc133184132561448323166219cc1ee89d90f52042408983030552324e3a387528f53127c35b87a89923026405b4c8f80221f8a646c41f09a9276614489d8991726243394c898ae21492643c60112cd32162c6820a8003006400b800101bd320e06580ea990315c42914c7f96be0c7c0c5899e98430a2418f82a90d6e026438180fa940b28146104c7d8e8e0aa40588c1f11c931ee14483230bfe18341298953129e0c042b187530e7e1d1c4148b5f107619cc0c48b33129931e61448823103a1d1c387874f06060c040be858f0416011c0c880fb01560ab263bca4718eb0a2419186d30db21c0c63a8b310ce6126c24e86cd13b30c7c11389d90e8531d61448823103a1d1c3a78303051230dc15480ab01f531ce055843a98e3082c1834c47895e311a637c4f1122931b648b85f7122531ae48a85f3122d31a648b8bcb1229319e05780e298cb057446e4c6388a21b644c68c250d8a10e41c483870d9a02a43564c618aca29aa1c1c4510db2263461286c5015e029c36683830d59317e27a84f30d5931764a7860112a1316e18b835505121d0c3a7830306021a44349813504a6100462cc6b90f6212da62bc9530be6254262acc251569314e0c2821a854b0a9455f4c518166))) (q (q (ReplayFast.packedGroup 6 0xed269dc39d10bd34e62ab81951a6f2bcc32d4d358a7a09741424d3389e613d43554d3180aa007c01181fb03fe09741434d2f84fa07aa696c545001e1a7c00984c30b6a264442f88230ad634ae67887a09a5317dc5ca4c838042007c6414d259a4a004a693c4690cc5349626187a49a47172c2cb4403804a007c02b83b108060ed23c7c78f09a5348612c89a49a3f02cc68ec389070e267a68dc5a10b6a149c42d4d198b820cbc33c4b3d832e2cf22eac5d50ba6017a68bc315057934562bd83b49a270d0c1a2805e93871a143418343068a270a52dc6850d06148c0948a5a9a2311fc55a4d0b8482342a687c8230ce5343621683b29a17046c1a74d09861a08e418941478c62278c32d413d8202051c09e84e8849f093c0ba82089a0f06bc2914d0584fa156431c4cf1865a0b4c0ca8b2c99df2e0c663c7c30fe52e1e20e8b870f0d32ee198815906e92cb63e287470a2e289e32982a68fd7230400887ea93c313d4145870e933b063c4ce47cd86661e2e2e086728edf13d41458766898716d427785470bee1a3c3b7852f144e2cb43e787d1003a0f643e18a1d0fea27043398cf30c620454117804d106a130c3c5841c8edf17dc34887cd0d1e151c27785b507fa331c3fa87f30f8a1f4450e89c10a2a278453a86710ce60ddc1ec8115045e32ac65d83d9037629341a8876f071610c432c870f11a60a744578ccb85d60b1a655c02d1955331e2fb868f07fa00b434887cd0276151c27785b519e618c436c86b90f0a1dec6638515135a209433883d509861072663c3fd198b0ddc1ca4cab8d5e325a3e6c5f70a8e16d412a824b14ea1f343194ca593f610ea64bc3fd192b04ec4c64c7f839e0bbc0fd4c77814a0a3415449a389ee268a63ac5570cb531c60088030988712cc52c474d85b61d32528c6110a79161e2c385c28ebb154432d471388d21a7c528418b89661a3a0beca9502fa0014455884110f2240c1aa871311ee1d740c584691209276641d83008ebb0c8c144880d149a28745988ce10d26126c24e86af13b1062e22789a103151c4e43c884111560c8c14488f70e2624143498ceb0d22291c2f985f711fe310c411881d0e8e1d3c1808303026a01bc4c687311076271c15682d101561c3c62f8cc511f91c4e43c88ab06460a243498c43104620743a38a4d0e9e0c041818ceb148e04d44c6871314f61d72621c879108222ac64b88f893b31d4c1818ceb148e04d44c649b388aa02c44d0887393660aa241dc16f0446082a3aec981054e05bc111819a863f154c47e418b88d6236a0b9c173033500160be8a9501862c140c5835505a621cc41d831f13b200143ae8cc6800b2cc424e8ce109361b5439883230ce6169424482890e9e31c41808ceb000a082a18fc9d910e60c7a4ecc28919de2752439c8730646230c4f588c70aba331c3b0875f0e8e28744e3867303122cca18fc4bf063e20ee41486c3198d0c7e64a8885192d062e5828355119e219444d893905a60c8c144883b104620743a3874f138e0aa418f830106061a44523818b015604d412986dd00de1ac43988c4290770c8c1448b310ce6126c24e89d90daa1abc3f38c750b8620ec3a1874f06020c0c3488a47026a094c4c64c75851231d43a38c39055202ac63f4c758ea631da615c5b50c75300e27c870e818705f454a8b0505a60d5460180c311a6227c4348323051231d425984b5192e208c40e87470e9e271c18f830119d61a440c58c2a992f12d42598b3119c2123424786af195531d660180c3129131c619182890e9e0c0c6758a47026a31d2610c5b50c61030e191828905b61564429880d102628743a287510fee2cc43398ce119960a9c67580c30b7616940c58c710606329409a88bb184131c606182890646332c3468cf30d9a325c395847318e131de18085890d21300e4b882db119e219444d8323051212fc1aa8c030e8628243a7882906020c0c3488b3104a604d42398c771929300e4b8835505b624e44a384891662208c4148a4d0d86300c32d4bfd891a123c5ee4bf1903a1d0423a473f8e7e20a20beca9517fa2fc44838903160a11a40be4cb5887a31e6360873a82fb1a6c43c88ab05120d5418b8c7911f212cc25a88f719e21d0c3a2874f0ffa1d7c1808ceb0d2205f41b7898d0be609ec65a4cf1862e0a2415480b1183e236a555c2d5155531e6168866697e32ff41448a95160a2fc445188d712e60d5418b82d318f12fc62348d0505a62fc4677c7450ebe331e1aa8cf097e31a6c1448bf119de0c5c4158cc7183e239a5f8c69b17e13416169831706aa233c44d8289128e12cc25a8d050e861d143a7875f06021a441b7825304ee1ff44c6858f02fa32d2682c69b062e0a2449c8cc7183e23b2655c98d195628f2681c555167d32de3008690967f065459f4c0d8d1e2ba42fb896297fb2ff448388ab10f224144818a7b06aa1a4c6758691148e17bc2f985f7120223fc65b8c0d11f932de18b8289130220343a28751157e0c04181818f032e04d465b4cff8f0a107263ccc7919e133d6013802b112206540f64cf3811a022c31c4ceb86b628f2514c5e5145133a62808195118513b62e88023004a149a225ccff0122025422584ec97fb2a541698bfd12e633a41aa8cf297fb0b4c5828ceb19ea0d545fe4d0189e21ff236bc289015603dc36b4cff812202542754cfd809a) (ReplayFast.packedGroup 6 0x28b440687450f86213c0fb8867071615fc4214b3f93f210f21c5c5450806216c41c8831001e00540ca85650f4a2c7464c8389070e2cfc146828b0d561ac41c582af06520cac368438b8806216c1c38389032a20e4418801501620e2c628822d03e12cfe201885b032a20e4418801505562fdc0588c5083ef2b440078a350fc615143308813145a20343a287c30806216c31481f70f42160c0ca827d167e20ac0f587bf0f3e06ec1638b6786c20d7c04189cf8c36273a0fbc62915a2003c51a87e30a8a198440987d316ce1e940fb82c7080632fc42d41f7801e18a45b387a510261f4c201885b00aa007c0118287197e07da5b3c055003e008c5b34a35801e305c42b8c7f10021a6c51a4c7f982e215c00788830f76100c42d8d250d3e34b40098d3118fe15543d04d25982e215c201885b08d234943354c7f8806216c00784c30b6a264c42f882318fe34aa6e0c4931569305e60b800f1b82200434c801311061eec4278ad10806216c68d87af016205746e187b70f7a1bdc3e886c301ba02fc16482cb06a206ec1b98a7504fa217c63f88429b87003c68d87af02ba370c007884f08fe1e6a6e1c00f09a612b43cd4dc1801e220c3dd884f09262ab441187911a362ad43d746bd8d7a2ab26dcc35913492b86568840310b61984571855710be2e144214ad1801e200c5688823149a2b844358db9001e0b4444187bb1b7f0b543d74db985a2346e2338c8295a3003c16888830f762b4416987a095a32b4443582d10b0234c4168800f110619943dd869f0d32215c6c9880098ff007c011856b18fd2b86168840310b6007c0118ae310be346c42181cf15c207ea68dc40315be216a568c2d10042008c5684b67839e2e1414381f695a30b5c322c2bb108d13b609781310d250a1e12f828688070094011864510d6346c20188670bb62d9a201c00f0c8a21ac568840306a2346c27688630f4a17c43484c1984d20762568c02500463062201c6291a3613b4431864510d6009400780230f4a17c46dc85290b42100c56882ef1a612b460dd800f0f4a17c43d0827d0a9e18cc3fa87d1111d100e314800f15a21eec16382cf05a20bc417780bf0f5e1e8413e854f0c661fd437b8dbf0cc61a6c2014dbf889e11a442b884f1b7b057405880dc9b7319142ba886a9a37003c322886b15a21eec4008dbd002636e468d85450aee15743d087a50bee36ea6dec64510d60094011856f0a4936ee13e832d17292b46010802315a136e601280230a4936d61b78d718ce62f8e50e875e8c8b191442f8023004a2f8a6b2c1bb059d191601280230c8a16842934645801e19143d08d711aca196c40987f71b6a004c6dbc27d13b536d600786450f4235946b880250042008c29385a10bb6200432d880d143a19cc4c88315057a211a6d9c1d9059d36c616382cf1b5b032c17d4d6585a20b6c6a84ac38bee14d24edc5f70c6519160078ac30f760b5c4ed864505da2d0e3d78455100519160078ac30f760b5c4ed844f004a007c0118b431aca15cc0ff864507692d0e0078ac30f762d0c3d282d71b5a20040098d1b130a36be4068a1d132136b66d685791a612b0e0108023153b0b9c15d49db801e2d0c3d2802100461974406881310161b6c3e98ac3062a0af43dd832d06520cac18b880109da218c27b8dad00262a742f889db0a6136b62ed8d6493b7003c3d2886309ee276c6d681770ff936b60ed8dad0e3207026d6c839002a1cb4357824f18612b0e0128023158616842bc85289b5309546d44dab82ee05b41534da984920dba561c65d10261f4c3fb880d0db61d140078b430f4a076c41c801f002a008c6d48013153a2ef440084ed10c617c427b81470c6616442c9853104de09d413d8175037607040fb871b07960bb4173872f0da21ebc3dd8ac3049d2d0e0128023168536a60078d650bb62ef44004da7908e00840118d169aa7354c15e4da5887e115405a4da38042008c6d0c33d0579367e41c8831002a14cc29883ff131a1abc1c4851507ba10e406a843e9b3b122433a4d9b891210ea531c69f14c52fde1948bf69b330ca41538d9784520dba6cac4931661364e2498aac842f085c1894d918e2a066a6c7c3fd0a5d363623280e89b171d7c6c4ca1d1559361e196836e986b0cac61a4d858cba292c1b84d3d804a007c2bf8d3c9b07208c33a4d818ad619a26bfc693148e31624d9c32d136535f60078315065a200434d86869af70aa46bcc7471aef208c55646798cf2219c2bd8d668cf316d433c4d25801e15ec2b48d249aeb17cc4de4d738c0e1b626b8c02500461514292438b8eda1b1c01c80b1071535be2df8bed1adb0f643384d6b813203e26b4c33319bd21de00788769acf009400f842d08ba0ed26b2c025004615cc294473b8e7619543b386c11412203421e82ab0a22197a6b1c4ad0d2611dc1a880f1061935864fc843d0a161d9a6afc00f1005357624d86709ab70de41e04a9d8a8a009401185531539356601d80de9aaf196c6aac7fd1015354e18a8bbc9aa3220c4234d4f8ada29ca5ddc35d1775353616e89b29a9711f421d410d86e604341b74d49902a1ee440987f70c720dac26b4d478bfa288a073c0e7107d351616e8c83107d262e4c5865c9a3700940118d1a9a87065c19482a69a83085c2cc4507943a141c3384d3f886e0aaa283c9f90ece141c21c4d3d885a)) (q (ReplayFast.packedGroup 6 0xdbc12686b904fa26343f7860f0d5e2b5c6af43f781ce0ad442380231b46212c1c58ad1001e0bac3f1840310b60b9c3d085570cc2205c3618ad880ab0fdc20e4023856a211c01080231a2e003c4008ad101ce0ad442382eb0fc6100c42d82e70f42155c330880d143a2b4c3df86730106217c07382b5108e0b9c201885b00aa16842da88670c22159469a8ad1001e039c15a884705d61f8c201885b05ce1e842ab8661102a1ee4041885f0aca192c20b842d10ae057438384d693bb2b4400780e7056a211c17587e30806216c17387a10aae19844068a1d13ba20046a9c5c11a770cbc33949dd801e039c15a884705ce1e8413b8ad105d61f8c201885b0aae198440b86c31b46212c1c589dc909f155c33042b5801e0ad440147498ace29ca15ac0b10806216c14a80cf0106217c0738ad1004a007c00782b5065227cc3a487450fee28b43af880d109e1e8417d82771036215c2348569076a105c2168d3b00250ad615a80e7052a033c0ed82fb010631fc42f4d3b8806216c0ca808310be2b4413e85550c7207ac695c5ef037614f263fc569004a007c1ce84630761305e34d8d269467100c42d8839002a27e43a282ab055e0cac21e838918fd0ad6041885f15a2210c427880d102a1be415a484f801e039c17787e315a2197215ac8430162100c42d8839004a007c00a89f90e8a0ad461a8b3f07121abc364856d00760e7407183b102ba117442b408381ce2b44201885b001e020c0ed82ef05da0b9c3f187af0f762b8c406881513f21d1437c884f016227cc15a82ab001e039c04182e70f760bbc3f182ed0f5e213c201885b15a2076c571880d13f2205437c8745016227cc15a84031ac2216a15ac0b10806216c41c8015087a0e241c382b50d8e1b3401d815901c50d4e201885b13e627041578353055527ce1948197055d21de13b819303d51e6e2fb86388e0f12fc43b43bb8806216c0ca87c30e8a2c7464c82af055608cc1a9c32b1a49020e041884b06a60e2e18b8da686a7003c3d0879b0106212c1c5840310b613bc0738ad11466211c17583530fc608b457188170d8627721a9c00f0f421e6c04189f310960e2c201885b0a9614ac0738ad1107220c4012801f002a0bac17487e30f5e2b8c4068815102e1f0c4fc86c319320634427843d169202bc05383dd08fe1abc36688570d5611741a98393075a0ec4216858286a7100c42d84ef107220c45b78707037e07741dd898d06a60dba4f9c84b0806216c27780e7001e28cc42382eb13e61f8c1478a359aaa2b8a519c40310b620ac1448a2a93e7212c201885b09de039c00782eb05d21f8c3d78ae31016205c401840310b620e4418801507120e1c3fe82910d621b4424580f31013056405781168717100c42d854b001e039c568838b108e0bac3f18ae3101a1f0c40889c1102e1b0c40987d313f20ba43d784ef0042008c1aa8b05096a2bac30682bd062a0dbc1b8884f03ba05646cf438b862e0a244044083801e1e6c201885b0f42152c27780e715a201544f9835101060d7c1f78285146a1eec0ca838b138234e43e487cb10d61b0450482f10d261ebc42784ad0162215c1578d4b1af90e2e2d0838b0d261a4425685ef0bee215c433869f14650e2e00787bb0f422b44201885b0fc62b8c4f5880d1026219c3e18745145a1a4c34884ad0bde215c42784270716192a51ac0e70806216c41c8831001e00541758da30fc62004571880d143a1a4c34884b50c1a263436c8a350b8216fc3668ae18662123c33a4a358806216c571880d143a1f0c2a584ef15a220e400a8bbd10221454338833107b21aba4f9c00f0a56039c56880530042008c51a810115c227cc42382eb1b461f8c6a9880093e7003c3d0840310b6305c4f98b1c95c3014c2958a350202003c3cd840310b61e842a580e715a2168457087bb182e1d2c3a286c1101a198443582f10f5e213c0588d9b0876200423e847f0d061a6c42b4ae1801e1e6c073840310b60bac6d187e310022b8c4068a1d15c20c3260bc00f0f42039c568840310b60a540ca8c1705e21ebc42780b1055e0c541864d258806216c41c801507b631fe1c382b50d99305e295800f1b620764131831295c30c5433a8489100528d6007807d019a36ca441c4b50d251d361aa8cb6815b0cd405682ae8c8b09bc32542b590620054146828b0d5507de0dd8b6e81cf003c51a87e303ee039c0098d310f422b44201885b0aa6198440987f70fa60ad41c988071a750ad6012801f075e105c68285ef0bee14ec42f40e781ce212c00788830f760c5c1448a350fc6100c42d884f15a20ad43228ae105920b1c406874510560aa442180b10396305c41f46459096003c44187bb062e07dc51a87e30806216c568801f00460d4432e874d102e210c36181ff04de0dba15ac1f7004a007c63f40e783ee0094010801f001e008c07382b50f76359c42b8645010631fe2128399075d19160078a350fc6213c5688ae10592205437c8c7e81070d841af808281cf0c540738644997f0e4c5b740e7801e368c3dd80e703ee359a073c84f15a2003c51a87e30cba205c36188150df2215c63f885700a6008400f82c906a20d845e7816901cd31fe00780bf019636f43d74c5182ba0372322c0210046015402982bb069d07de010802303ee191260bc0c7010507de568800f146a1f8c2a286611026) (q (ReplayFast.packedGroup 6 0x36ce27785309b63013c460807300e201d46d3cb4b1179368e23f84d29b3f196c32c844f14c92b4e2d584f115a6145c18a8189056d36160c081b49afb0b8463a4d678b721b325aac5f711a21a645aa464f809e0254049864f0c96172c3514d618b961a0a027c04f1171357e0878370827b123c24686ae809f04f4235804e96070cc4077c49d0ce9013e09e8091011e013c07780cb05d202f407440ef8122023c0778b0301d93556048808f009e02f40774d5185e219a242dc2f716a109d613a885a9a8b11a43344d2d865e16f45de4d2181620aba5e2c5bd0ce608ac3194b1383520af2536c35714d927962da85530d7504f604a80910cf604f446a845f178a13a434f84ab16262342458caad14fa366a09ec8a9116223141718455027a2364438808500e601c441b80751a4212ac45e84890cba1b1440689f908721a3c1c389e49a4319ec04a80911a5922c64548d451162115433d813d11b221c404a8091010a01cc038883700ea117427484ab117a122432e86c5101a02bc4fc8a1d0eae10e46ce867108ee11d43478693079a34823d8c04d0f613486119813307f634826a2c3151152115409e88d900e601c403a8d450cba203450e8d9d1179351617188a89a830c743394d3d81760af2458c8a905a20b7417288b1115a34d60d782b69a630cbc1b7444b87ea1004318413d812a024433d844b0d361a7446a813d095634b622e84e8961f09f41ba444b88ba112a09ec8d100ea014409e88c515d223342e88b0f0d1d34962ac8af694e729cc456413d91a2117433d8553012a0244039807100ea13a4532865b102628b4349868f06a20d542fb88b51192111c16781bb039e22b413e81eb027a2d360ca8c7c827b0254027813d147d299653282e31699346e2d18a929a2f02c421e4d13845a0dba67ec659136a1462668c5ab0a2d32560d7857903fd320e2df867098ff12343384c7199fa107a554c5b515513156244867097a72f8c1b84bc588be112a5cec091011e0ba40764b758a32194c1554b6d867a0c2a5b3c5a30b212d0e1658c190591296e10c859c824b0aec15b812514b52b6615b8ad186720cec02f4a8785760adc2918525024a0fac52dc24500bd28f61258a3c94af19c433a85bb064e1b32519c03f075d28a61f6812900bd27963ab847508ee1a4c1fd81330132041c12c86d30dba263438186b118be03e4147876693bb12b458c8451101a20545a58b490eae1ee41c484770d26311c268813304b22e724e1c9c3094a1f243d0833f0d09271e23d8475026604245e949c38d0e1a0c1a087a0937f175c1a2868693531f143a38a270a3126764ce8675134f13142608d84933b208c4148a4d0d8619742648370913b1a4452384ed049a2632437c01d00361472435c04d0fd2170a433c509144d218e4c089b5159d1ebe45480110f5d217e0ad849509a5216e13d89a4801f003c4e14857801e344a425c00f18e1211e0078a288bab003c2ea4843801e2f1241fc00f14b520e600789e480f3003c03c4831801e227203bc00f00ed00c6007803080f7003c03d4033801e00ca01ac00f00691f8e007886e8e53003c39447c9801e2dd23ddc00f16d91e860078a568f3f003c4df405f801e017a383c00f134d175e00785d68d93003c4d44679816205744f980e318aa1b2401d44e18252047418744039aaa19621fbc3e107890eee34e8682871708dc10d40e7801e039a1a9c11d02010ad61fa8c9481cf17bc2fb886f0f49036615c82bd05ea06d2041c5ef0d2900961c483871339008e30685308043063c14582aa803f11a45014015950e10f2007c00f00460054423801f05d60ba45a187e2803f354400ac023002a007c43582d1001e346c6df401f85a2113c6a240158046113c0128021003e003c6af80150fc61154228883f10ae032c074808310be0e7422684e10759020e201885b001e00543f180231abe115441f844f19060bb43d08557032a196c40687c3077610d464c40159abe008c227808310ae005442182ef1a7a1604698408388a620fc1788d1a802b008c22780150806216c00786690cce1a6c6968800802b100c42d81951abe008c00782f10f5e02c463f87a50776152c391875f002a2c7464c85a108620d4c3a38823010619e4400869b162a004c13e81f101b20dd2041c00f062a0cb4400869b0d090056201885b107220c400a87c90f961b0450482ab055e27cc146828b065635f423e8d1d087d014e66889c68047100c42d800f15a2039c011883f05e20ba417687e30f761e840ca85570cc22034029886309e234e42d788030f86100c42d8519146602cc692876680a7003c201885b01ce008c41f82e90f760bb43d0819505e21f8c56885570cc220343a28abf0f3e020c42f805305822d9a02bc61d1a81014e007840310b6039c011883f05d21eec17687a1032a0bc43f18ad10aae19844068745157e1e7c041885f102628b450e805300ae0ad4186810100fe031c1e282cf037607ac13e88670c22165c2d085cb1322200215ac00f01ce008c41f82f10fc62b44201885b05da1e842ab8661102628b440687450f860ba43dd8195062a0abc15386531a7214646af8db1016634940dd88768047039c15a884707ee05640aa80231b46212c1c589dd15a2003c17587e30806216c17387a10aae198440b86c3101a1f0c0418839106200541aa8a470d22) (ReplayFast.packedGroup 6 0x26ca20cc2db1a710ebe42e8c0a871713c45b342b58aaa33ea0ffc54b102107962a58ca88367023415a40c3805a325a04ac2271909024e1318c528123060c1c5408f809e00443d24085952e01d602780110fc501ce0278a6680e3004401940518366149a027c04f00a22314042857511aa15142b888d10abe23242bc88ad04fa01d40398071075e31f453d898510261fdc59c80c30d4e189445a875b11b219ec341408580ea01cc03883af18fa021416b82d51ba102160ff88d900ea01cc038804f1182021446a8b11119222f45aa8b4a810b22e402788c100ea01cc03883af18fa0214228865d101a20543a286f9012623440f282af014602c4454807500e601c41d78c7d0122023c6de8d8c8127013c4608095012601cc03880751882192c2f78da683cb18a40ff88d9062a013c32b86a71899021603a807300e20ebc63e8051118a0624291852518820e0446888b908320214150829d03ca013c4608b23159222a4456845304fa2cfc3af881a883301d40398071075e31f402888c50a4a22e41c0804f11821d2c3a286c1101a106446a8b231152114c68b4419956622e2042c051118a062429288b90a462b744668c4111a20e042d0808503cb265c46a408580ea01cc03883af18fa30d402788c1031221c4042883716462b2445488ad08a605740588bf704fa2cfc37a875f0fe603740718c7b026e079461d8b5b0bea10624cbc051118a062429288b9009e23041c084510cba20344fc843900ea01cc03888b9009e230423f88bc8df71bec3cb41ff83fe168445c8051118a148c0c489971152013c460849300ea01cc03883af18fa2c8c46a86bd85ae114435e499780ea01cc03883af18fa0cb402788c105aa02c415789fb1b8114a61c085288eb707fc6e785a1119a166410c875a875f0ebc56288d5132e0b844564997875e0b4402888c50126023c64a43af80a223141d7844f132e235417588209baf0f1452d43af958a235445c8051118a0ebc2a285790ae2198445688d1102e09f43618dd69673168456e8b390c65375e56288d5115a013c4608051118a01cc0388075117a11fc36280a31bae06a43ad4dd7809e230415d82bd05d20c5440d88a8875f2b1446a88b9009e230402888c5012a023c039807100ea22f423f865d101a204c4fc87d308720e042928521075e06bc6208add07260e7445688d1119a23242ac8b1e9bab0bac5e84dd383521eea566c1571599373e2d281fe9b3f0a9c157828d016d2b7602888c50b42174456e4d5581960ba41654c4180a223142d085db15bb07fc46c4ab3809e311446041ff9172013c46081ff15ba208c5268ab3188a2352559cab3158b0bac0288bd1118907fe02788c1156622e4249867105a201444628093011e208c5268ac511aa0b8445681af03fe15146cf4ac5958a22b416f8c40956701cc038807518fa2acc1688dcf05aa22a42378d549b9f0b4403a807300e231f446a82dd115211946aa4add9172013c56e4ab39b9e22e402788c109262aca6e7c07500e601c463e88b9009e23042498ab51b9e374662088d49b9f22e402788c113171144249898a99ab0bc466a4ac580a223142bb8093011e2b126e5c4ab14812b160d78ac49b630c8c3394d1b845e08ac0f54c8d830606d260ec33d0d112e7610c8598932f013c4cb88c0969b27e421c4ad5838e0b1a125c37106ea092c13f4acb83021eea539c4f502da145a3c5c55309e2346a1c1c60d0d2209546d94325864a1e2a028c3831b62140c04a808f00a229cc46485f711a2118c1c88d1494e72c441c1c04f118223541c1899788a222e2327c38916910e0e02788c111aa0e0c46485491b3e20543dc880d0f8613bc32788a902ba29cc28a899707b230724cbc04f118223541c188c90a92367c40b86c30c9e22a4171815d101a1f0c53989c11596205437c8db10c1a182c2fb8871010a20dc4cb84b10d1a01bc36c837306e21ce4366827f02222b524cbc3831192013c46088d50a92367c32788a9102a1ee46d8860d0c1617dc43880851b96265c0ae8c8c94e7013c46088d5070623242a48d9f102a1ee432788a902ba0b8c40b86c31b6217dc468860d0c1618042f78871012a024c04285a110ee1934351866d14ca17143f08dcb0db12996116823306e921de1ee83d709ad193e6d88383119218042fb88d50196119453285491b3e20343a287c309de0244047808500e601c441b807501d203b45ce80a305da31f44f988ad032a34e464c82af07b60cac1968c0e870723546d885ef009e2304039807100ea29cc6cf8813102e28b4361838314ca21dc1ab85ff0c12093446888cd06e6193c0ae8567115222b40658257173a2d3243bc04f118201cc038807510ee34be34984ad1179318e115827e90ef23541c18a6511720d646d885ef14e6367c4098a2d1a5e013c4608db10bde29cc6cf8813145a20344fc8871010a20dc1ce8a6b18c2150c2b688d1037622b42fe8877031a318a697c39d14d631842a1856d11a206ec69788ac87070e0c46a4dcd85d20ada6e5c04f118237262588dc786b21a4a1c1c04f118236c42f78a731b3e205c3618813145a20344fc8871010a20dc1ce8a6b18c211942a1856d11a222e445481bb115a17f42ff82e304fa31ec43b81eb06b20e0a539c5450aae29ca6e2c5451b870bac4fb4dbf8f22366a6dec04f118202fc0658dbd1151))))) (q (q (q (ReplayFast.packedGroup 6 0x38274fc159134936de4838db712e53a76719869098a30d846284e9b92de2c7c4b94e998c1a14ba74bc30d0622099410e4e9584820d3a749c32d12313a4641a86389d1f2ab448a4e1f806a387a746ca210cb13a2e745888712293a2e4438bed1201399e733868e9d13242c0ca88f6880b1014209864c9d0f23fc30089009c17004c073c0e70d1d074e70581d3002138d671a89069d0b17cc4b94e739ce624e2741c6db0b253a061968bb2961f25ac58789009cff086418949e588a2124c4f24e7d92da35f44804e7b80220744705ce0b002139e626189229cef075c1634e7584fa2caa739c9730926254a724ce4912d139c615e82b705ee02ea737cb9912e539b633a831d155a2422735c31d065a24223a6c94f0e9a2482734c10f06e9399e3498e370c023972732c5a50c65398e494817d122d3986493817d12292ace55989169cbf24b44908493123939761aa89249cb70b9c15b4e598c7208b43184e5791c22fcc47b420b860e0c0c128820a9cab07441674e5392a2268c4a74e5181620052727cbd9117d39366c681989c9700540898b48864309f447e4075864201d2439c8730cb53926249894e9bf324cc6fc893c9c8f165c133859c9c8b07140c34e4380fa18926fcc939098624d2606cc0d1bf137c64a68df112a5390619183069c7f2bac4954e3d92aa23bc229893a9c770d544914e3986aa24b271bc355124d38d60ca891a9c6738cc2fb85f312c538ce4b2860112d538c622888fa9c5f05244254e2d8be236ea714ce29126d38ae1448d4c9c5332dc49a4e27824e04a415e4e2585d20aea711ca2f124536f61368dbc9c432b4415e4e1f80621132708c95f1c2225d270ec6891c370cfc1a0838f00bd386649285f71251385e53d865a907b24b40be891a8003000441e42a585120a924ebc9d7109122f645e8908919b23344894e1592de18044b44e13924e248c4958863125133e64b0896f19f225ca708c967098625c2707c93d1632255a1a6c05b00ba0d32706c32d1221382643d8e0912c1382e10981869c1325bc2d189729c0f1a842734e0584da09942cc4e03920a24ac00289189c032a5449646b385121aca00ac0150cb137fe27b85309bfb27ac4b94def9bde24ca643cc8712d937ee4ad860112b137e64b28b9f12d52d965b2895b09ee25626fbc61f082937d64b5890312ba25c448b84f1083137ce35386829be3130c4a7478b92de1e2c4b04def892625326f6c4f119f937ae0a48143062537a64b484891285379e0ca82d303d9279e2a48db313ce196a302c1bf0c0a14c26f2c3430bc61a1254cc42d1531378e2b98b389ba307246e84de18ac214f25edc0f317b52fee1708bfa9bbf340c2d18cee9bbb23ec2ac8952859b072c1664ddb865a0dc26ecc39f0f920d7c1b080749ba3158429f4dcf8a86185c30c80109b7b097c3264da799de145a0a6c413029a09b40084c6782b2319a6cbc61d0c36212a6c6c7150da1235646a830a9b0f0b9c5c24d7384fa2e526b5c12102cd34e61738cb89a6f156447f4d178d8e00ea689c03f076506d63dd80bb00b206d2042c53d03ae021267dc6150506192a668c6091ae532e60e782ca995311544d04c97891211e264ac1bb1aa9323e19687611046361c1b88991155a08b444e810f1971297e1b78a5f054d321617882ef007d31ee17188ea98ef09f463d45e18d0e1a0c2f0885697fb20ac2778a2a827b203450e8ceb027a2ff4629c5fd03152ff61ae8ce117fa1b6452b413d99d6203450e8ce10d26291c25a86d9131a04f452b4215842a0042628c35f002131361a0833f00bd310634386830682211a61dc3b91349270e34e89c28fdb1a4452387ec981708cc6894c05845e365a5bbcb7711fa15444ac4b778a92155c47f4a2992c2155c483404f809e28a2092c04f02492b660278ad89467013c51949c3809e270a543c04f150d003e027800e90af013c42b4847809e211a2eac04f0ba9210e0278842907f013c41f4839809e20e2418c04f1061004602780108e53013c39447c9809e2dda3d0c04f0f911e7e02787a08e0f013c3cf403f809e00fa02fc04f00bd1b26027870686a7013c364414586220c2c0a2835297ef15240cb89c104660a9a5c3c5650c2e0e6c2a04b6789de152428a4b0d85da2c325b1c2d713092d662788cd096ab0bb45fc4b3f85aa31da59ec04f191d2ce602781af1a0e14941f5812495a3013c5684b2389a2030463845d7809e175c2cc47a5809e0b2c29f87a50a792c465b18c9895bb154c69b421b8b3a165c133821a937f013c4df8682959310241e249d18ada2742562c1a3114127762a48b4b08fe17dc4ee4ab38b4a245254bc5491225299e197827b06dd26ee23c8475026a35aa0fac04f03ea00fa4d9c4c3122d265e11a828491b3027c07c48d58402164a468c1d70a7923363008914919305ec10548c58e821a4c347847504b20fec3f648c1953619c245ec923032a23d245cc9290b6a248a425c04f109522b64568934916b13bc5ac48ad9226253c6e088e891532ec44988489127d21c6229815d0f1e2ad241bc1cb058d204605882d518a12006027801110011f8e1d883b307ce0e423d2c14913751d6e1c083b080e3013c038400583b60012050c295014118862d78b3c8c3f187c04086208e9702345c346c188aa345a012c01b004905f614a817c8cf700ac60245f585c6) (ReplayFast.packedGroup 6 0x1efe00887be9abb16ec6ae4fd18516066c1574e719c4e39c27e7c0b11af5177e2ef864a9d53156c29d4ce19df2238422888e494af33847548a568d7738244bb86ba9f9b03ec1834237846e08727e5c27b0b5218ca6f0c1cf1bc13e8e0638fa29f5f16a413c863290ff0c7c4b88faf12b90c7e43f831f12093f2648e845112413f1e4a7854d12a53f1676682750d5e0c641b74fc386321aba166c2d1059a29ea7e0cd4112393efe2498e6c9827304c47b4eeb9dd6202a0e6c56d03993ef607088a69f772ddc32d4fb9838e0b3a7dbcae31342239a7dac3a10c9507e601e81f89f670bb401e81ca9f6322bc67488aa9f5f155c4814fad92c232644834fab92c229e44b44fa98352149a3cac7950cb53e9e1ec83d309a13e964b784f112c128ce48b85531221160e2c18a329f470ba416441a7834e148a4dacae3136a2d9a3f8c7f10c613e864b9855312c13e7e4b98af7120d1e2e3c589729f3b25b44af85ab12e907360e685409f37056c1b84f998512297a7cbc2d311b52aa62aa8aa89f2b073c17787a5170906d634d866282d306d4419411f823e05a27c9c9311cae24e2551caa30021098e13182670a793e4634f85631a4d173e10885cf0b312f3602d8bcc9f1f083c1884f8d84da188a7c5c033006a14fa7c4c53f0a7609ac3114f87927217cc49b4e1d9c3a148217cc69f0afa0be27becf7d11e13e1627b85929f07153c57b4f8192e62f2c4b74f7f850a08d411f830a9efb23a447684c311cd3dee27683709e233c4449a4f7990c2225c46589a48507216444888c31349072e14181cb03f9099613283109e43124c7904f778b5624527bac0cd10953c867908aac885f02c407143e787660ec41f3842e9ee70bdc5244f718d4a23525cbcb9713953dbe2318a80972f01cc5184a0b85de2e5a46ac2ef141519e622986788cfb168433e88d4906f0d7c41b4f6d8b462e0a78ecf1d122d1c461778710848b09141a74a8d81962a327b5c03100660b2a63ccc7915693c6678c89528bd7016c02c85ea9ed306a47784f6780b206c43834f658bba2e3a7b1cad115b20ae40d880b900bd3d8619586ae9ebf1b1c3668039032207c27aec56f186533be6778b1c9367244c48889b312353c9623785811e493d6e349868f06a217bc41c4f5985e2333e2378cce9eaf11a44104f558c7216dc20e4f538f2210ea7a8c2f5141526be4fc8a1d15fa26ba7a7c1bb19952a4634f857b085a2a427a6c2610ca13d2e55588e69e93172470247f988d610b43fc44958166125421d4f45816610ea6f2c5b9032e2702591c0191645301e2a58c068d9f18243674a5799c2295a5ecc6291e89178634e8de50f42178233cc2d50cf12c8e5ec8b228e9721bc3a5489d81162272588c54b162109262a382489e8f15241c14005852a00120dfc54b037d181627b86049023114c4084f458a5638ca720c2891c813d0e2a4865e9d7b0f3475e4d5b879a356a027c245009d3d06044808b06e93cfe2e885229e7b055c2694da98bf636a42984f3b8bf2263279cc09904153cde33e8bc910ad327e1788a4897c728bc5f18c9e9e6b06bc72d4f3383522a1a798c3e90a410be623682f89a8b0bac6a24f2f88da354217cc2f90cd53cae1aa8f2a9c8f391c048859c8e9b1d344a8466585d61992795c31d05123caa796c513055937c66f889569e570b540588cd999b2323a794c65104c2189a793c11901753c9617c8668935f26bc15c4f239cda3c8653e8dc09e3f248c47a89091bbe249a78ec9110b46245278dc911170623ca78ccbcb12a1147e28f89289e2f17dc4b94f158bee2572721c07f1c8539e673c892897af11b45eb4f13830200ca788c601126d3bf60598efc8fe31f5c3f84f0f8bce069c2934f0d92a205744754a9d835e2a72762c3d91d893c2e48884ef12253c2618b89169e0f25ac6828900911713dc4454f05828205240764f038ce219d418e88b89e030ddc2974eff892624d250cca2f124109263e987f70bf636cc12486328c5717ec3158a1913193bf605580249df713bc4e080250a293be622b8455126129165238a449def0b5c4894ef595d62492779c2a10a311eae499845511cd128602687ab09413bc610c81869ddf29a44b9412185ae237208fc11f02420ae2776c939098624f2132c26506193bae14487fc9dd308042ca4ee785420052772c31705ae0dba771c9210512243a770c10f04953b7e150843c931318844c487cc9dbb1f343664edb945e249276cc12700bd3b5e4c489909dab208c6478db986ae36e2769c1bb058d3b461b0835f16793b3e0f289891aa5206e40d80b69d9b0224045837287e70fcc2974e4f9c9e22dc22888be9d97027406e4ec9895e12c44c686af1d8f12641988674837f06fc3068db29d8b0f7428a4d5f902e1b0c4068a1d0662357c33a4d6d943a1f0c2df8d6d16cd3b0e016802b0a6534c613b8d3081df0cd40774c83892e320a646c237191936e65818db89d830e242df85149d7f115406e4ebd87f2356a569c7c3143a2b4a75dc00907293ae6216845d09cd3ade1278594980f182c6034eb5832a2d62759c965111e25aa758c2e105c6236a757c9250c02249a756caeb12393aae57589089d53127424d86cc9ae70c746b9451f9c662baa092c51f0ba60492753c44b07fa1fd43e889f09d4304e47504ea586460a241804ea385b60b9446e4ea18262)) (q (ReplayFast.packedGroup 6 0x6366ef890d1bbe2f2c1ab835910fa22bc2aa85a315ee1fcc36d89bd07160ef44c6872d1b4e064c0c682088f030fe410487310f0201bc25a8ebc9b4f13c42d18da69ecb15c47b24ff7920216ac47e4ff589f61d9c0bb85329f2b00844f98f95055d3c6649083551e311d562e8816719650c26184875508f13e262af8f889fd717bc57544a3937e08ec02784a2960320e403b440788c615d4580839d076e101c1f345e78172086e17482b882cf059c344400f909617444df89d3001e04a410d412d8bce04b27f4cfe9056d2f862e48be08f5f26dc1f487ae8eab1cf43aa4fe58db23f76399824a9faf0fdc20685989ed708642908e3d1e0f0fdc52d4eef9736046c73f45399e2614e429146158c2618540084e9793e60aac01082af051a0cac68e4a8385a606542a584ef0f861d1458e851913e60f6c1c38fdc823f0bc45fc8d551506047a5ebc69b17ad362e22a89a1101a1d1405885530b72005405882dd0042144c6c582af022a34725f8cbf10ce139c623486a487e7151c2fc83f30c610e1635683850d5d38f62cc840d0b39387e2cc859f07ca0f12705c2eb056e0ae46468f27062134861968d20842f0d7c10b4e0784fa15540f54dd180fe02041b14d6b854210fa1f1c3e315911e3e058815d0f1e1102697c931095a24ba450ceef12d11f8e10c83108c7f18341ad869089cb2b242cd444789f21d9a09fc13f09d101d6227839d19c201dc27280750abe06a46e98dd1076e148c168803f0bde16841d984170c7e2a7c0a3855911b6115447b4075889e0e746708447089a2a2c2558074888f01dc0ea84468bd317cc4754447888e113c1ce8ce109ca01dc2f48565153e15b42a28543019a365c2f7803f1142105c20387e300223e341688e76953f23b422a893891430eb454f8d6b1c0d1f8e32d88130fee3c1c0a386390b460c82272c07709ca157c57744e580ee13942f4c7e30a7e072401f44e580ee2bc42b2856d120a00fc4b885451a5e293c03b85ef1c1625d46b583ad0852101c42b84e5019a17a2272c68509ca1a222f4cd97002217a412188a09ad70e4454f83eb1fae1a2409f8d6a9c17257c4a4893b0b6a315441287f715ed34be25584b900eb12ec417807499c3338471e4d0d90de2162311c61d002101ee29e8b7d0c4501e62f9897080ef01dc03d8079002117362e6842b0c8d33b60e7856714a1225649d84891291186630c861700210e6e1cd889498fb0f545ad4c2f9282155447c4bfd92c215544834ba99266154c49c4b3d85d22fe23dfc46b007a1efa421c68f04b21a4a41fc5d10d06148434cc3e9107d08ee34384a51085051667688f881b30bac15c408f81b21a6459e833d028a307411d82eb057202ec7938b7f06220864047423b8476051460e85e70ba20cf459e8f271d2e0bac6e9423b9b4206a40474145867a05147388183011d036619e86850d0e0fb442581450476017c738812703060362047c07b00f201dc0474b3d867a0bdc7f28d54881f103c1f34b158e82358a425c33d0d0a1a1c4e988470bce047471381a91d2d20c62da8ba4823f3dcc233811f01960ea42264801975224ca3f5c5571d6901c624d85b10ce1004642580711002004201acfa7087100460088d2f0fd61a4c255803510961174226467b94b2182c1fe85348047194c145828d0d6219ec01186dc8be317c47c147af8ba230ba19fc7af067d1e9e23c83d10ce1127e3d383dd0d9a127c1188d2090070b5c647480186a20b3a3dfc42d0afe0eca3d7c3531fd5039e1448bfc811f118c0088035109611342558e0b011e1ebc4258071139631f40088803162a1a6434f88011e421faa017c469005d023e17880111ed500be2bd8d0c8027113c008802f0026387c25580e6805f2cf42278011006a00bc7fa880308a21fac70f85650ae220c4255808f07220d2c02d87bf0d1d20c621683ac8f7f17bc30088310f7d3fd659e844f002200d401783b3085a1fac22888029fab016410885d68afb15f43334f8b872611322bec6690afa1a92527c45d149d3d3e01e82f31fa93a7e23f8c73895a21c2590c3511e9d047e17b8b2117f2050408f4ac5873a2c0462784071f11139e0e7856116fa37847c58b81158a3dd20b3c3e91c4e129a091c4e709d6048c0b34b3588220eca510cb3516311dce510865a89fb28744fc8d9d0ce210e4119811107b61b3435b804d0dde1dcc3f48e9f016a0a7c63984fd0ecd3a7e004809b0a0e0e32639c9f908720f6c6398e9f0d553fce0048099192e11dc687c3f907852cb65968d0e99cf0bac6734fc386363f0a673c46319cd3fc65c3884a9fdf25044a585ab12891bee37d80e29fdb24a449188071249359e2db8d669fd71a1c2ec87a09fd306c402f49d1839e27427f3c1950aaa16d45964fe59e260ada7f1c8a91296255c23f893c9fc311fc4384fdf8d360cfe3428683067e1e827eec7450ece1dbc157828d1f2b1aac19586cc89fb34cc27e85c29d3f1dbc14585c309fe1d9a66cc32d19b11d6e1c9875a8ad715ac7ca427186de0dc41388e9e9fb7017c4238b8e9fb313bc5494033806635524d1c97112ce268c4b64fd788520eb454f84e89fab00c47e9c1a1038e07ea6c5c2dd051a0294155499f813604444cf44a38d361a1434184a310ad2816196827d1b160dba10dc5d50a4e06c40d4821b07c6017a096c1b10a45041609681051409) (ReplayFast.packedGroup 6 0x11b452943d185b215a44908469036a24b4244891e85b30b6448e891f0aea0f44244847f125a305c49043d18f1218a448f83d105b215d42348a8505b215d449287890bee2d7446f891d109222cc48480b105aa2f4460b892d05de39ac55688f50d1e1a446bd88231052153c13e8dbb06ae194c3e886c3197634a42dd8cab0a5d2d7666a82d88f130b644948cd5123e247458b892d0912409446f87131242114c4388789121127262b789c88afb0bbc2be43d19756248216cc91d123e31c446f8b5d194a248423f84ad10e224241e882d8994b2d746388925123e247446f8469194a2c5c34f892d14c212247368909104602c46df4ca588d2237c49189291cf217dc4968a810d3628e447a8f97117a3c7c4848cef047602c42d083150d060abc23e8ca496bb31c446f891d124a114c4908fa714721c4c5ae4fa798e2237c48e89090162114c2278925123e248c42488b311022a0447a854b15061f3c3f981bf18863e9c49482d90bee09f45c184b50c7216dc4cc4fa7923a114c8114c71924a0bc4638892d199e39e2638cb1717ae31c44904d19962e2eaa638c91f175712b416c464f9d8a193a200c401049a1b625b5c4630ad22a125aece7912591e2648f83d1897e2c5c4968921090618a442488b319ce24943c4878d13f21e443a087b510462dec23a84d10cea19c41e883f1046631c23c4cb17125a248424184390af618a43c48b5d103a209c3a087b908ea13447d3837907e20e345d5841e96bb248c496892109062c8e21c83810ce216842904789962e24b449084830872366c314884911662dac1c3878916ba2c0c68c86cd0dfa1df477687570f6a310c5914eed88ee11d47f980f900da0f0a3c4c91d091218a4411881d104e1e443a087b91b3610e41c4902508ee11d404c81070e26248477684d101f20fc420f87890e05409625690238e2624820d6c1ad0f41408625d80c9149d407e24e901d815e1b127eecb0300e21b346dc8cd10d21043e0878fdca03735b47a389a4a03316e41948197144e266a80bc5ff202b0d5c3484f7185ae260450f89929e7b20c44944f1789623cf20fbc1f7059d13f64fc84fd1b352fb616d855717da14646f68c0f0466219a777c28d01560aaa1c2cc5f0a2e14540c783848e7f1cfc7524c37871a10fa37dc6fb087509c616f8270948b30dc5224b978cda2e5a1f9c4ef07e51e3e229878e933f00644cf4a0585a62812510c493144138b62a78e2c9a430b546904de58a8e3792728c8e111c636744784e1991f2122447b44658732119422642159ba20d8c13682149b6f11547284b9582a213a2586c9850cb6154448145d58e2217542e885c90b4225cc4ba89690a9a24f45ca8eef1c32196c22884551026255c47887f71b6e059401e8b0c9c331744388897512d2252c49e85c912e615342d0865910261fdc70c8b931e2e18c270cc5d10b9225cc388897512d2153432c88130fee175408185a11c313bbe17082e305ae241c478891b01722a72776c47f1e7938664b9854d1296235c451886d1e2e37f462190170c652e562e8893d0b9225d44b9854d1296235c451886d0baa040c2d0844f0cb2204c3fb8f171bfa310c318863306b209d45c9c48707a62d224c3c03d130d228666088a08e23174438881250b923dc2388c12508be1c4241ec90d02fa247a16cc68f160a3862092c5d1024a17542e482d912d23c5c41e869106a23bbc03b42d9824a17242d082d9122e24344898c6d11e6242c62a88250fee3e0a16cc5d10b92168466a8575202a3bb45c9890311da251c05882d909122e5462a4eed928623fc68f88e918aa02c416c8b9590461e443a3843f070214940c48d20972715d466a85d5020617442d08bd105a22e4c2a788f91dda236c244882301620cb43c88747055e2f9c21f4b938bee33544c8832d1b76208c5ca8b931156210443c88f911b61e4424480b1087e310c34883d3202f0d6413a50158b92168449c893511ee17dc2a78dbaa0270bdc4764f7392ae057447841878352061a776c90711ee315447c4e45895a250a661ccc311f5049617581251b85347e6f48934972f350472f4b718c360f9a56acad500ed276e4bf854d10261fdc4ed4a3b8346391224fc49b065a205c361880d0e8a293476a86d914ca1c2c24f815e93c3117454542f788de2a04481901319aa0bdc48b894712ba0654169832d197a25942a5866d119e226c4328ecf1dda3674244882314761d1c4f089a9051a347c15742f785ee404c3368cbd07530bc423780cb167a2d0c6288a8b164d0bde809892902fa245c17b866d08de32f47b98b27019635541648a8b168607445b88b97089a0ea4782501392e6307c34d8953128e12b406582f114820b2251dca3b054d1f66647832d0fb140462b4900f873a2bbc03b500d923a3e1c575500b807e101a6c0c2ef1b01007e34d801e9fcf0b4c4c9832d1fce208a458c8a911614026489817d124934a62de832f1a513e5e8048f9711b9402616a82df11e5342e6858312a00f23c44ab8ab512793ffe7ff8950842b01dc10a8e1ea00b03fc1895003929a25442d189529fff3ffc49b500181462a726d1c4ad02ba368a384c7f70e113ffe47589451a2224527fec8e91286253c68889129ff7247c48e88df1a22242261dc3bd18753fe62e585989d7b01fc03e86269b4f0d5448f4c6f98de244234cc6990d05))) (q (q (ReplayFast.packedGroup 6 0x17a425f856b08ca1a943de866518d51ef62f9856b12de3c847c3456b9c6632f45528f870be638cc2f48ac10d36315c78684ad08fe114c26988710f7a31ac361808f1c6e15ac63b8900958330fc7194aa5928e17cc4a244658ad238ca087c2eb0a96043a0a6c0cb17f22d0c10c8c5108ca0534205859e867f1a6c19f4a9192ca2a0447f827d17ae06d434d8a390aea244c7cb8959032a2a4411d833f062a0b6472e8f98952325947198ddf12c52a3e1c38518951317cc1c546e18ada2a922aec551048b1ffc5a041e386ae30b20ebc191119e219444d81d7091a123c0eec6cd031722e436c8cd10315075e4678865113606544ae819103120b4c17e85850cda0a545568823103a209c41486f70fa229343a086c311722a2408181591976376c37081dd03c2078c1a880f11d66036c32d80bf12e20b3c5c0855d03ae148c1228bc3061d2a2661d847908ea03e42598ac0800f02dc0038f389333098c4cb864a80a301742f280509083251c8098d11122d1cfe19688410e7e2eca420c629065a24dc4a289011196225c5448d9d05a6281413e854f104a20a43fb86c3161e04bc5ec8f830c72405c3478c430b7612b44cc473f904a1f7440e85a509ee1cfc4458841115621e447c83bd077e405c3fe88b9051a0a2c4c74a89951e38621fcc66d07f22ab470c8a89151f12244a3873f12892a2649c873f126d22c62618fe711fd21ee4b98d7512dd200e54680768e7f169471645fb8bf63cea39ac26d1c5d19ae2da8d408b57240c073896487f325a41fc896489fb122451743f98cda258c68f8b368723238c058892e83eb1cfc598410f95a61f3c4478b21196d00be336887b00263e740178f5916e100be087844f10f619b40098f9d0af62e1c2d08c7108a6329434f842d152219ac3238c850c4e1044017410f98e2033c43d866d00263e742bd8b870b42118c087869f085a2a4433586510c8e07d459a8626821f19b40098f9d08c63fbc43d857b11622a1462740eb891213f205ec26f0c99004e2d58b8716ca21ec3368013101a204c50e87d3017a15142bf8a591fde3fdc45c8ae118e502f643d810f194a10b400988170d86204c3e9880d0b562e1c5b285a10cda02f47fb8bab16ee03ac52c8c7306b213b434883730bde191205ec0bd05c63fcc5b8410f8b56004c536880d143a3c8c5128dc91d8e36fa05ec5ab002629b440987d3101a1b6c5c38b6515123c8c05e854912b6230c6fd85b3196e2e7c575835901d61b346df8cab0e560fe475b853681d7004c4068a1d160631c205ec1db0b56004c53688170d86204c3e98b8716ca3c8c43d86291d8629640758359017a36fc5b8804700820cc40ac8fe481d716ac0098a6d102e1b0c5448f2310f618a47668d5f18161abc6df873509da3dda05ec2ed03b63f4c00988130fa62e1c5b285ab14b23b0c53688170d86203450e8a4d15123c8c43d8629065a2ab47a0880306b236fc36c8047021d004e5c3887b0cda02f42bf8012817b2eac7dd401398e22c2c5b882ed10f631c47fd8451194a10b42278b0b16e200f41da87f90722016c32b8013151e02f40754a8f98e22c2c0658b7080270e6401e844f1e9e03b4019816303422a3c0094ffb98e22c2c5b88b870cb219742a28b771fe70b4416b8fd3807a313c7e980769f9f00f47e980329ef70d647bd4bd397a619d27d3c5b3173e32dc65589f098e72e1c5b285ab1d862a247918dbf18e618144ad4bbf891e2efa2d5cb870b553dde13f83728f631ec425b4f238b7e16c44ad4f1f897212ec0084e7995e201da5c3c87b039b15948074149839e2e1c2b28b8519720524008861904be072c0e683a70c9516ae4ac85ab12c5382654a82d89b8f0bb40658cb8994b32944a64dbf9b1e256c2e08f789b1f16cc2d582829aa3355469fc1d500ed32962d5895098e716ac2e088cb2036258a638c9370b5624ca5d5cbab05a238246398c71120d31ce7fb8bab05a23824638c2e1199e3e725d5cbab1fee0b7c5b84c4f9eee24425d5c90705be23c25b8c8eb0b56239a212c565084a191a5aec823149a19743498949095a25520a1c14302012b3626884d307ae2b3252cca590c16363a3d2c7a5058d294e50e80ee917b196450f80ee917312d46e347c7865a36721e8c50b1a7d0b663e38b5d125a0f445b88a53117219c4411874705b232f446f8569123a11a45408a85121222f46904b5d85b2007c3e3c9211756247416c8cbd11be114c5b8892316ba294c49483d1109222cc44082d105d60bbc48488bd1ff623d405887970aaa282474b87c697570b642b489f696e324741e882d919aa237c5b88c4f0d3624845d5890918e6247a627cc3f05b122c605888b096e30b645298b7117cf118c501c6a514052dc64968cd511be0b642b4891d07a211a454289091cda02c441187910e8e10fc5f38d2096bb0b645ae89230aba294c5b8840708c632143344bab8aba0bac799807696e32d744918cd511be0b642ae8653123a0f442348f57036a2a14168892d121239ac7e74b5d94a624a416c8b5d124215ac47a856908d206d4542892d1fce24225aec2d916ba15ac47a4b5d94a612fc278892705b2076c2b48cbd08c60e74627803f16e1294e52988df16ba0b642b18d5094a72d7416c8a6314a52d7623788df08d2294e4908b17125a24741e882d919ce3c8c48443d1923a0f4423f891e8f13) (ReplayFast.packedGroup 6 0x1aa2f4ca1d064619d46d883dd1ad22ecc55487510e8a0a245af82ad05ba006408986b70daa1c0c3778731000e0d6e055876700d602561ad835d012a3f32035cea50d6601ac04a448f943a0c8c0a286290cea36c41ee8d6917662aa43a88745051236742478895109a1adc36a86ef0e6200142f48b5f055a0b7400345e9943a0c8c33a848f1b6213f61ee8aa9051213f22b1c32305120c0c7208251107513f60b98766880f367444243df89ee13bc20385c9126612244a042f9913e21a44c74173846236340b9406b80d603ea0a2c751143a0a244c88355155a1684752820109fa17a4281802f028a0be449a84ef0ecd0be633685630c222fbc2cd84e507be191c34f8fe2828b1d1450e8323051236545558d9d0e8a2874191866d028a24fc17c8e508bd328744c884fd0c520a243a88355195a2ab41ee8aa90d6604243a285e913aa1b543f385c31d4a16345ea45e989fa0b4c2f488f709fa17a416a8f2511c117a616a8745143a0c8c1448d950bd22b147a588e50d3e282a562c2f919aa25322f4c2d3052a3e5c47e88fb08da272227eca1d155a1d441aa86b3021226441ee8ea5051232b45548745064617a400c80990daa1b4436687170e621bb437e8b0f13262b145af82d5016e13f407d806b012a1d9a562c16f158a066a587c9391556404a562caad02120a5417e81db1cc63a0441d806b0bfe03ec23986948bd30aa415682d305aa006c0b790130daa264c2f44aa9955222da559cbb50ec12aa650e8b31091222ea0b9c50902e52a9e247877294c3355460c8bf893c70c743b947f1962601da3adc37907851cfe32c867d93c618ea2f8c4f5051e1ff22f4c717033515ae0658b8100ed0ec62d88fa6832306441d4c6a503bb118c5304191832215a42f44191824a06441d4868f1bf217cc5c685f71bd223fc4a1885d118e224c4ac85b503ba0ec21d4c2f7160a0b6434785ef08ca382c19d82eb0f7632343644191824a37e40c8889b10ca233c481895d2026251c4b989650a963b3c27782df096a12cc244840f14da1b6436683cb0d1a0ea2207c5bf154e3b021e5c15906622f4a0c8c1251bf212fc207856b1bd223fc4a1885d118e224c4ac8555096a12cc2da83b11046209440e87910fee1d0457b8b5b0bfe1b644c68785083a0e241e58191192d15ae2fb83a995d60b64175807707522b2c214cabb1995103e234812512d20bac03b8e6f05b20ea401f87bb15963234665835118a23e0421183991c160eb471e83eb15a10fe6565821519950ec626185b51bd219c20eecbf1103a1d040ebc4770b6a19c441187910d1e1a4c42185fd026626343b48191079a0e1c1e14191955210fc04c8c5e82ab251c2568952824b15d42108155201e049421441558762306c35284bf084233542318f97007e15d4232840f0be2055443688a311ae241c4a58973127a23c44b789690162153c5a781d70fa20644302848b090e07720ebc973120e153c13e88d711461fd45b88f9e83231e443e8843f0eb63a6a0aacf9702aa240c4768e631272251c4b581e30162122419683f91af6208c146874703ae34820aac1910ad6055439f89348ad71cfc4a141918e7e258a0aac489166e20a4361881d0e8220943fb88230e8e1694196873f1e8223fc474885d112609f45028bdf1a422cfc0aa8cbb0c6e0d5c0c888350ad517c648d88f3122e242c4868ab3122a244c62a8b910be110a659a852288430ec42ba85e8881f15d45624407928a122449b43e788520e3c1da43b19baa2c8466a8c1b17a2118c2ba8b4108ca2c3c01f84070762103c49c893711ee24d45c387d107cd103e2ba8b0f168211942318bd1183600fc20383b1081e330c47988f91fc2236a207c575161e2d04232846317a2306c01f840707622eac3c887d11ffe21047fe83e789ee153c2978393081e11341d983e70586105c2108c4d0616206429185a10fe219f25d5c7b717561a3c2568947170e25125d5c8e91286114c6d14b878fea1d842a78a2517422e7c6798faf1112214448688e3096209f42f8901717e6263431c83d71ec10ec601f8953117e22344a8893f11f624c44d8894f04fa153c1d887f50be22dc631c8c43202e062c1eb8cfe876313dc3c887d10a5e0e4c207844d07660ec41f382c3082e10841c08639189a10fc3f9847d0db619f43444b4f9f5e0ca40c887f50e8e0aba5a0cf3f0ba22cd640c85211fae1672590cdd505b22a54587c575182d024679f85d11c8e14841fb838f010202442064a9182ba0b7c070440d8b32167420683c48b571c4c69385750ad20b642d5846917322a422d5c95d0b56245a570c30b13570d841af80108f7b05f416c456b8da630ec38180f908f11196232856b0f7a25cc55289ab011e199416c869b15ce315a4d5cc6b0ad61ef44b98aa51f0e404c2328c171d3e315a3decf870ad6404c3de8c6b016225ac30488cf10ca226c7198f2b065a0b544948aa5091236746bd8823051a1e443a3843b1a42113c0eb8d8112051ef62328dc28bd32a1473886648ad711942f4866905e215aa2f4c46f0ad711942f987bd12a235147c385f30ad625bc2f48489128917a67c385e918d602c42f9856b12de38cc23285ef1356076c7478fe7104630f43c88b4f087e075460049ab9f0e17a42f9856b12de38cc48080b1155a208c6c0879113552b061978cde82ab0d640aa8dda8f7b)) (q (ReplayFast.packedGroup 6 0x6f4453806b19ce233c10587fb0d860b7c0848f408417010c032804500c601040308f790c521194045808d0c6e33cc2d085a30a8a148c46141bd812a216c46940d9810e022417280e2812b010c022806100c6019402082ad0506155c035820b11ae036404a8f7915be06f440a83150df20adc051808701120b4407182e9114d0ab610588d701b2028c04a804300ca0114031804100c201ac7bc808701120ab454382d10cba06dc40a88cf0df21c1c07180b9114d0ab6045808d0a8a156c46785a50e7d082e17080d9014602540218065008a018c0208061010e0224105828315be205440b86f90d86038c4538dcd062a3d02105c0a3010e022432e88150df2038c45380b9108e157c29140d9812a082c45382e501b2235c15e831506860d147a08761149a31d433088c30a8a3f6a06cc20b114e0b9404a806b0cba203450e804300ca0114031804100c23de415e8315177a2ecc2d080d9005d082e04a82e10cba205c3618f41062a0ba415f41bd914a196204ac2e10cae010c032804500c60104030808b010e06f404a88d704160a0c2ab8c75102628b40f78c9500e9082e03a855f017204b47ed409580d6082c45b8451117e408445d8489012a0edc2af8619036e233a04ac04300ca0114031804100c20254141420b8cae01d20dec657037a15142ab88c300ea0ba454341bd857a051618a8ab31e81036660888ce812b00bc2ab8b2880d7025406c88d305c20514461806b036f022c0468559060e214c0c488130a461fdc5c5414581b2234c10588d7011602346be855710261fdc0a28c2b119d05160de80d98416051446b808b00ca018c03080450082023402180d9117e339c46782ad036e0a0c2da863b0fe6287441888ba836f03640a281db19ce06da156c14519ce233c0ed8555118606de42d900a81b3051404a81db1f22233c0db80d90aaa108446141b785a20b7c334846d114d03660a28f91119e025410588d7055a3d047668315063a0d4445980d91e5e3c9c18641458416235c045806500c601840228041011a010c0a288cf036e0a0c2da85550c76082c46b88af028a233c021804500c2018c0328041036e0a0c2aa85b507fd090e33e8852836f051446788af0416235c0ed808b01120cb41698375055a156409288d2828b05140db8c15118506de457820b11ae025452881bb036e0cb4516876305a63d020f4c2db18e906de0ca808b010e0b4c0f44145915e02540ed806500c601840228041008620640a28283036e06e40c0805d048611bc467861109ca1502237c20b11ae0254045808d0b6a155429e85ef0c6a0ffe67887f4828b076c40c81890416235c45780950116021c044832d05a60f8c46783ff06ea234c3b0875f0e4a05140f488b3037614f45be853f15c21f2468543e38b920f8c61943ff85b60c1a1f1c6110b360f845648bee860f1564183885286b7196c183c9df0a01082e10588c3012a17442908307025a024419e8c1d07d21e8425381270fe10c1e0ed809504162d04461420b812a0c1c469820b05a20b7c334846f114d082e18388d30416233c2aa808b01120d6c04788b3055a0d541b942ad812a022c04387610ec61c943fb82ac86b7025410588cf0aaa140c0ed808b011a3ec451687250ec61fd47a0863b19e60c542d085ef0d1214ec1f18596860f082c4678555012a022c04382e11302204c3fb8a2d055b33cc69581ee84172c5c0dec8d30aae0b8404a808b010e196c4098a2d03de06ec5284095812a0b840de4095812a06f62b488d282130c5457240b784721e82052c69b04750256021804500c2018c03280410abe0a0c2a281db0116021c0848813145a3ec40f78501037606242b288cf037a02dc15e8095014906f632b8d5500e905260668d968213010c022806100c60194020855f18ea0a0a05bc3151302292c7a040a58a8a023432f88130fee15945ad88ce812b028c2a285a10a26025432f880d13f2159446785b5116e235c5d38440812b195c4e788b700ea114445f839d2042188c2a1406b984e233a006ce151f55001e61481bd14ee0ffc1ca4005943a36c4191867507ba001c118801b000a2aa43a8828906aa3a9435981090daa1f9c3b382310a1216342e140078e8a0a2419182ad00322d7c0028aa90ea228746d8867507ba044c0038503001a1adc43587030dde025416e87670b1a0c041838133013201ac07d4095828a2aa40028a1d064619d46d883dd0e8a0a241568019000e140c089800d10d616841ad8b5f05a20d541698cb7120a05244b3400d851228743a883551959001e3a2828906460ab450e8675022636c41ee801916be05145548767000e0b74052889f12be34cc76e400785121d9c50e8db1005e16143a28323055a19d408983dd06b600645af8005028a2aa43a88295000e257c448886b044e32b453d8ced060e256404c84fb09f21ad400687030dde1cc404a806b9b3a02da003ca1d064619d40898db107ba0064554875105121f343b786b70daa1c0c3778731000e082c244806a86b700143a28145157e25c2002ca1d155205142b188690c5224ec52b872b0dfa03bc24783231b621d443a28289000a13f41ad82ac8ac7123c50e86291b6216d46b48323176619d43a885e9000a13f40848e410ac605bc6c8872e89fb006c50e8db1064613f433a406b943a03bc6d88751051202ac3b380fb0266) (q (ReplayFast.packedGroup 6 0x1a8c14a8029188a204c40a87d30df214dc408889710ea0d6c43c8a950aa2220429a85ef00ee08645c442bf8056009c04a8891057e0c1c44d854714ea1f540698de71ede21e215fc87d057e226c183c69f111a0c343008897060e22045738888860f01dc1838f5a861b1a3c183c4ad11110afe04a8891098617dc451808f15d6220204acdd51ede0afc43e88790a5600ac01682d30576226c2b780950a6e225c3888c3317c220642cc859d0c260fda04ac87d11461f3c50e8094857700ac013802d0bee153c15d42bf9baa21f47b788790056009c0168b17113617dc2a782d3057714d43908af8828b0b5c43e408d9bce21e2045c55f073a14fc789852481131d5c23b4087843201da035c07f15c101964a38b171291018e24d8b6080c3010400b8b79007501160208017004e2692020c04500d622ac0208a1711a5011603588ab00820bbc469404380ee06042914041811a022c04483070cba205440b86f90d860dcc1a8804100d622ac0438089058e0b3c17683fe8083010c02088ce80870afc457808d060e197440b86c31e820c5c45982bb11ae270c186404180c2018c02180650082011403588ab039e0ebc04683070cba204c2a68144860f0c1c03588ab06b70bb4401430d917e0c3415f88af011a01ac455808b010e022432e8815102e1be4361837306a22d54453835b01c50ffe05f8fbc857f0ffc04682bf0116022440b86c306e60d4459e42bf857e023432e43ff80d622ac17383458f76068403b42bf857e0c1e18388a6857f01ac45581b785ce200a0a2c7f719e617bc03588ab0bee353c46340d98af22ce2046c2d100d622ac1718803114d01ae0db88d305c20184031804300ca0104022806b075e06dc46985510116022406c808d11ae196c40b86c3028a17bc30088cb1e820dcc18e8351160222ca0a2c06100c6010c0328041008a01ac1d781b711a6154406c808d11ae196c34883510116021c4098a2d03de06ec40b86c3116e0afc453845502890afe6aa82bb115d0516030806300860194020804500d60ebc0458087036e234c2a8865b102628b40f781bb102a1be404480e1017e0b3a06cc06100c6010c0328041008a01ac1d781b711a615440ed88cf0bee33cc3fa8a4d1619023604688af01b2178445f40d980c2018c02180650082011403583af036e234c2a886bf036e234c04688af00c2018c02180650082011403583af0aa20514030806300860194020804500d60ebc04381b711a61544280818901120adc15e82e90146229c22b8a550cc10236030806300860194020804500d60ebc0db88d30aa2076c044808d052a0afc4098815102e28b437c87b90d8614047d881890bb6036434e88bf1e820c54344847d09ae0c3622888b681b306dc46980d9117e22ec2568e4e81b306dc4698345061a229c06c835b816222da186c06b08c20c321a2c1b711a60c1c453844f00d60c3606585db085a15c45458bff1e7e3ca2183c455116d0afe0db88d300c2018c021806500820114035875d075d082e33685d519661d542cb83e110ad06de0db88d7162e076c105812511850ab62568c0c84170184031804300ca0104022806b075e06dc46b8b17119e17dc2a78cf30fea1f4439281db0a0629d40dd8429115e0b4c7d841bd867e16aa0dbc1bd036e233c030806300860194020804500d60ebc2618bd1118506f60de82eb115d06f623181b7119e06f4461857500c2018c02180650082011403583af0a9e082c0c482ad0ff61b0c41082d105770cb47a042ad919e022c0468b330c75082e0db88cf037a230c2ba806100c6010c0328041008a01ac1d7854f0116023410587250fea1e6a105c50105a219a20dec06100c6010c0328041008a01ac1d7854f011602340ca85b51486331c31d41b7836e0b4416f81bc836f06dc457820b1e823b3418a835115ca332c51881810061082e0db88af0ec2371439286f7115e022c04380890a0207bc0c481bb05d6272c15d80bf0146036c0decccf114d06de19682d31e821d7c50e866d012b2ab43898fe280d706dc03588d3012a0624021804500c2018c03280410506155c170835a80d701ac021804500c2018c0328041036e0a0c04a81891ef2082c1568555119e2c5c46b8d8f162e235c67381bd115d0ab60218065008a018c02080611ef2022c04685010e461c943e187f516b2235c58b88cf08ca168c31a420b85a22d4416f88a6836f0e7404a855f1e2614fa084c55f201d02560218065008a018c020806100d63de404a88af0212234c0db88d7055a082c46142ad85b606542ab87eb14de1402105c04300ca0114031804100c201ac7bc810911a6025445782db036e235c10588cf1822168445b8daf188a22fc65488a72042090e30c83b68417022c04685590b4a090a0dbc095115e042446982db008601940228063008201840358f79036e151415688cf0abe082a0dbc1b7119e0ab616d804300ca0114031804100c2302414181950aae0d6a0dbc2db008601940228063008201840358f790ab206dc105c06500c60184022804100860a0c6748a6f1a05042608488d7162e233c0358095115e010c032804500c601040308f7904161fd43e28d0311862c5c0ed8124821301ac04a88af008601940228063008201847bc8109037b0cb41698d711e810426032806300c2011402085a119b6363a04ac09511a6) (ReplayFast.packedGroup 6 0x45411283cf08e20aec00183c08fdb15343d885f70f0a1a3c1ff813b196d1ec627b85f7179628f412887b11cc91fae2fb88130fee28f4319407988ca01e2105c1af05ce082c56c47e796ee2ca23ecc02f0ce101e603c896c8fab0ba40188b428f9316cc2d882288f633a0c3f947a99aa62c0c114479b86563e6a3c0cbad12691d5621482288e7f0ffc11442f991fe130c47e404180820be20b9c04102e503ae020886a804f009c02080ea876301041d84731804e01046bf4725804e0104566418b804e01040c545fb804e01042fd449f8082009c24f47218082009c61d471180822fb21c2c041004e0e12200c041004e100237ec041004e406a36ec041004e1f6236cc02700823f7236ac02700821e02369c0411f851b4601380411b151b3e0208d668d9b01040138f948d7f009c0208a828d7301040138e968d6f009c020899e8047010401380228d6b009c0208d1c8d67009c0208cd884e3009c0208270820b009c02081048d63010472646af804e3f12356c041181d1aae0208f5e84eb009c02082748d53009c0208f2a8d4701040138efc8c57009c020862a89430104250467d8082009c77d4679808219e2330c02700823b52311c041004e316230cc027008236e2309c041004e3b222f4c041004e1fb22e1c02700822f6a2cfc041004e323a2cec0271a6515a6013804119a104f602080270279158e013804111891556020802713b915060138041138d14fe013889c804b009c02080248367009c0d940c38082030a29ec041195514e60208c248a13009c62f45018082009c52244fd8082009c603437b804e01041bd44eb8082009c5ee44e580821ea2247c027199111be01386ac88db009c3584429804e1aaa210c02700822632205c02700821b721ffc041004e1b621fbc02700821ae21d7c02700821b4a037c027008201ba183c0410d6d0b3602086d4809b010402642bf80821b4215dc0410d5d08a602086cc83df009c35441ed8082009c36741dd91fe23f4261890283af2e5c33841b78b3e102c70f41458ab203862a8896481a70f5420e409591ee156449c408588fe114436240698082009c24485b517e219c440e874115d2075a016ca0f1cf1009e0168893004e274443c4027804e1514016900f112500ae29c853e805318640424027812a227c0168893004e0b9416d88751aa221f2013c095113e196c442802d112600ac013880d1026287451681ed031200a443e8cf515f2226c60488a30f8e2222014c0291102009c0158813145a00b44498af906aa226c033c6910bde3182014c041004e00ac4098a2d03da06240f78229102a1be44068a1d110a025444f802d112601a40338029105a034c59e807510ea037c07080af014636844518a9106d60db434986730ee636741ee87b081a700b4449802b004e0d7c1b0801115f20e7c44d86191cf102560169011112502362f783b6805b00b40db808d012a22442a588d510f1023601681b7011a13bc60d8890811b00ac0138ec30faa034c04a8891028a02347b7802c828b00b443e81b703b9025604a802d913e0afc03b8145005a21e20a2c2ed151900b601682e107ed00b621082bf089e032c0db89e1028a00b400881630976261c54c82bb10f100b615f844f059a0514065802b005a0c1c32d88130fa601dc1d785371caa226c7a48896860f15142a6855111363ecc43c42cd912200b4015854914ee1f4c409844f057e0c1c0a2888d163222120a2c2d1019606dc4f0814502c612ec07684eb074e11320a2c0cb0022051459e82cc828b01cc6aa8144860f00b40158b6e857f21d4183887905ca0afc1fbc551036e00ac013802d0cbe204c51687d303de0ebc29b8a770a6a09bc44d8897112217bc2e48c48860f21d4183887d057e0b7401380291342205437c80df01622212183c2bf1612205437c82e30056009c014802d16de037c8008890857f1154442420b8bba2f220dbc46d111a0afc44f81b710f21544183887d07ee228c1ff8891085200ac013802d0416220419e88850cb6114440989cd0fa6062429b8755112d082e23682bf0d4e0ffc448830710fa0fdc451852b05fa0d5465b8897012201dc32081a9041511b60db8879057e0c1c43e83f7114610a434e82bb8576226a0dbc3ff11220c1c43e83f7114606bc72d833d110206dc446869d1732226a0dbc30710fa0ffc44883f7114606bc72d81b710ea0cf44408315153a028c15f8429113e009c014845701be1bdc3b08ada8853227c16882e305c221d443c8a8d00650ffe15f889f005600b41ff4421911a114444243f7857e227c015802d07ee0ffe1ff8b6e87ef0afc44f83ff00820c1c43e8891110a0afc44f866d0056009c416802d0d420fdc210865b101a204c4fc8a1d145a1f4c5818537112e17244f7888910f212246ce8c5503da346c18a886b03120af41ed8b0688430c1c43e82bf113e154443c8407835e0b9c40187ba87ff0b4417182e110ea200c43c43af805600b42a68ac2860f0afc44f802b005a0b5c183888d07ee226c34e83af112e14dc30087d31026196c348855106a221e45aa8875195222121fbc2bf113e00ac016854d0bee32c44c243af857e227c16b88a30d420cb41d7880d143a101c44443af805a00ac15f889f16de22442e4865b0a8a15442918879061b068c03b4307910a0afc25f802d0056227c16b8b6f1122)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c673891b127a3f8c660887081170cec389895719823f8c49e83df011621c479288f08117241c1ef829512ae33047f1893d011625844b484ef1c0204cc63c8b9f11e225bc178814c8267022c4b083df032a25a42a5895719823f8c49e806510da0f3c3c68793138a1d044d68a250d2611dc64c8133070e008a1efc463067615ec542891a879f0cec2bd8c9f200d0cee231833b12ae280c450433b88c62a0419d43c58a8e13bc3b387fd0f9e1d0c52c8a75202e22e401087fa867740440c8891b0116258471a897317fa241c49e8065097e21b44b48b8d037e1f0c3b78fad1bca0ad41c381e70d7d06fe27787cf0fe629640df868f096a0ffc5c1827d0f0a3d52177cc99086a1afa159c8b9108610820e3c1c71de107f60fe815e847b167428c41fd875e1c32045c08b0aea27dc1778124811715d44fb8a0712ae335417588f1123624f404583811fc633043c7408b8aea281c4ab808b1eba3854660868e830306040ec41fb8bba3cc20a1c72d0841046e08d814283cf02ac059875482ab308c0aa85f71c8904e616d813883c30b3439c41398aae06543ca406d83f608f40fe406780ce01944a482e10cba205c36183591a6221444068a1d160601b4159849b060e1bbc15d877709da0dc418e891f059a0c541b9826f0d2217bc3498139095629342cf890d0cde205437c88130fa61f0c0ed833f11c63a8406e81e703c210dc19d851d0ece10b46308941128615c41ef864a867f11840658b3d05d235542268dd9056e30640d48118856701944a482e10cba205c36183591a6221444068a1d160629342cf869309da0dc418e82b306e61a443388851060e1bbc02687e905761ddc16685ef0c5201944a4865d102a1be440987d3101a1b1419d85070b0e1d9a19dc65301361b9405a800b02ee3a840f383950a6631844a142b380ca252432e880d143a27e424d82738ce201c61ed843880cf12fc038862314da0d5c033894280e301944a482e10cba203450e8851160a1a4c3478843123e0d442f78273121a0acc1e4807115a2251419ccb9b00ed0ace1a88065129219744068a1d10a218641978bbd0b662c044a242738cba203450e8b031572127c4c84137865e29945de410f819611ac2bf87f91f66261c0b18399002102962bf8fce80cb04dc49f833f0566238c032810f05b204dc49f8f6f11f215bc4a08da705be2f2c4a280a504e50ace3148065021e04dc49f8f6f0ade25046d38bcb128a02944a584c3107a216c4a1427392960c741594065862a043c7b7856f00ca0d2419c8273199609046c24065821e369c16c8137127e3dbc47c856f1282195c0328b170d362f5c13e88e305be0dbc3b087630e8e1fdc415890d094625142328f6c8673043c6e8831505b204dc49f8f6f0ade0d241a68273191a09046c289cb078a1cd419c869f146d0ce62b7894112963dbc47c89470bda30bc2da859b08ca35ca139c94b021e369c09b893f1ede23e42b789410672251c15982df04e6238a19cc2eb0d3e1e243dd410f826e24fc3898f6f11f20ce44a5856f1282043c4868fe7128d0ace2da827d1b69043e175856f1ede04dc49f810f0672252c47c894102320c5419d82b310660864364845f0bde199c334869f0a8a39d44a342b38ade3dbc08c8339056609cc3dd433f8e26251a139c137127e3dbc3c4869f0321046615c82b7191a0c4403581190201043e139890d0ade25044a283391fde252c09b893f1ede23e408789431f22251c2328c2f17061fcc1758ad284e70ce42b78fef128a252c09b893f1ede23e44a08273128e0cfc76b8eb4867f3dbc47c856f1282152c7c8894284e715bc4a0833912960bf47b788f910a230bc2f98d0313121f044d687c30fae20943f989bd15122cdc5d98e6518420f3c19a827307e208a4395877d0412002c1e0433985fa04dc49f865700ca023c19f8338821f3dbc47c856f021e2502229c5fd084104de09b892e867318a47b788f90ade25044a28465031904de25f813712961bd447184531fc63dbc47c866505be05745f1890d05b20bac7b788f911c60b7c2b787bb1c160c5419c8bd31b0a18c237ac56f128232f41788a491286130c2bd8946826f04dc04782d90cae01945b58b99128504de32b80650ade3dbc6178941097e23e4428890d10ea238c1c881372022250a09bc27d0bee1afc67786f50ebe1f3c3f985b910222fcc63b81bf0c7204dc195848e90eb2c5c32b80651ede23e42b78941197a0bc44a185f7152a20f40c6814d128921ae26189409077118c50a466581623d4c6bb456f99aa15ba2bbc2bb036515be2bb86650ade1a7c092456f8cca20b4352856f11c624fc4a5892f1e42370c48645778aee243479288e3105a252c1778f57125e3c8449f45778aee0bd44fb482d9ede2082332ca0b0cca252c410cb170249199650581250ade2f1c33288e3121a2084389893e90433c8449747fb88161c6c0e047ed880208a2101c20504061c823d8c35f05fd177e2ef83c28c630d4416345df8ed21082263c0590bbe08f43834031806203a2112c3ff19fd077e4868b6d123d000e2a6800301a717dc753868e800715342fb87ed15d2000c3ed87dd0db6293441287f30cb219c431884c701a5000e2a687b113d604ec205871b07ee1e0c21085f711163e140018823104a1f4452687f7111e196c319817503be0702001c6730ce2) (ReplayFast.packedGroup 6 0x9cc032894911c62c2c4068a1d1606204c3e982e310a205b411782cd0e2e06740cfc16b00ed05b62818629031201944a48851177a16841188c1104520b3407589430eea1c5c27b819f033a1544005816d185214cc301839488d3118433680651292196c2a2803d1b8e250c2a68549128e250421687f907ce0e642348461097603240b184e901d2049c25445ab80ca16ac4a4427380ca25241398823149a2c2c32e88e30b570b841ad88f884e701944a4849b04e62ae4486427380ca252424d8a2f123e0f2413982d105c6238c7b185ab128109ce03289490936197440689f904e516ae03289490b7e0e2424d867110461f145268b67161635f44a188e31b8e23e22cec0651292196c16882e31006238a2cdc43d125d098e18e80651292156417080550ee5087649e8ab91275052e1878263043904fe0a5813e8b0f13bc53b8e990ff515be246856e8b030e241c387c30d7e37940f3438d955a29fc1968053055e11dc23a868f020e0fec1c6457d8dfe0bc22b7c7a310461e9a261c4c3091a122442682ba8987214449783e389360aea097c0651292015447c892f093a126c428866d0b4219bc2de85b5098615bc15d82bf1282347c38c8715130a203440b89f90e8a1b0c1f1812f0afa24340d7852707022a74051843c8afb261440b86c310261f4c40687450a9a0a9c513828b1b520704298456f80ca252402a89d111f1130e497849d10a2126c2de82bf0e2a16d44a085a100ca252402a8189033e05cc0cd828b1942355a097c62d025e17ea1f1c94111f210cc2bc8d07121a3f44154412f86de04bc1ba425987c618444cc405585c22ec42ac885304fa204c40b87f7145a1b0c00b84c30a8e09641b78a670cde0aec57b8b5b0f0e015212cc2e104fa214c40b86c30a8e156440987f7098628b400b8bb104b2333468282bb0ade1e1c1fa841c8adf0b8413e8853102e1b0c2a382590d1d151e1988e6884b31564170885310261fdc261827d145a005c1ac82588a3b2cf448544c38b7631f200bc017003607c212cc25905c2214c4068a1d0bfa0ffc560822889470c542a28e8c893f06f400f44699f6600421f8c0b90e0d06b66268bb9035a3cfa1efc3b9090e11d21e7c8150f723c5a1e6c549181630147ec438d955a20743a0869306b20cb415986ff08ee0bc46bd8367851a03e219dc22104510be645c8c4307fd06f605a866d037a140c3898df8837b02d4499846903790bde13d8d288323004425c812281db16644cb864c818f058c06380ec816b02d42348191037b27245408124832302d438980b508d22a04808866d016a06440328489097e26cc55688230e8e06f417b88ed12ba240c0ca8d20837b2ab441287f705f209f44588a0512b23c541ac83570a9e3e0c62183ff0c7216ec67f419188d228543898190836b007400c843e81e33c9c3f140b58cda06d403280f105d60e3414a84ad09261a4c42188b9037a1ed42698c4706ce102c6ce86ed016906f624989ae816b208c40e88270f221d043dc843b08ee2bfc42f8099016903c60da849300ca12b458283cd01e2140c0de8aad1046207434787910e82210c45c847508ee0fec20583af0ee21c0c178833b087d06f62568b0505b21a4c34783510bde2c0446640f1879a06d403284ad037a124c07888451222244c1e78b031906354c15d84ad1696182c15943cf904e1ee457f8f5911b903c60da8065095a2c1407882d8879b06d403284ad105e31840de438d889e2c9a078c4ad092619b45568823103a1a3c3c887410d26210c45c847508ee358c1a883fb01e22f341ff84211a121db437f876900be0bc4081843f01f20de41e6828d071a34041e141bd837a0bac50b866d032106f63368be7037a208c3c881b500ca210425683cf14d23ff21e7c66d07bd06f67b781bd079d0f7e3528c1e879f06d4249866d024a2ab44d9433b86f20f341c642f18132041c07c40fb81f6091e37f8420836b091c0da81250cda1a945054247836a19b46f881b5037b19b45f341b588c615ec336857d11f627dc175890f05e226c44728c850cc6019445487c710461e443a3843f1a420e040c481951a2a190c4a6413399d61cc200fc08b17ae022c34d84690cce0b440da85810aea151400f8065097e2c5c51c8a71037a2d942328133120623cc48088fd11fe236c2d180d311ee02c41e2828b051a091c5448bcb0fb60d5c1ac87d10ff6223a123c5a301a60efc1dc846f0eee1e1c1ca841d132904ce234808b147206d42c0869b0b562c5c51c8133122e11a400f8965202606f44b581b50aea25742328b650d36199c1688a710a8a019417e8fdf0b4224e458e80b10f821f2c4e287d70ffa28247598c290b22164c14689f3049e0efc236872e82672c5c0de846508d228e40da85810aea007c099896312b624547308cef0b423f7a0dec469147206d42c0869b037904ce34d84690cce0b445388a39036a16042ba8545003e019425f8b170b0a17cc5b2833b02660a2c146828905b23f7c2d082470642256431980d315d21fd43f984b50fa21b6c011852f06fa1642123c5f31a061f043e187d70fe62a244de83bd077e0ee4237846d0f0e1cbc20e82470c690cee2f9858518d224441aa818c826711a40da8581162e1ef423481b50aea007c2c28b650be615147ef85a10e122bda045c33b01163e4409988f1197a022a099c9570676)) (q (ReplayFast.packedGroup 6 0x2e442381670a4d0056285801482d701944a48013127e24bc22884c91152311440689f90872243426480651292004c49f8c45101a0cbc228838706ea05ac0194375943a19c42df85070d6e1b1219fc28d08d9098e33680651292004c49f892f1fc61af20f6c1ed095e10820f6c80d143a07b434741b1928a13dc009893f095e25143008691186216544f88dff04aa0df41e08769018506ae298853509f20e520b6c3330b7a28820a9c5f90c5504ce20d8cd2825f06a4644411b80ee086471e40558826390c25e401382da01944a48013125e015448682d70cb6205437c88130fa6041448f811b025e250c2fb81b10356054c0a888e3072202fc75f412f826604bc0b68065129224bc02a890d05ae196c4068745023612fc4288a4f073a032c03b88e30d0236dc57783d90cc6157c4a041b182661174097816d00ca2524009892f00aa243416b865b10261f4c3fb8105123e046c25f88510bee06ac47186811b6e11f41ec84e90942105c72c415388ba054a0d5c45d0196054e03b89e1089a31441c989f5059d04ce22e80651292004c02a890d02da24bc16b865b10261f4c4068745023612fc61a8653202e04cc0a981590e62238c1a880cb059e293c22681bb0a0104ce009816d00ca25244978055121a0b5c32d880d0e8a30d480b86530656205c36188130fa612fc1b8837506b209f447c89d1128617ec534412f82da01944a4801300aa243416b865b101a2874556812f132101560328949035623e4170801310a6203450e81331296098c02a891f166e25140d88afd098506c60328949125e004c47c816d10a2250c170885310261fdc4068a1d05ee17dc6ae8b030d221a3c80b85771a0904ce0328949035623e4170801310a6204c3fb811b02660cf419f8469128214a44a185f71f06168460e84a50f4206c469e452988d225040d588f90266046c19e833f002618a403b84c31ba606a45528abb0c8511a60d588f902660cf4032894905c2004c42988130fee18a42348943098625145528f6c898701dc0ea8219139e2b82234c1ab11f204cc19e806512920b84009885310261fdc2fb8b830b42168c234894504e738f45704133923e01944a482e10026214c40b86c304fa12fc6d3813309da0dca0d5c40713a2250c4a081ab0c92004a0d5c9d1128613bc139816d00ca2524009833d0b3a20343e181ab1cb511a600985a10b4630744a2821184221e820d5c1890356266c3d085a1183909ce4e889430026252c203886a83ef0b9c59c416d802601944a485590a9a180a033c5f10ece0186205829108d9004e4a384c900ca12fc4a48061128a004c32d88130fa607344a184f714da32dc5cf8a5906b2188a009c9470a52151403289490aa223e40fb8013128218b40328947125e25241ad88e316161154406806702da1d141058d21121907de030894500ca24bc4a48823149a2c2c65b88e3033b0d445aa40618026250431684c900ca251c4a4892f00c2250c0ce8823149a2c2c32d88e30aa211a447c419d928e004c4a085c90b0a18b42648065125e25244288b03033a27bc486832d155a264424d80eb0462043c471839108aa1d920cec065129213244a38013128201844a188f90aa2196c0338a6d10261f4c25f819d06a20d6458085ef0c2a1a3c31180cd1aca19ea0cec065129213244a38013128201844a185510cb6019c2e486910bde021e043859880cf205c361862d125e2c0c264891f1b4e0c7426140618b9218442ad8ced1d5209642158ac90b2d004e4a3852909de01944a485490026238c31681f7125e09cc4a384c90cba203450e8b03102a1be440987d310a2354c3d48a5914da18641ff80670d2601847504013802624342648065023625246aa80cb08c206ec03b844d03aa06720fbc013121a13240328947125e046c4a4844f08aa238c6aa80cb039a06ec226819d997e250a009c4c900ca251c497811b1292041448f8013089e115447180cb039a01dc4f0844d128631441c981f6802718b41968503128e13240328949125e214432e8ab9177a203424e85c100261f0c3a2819d10ce1dbc201828d0d6a3bcc00a462d8c5a252a331c43713e6128232bc42d08ba048a316c9470bc218b2261c3710ce60dbc33a8c0b098614fa324cda713d5191e6d587fa8c870ba451f84df9e4e3682189c64909be192a08dc4b91e3e372c25586931b4e190c08d821300ed046e570811b0625190e6e58f1f0c6b0b3c318c1d100ed18b648681051386247a301c8f913a2250a2fdca590c4517b612a86228bbb10b42b886468b57213c2ab819515e514ce2df82ba8a5307344a14501872614cc4a144c980ca252425bc2e30b56238a166c45109263a32129c4ef14b21bf210bc26704d6085c185811b059d041618b828905fa01944a482d71b4e2bac5828a4701f60dc41b784ed0802093437483af0f5a041440687450ea212dc1548501054a056c0ae8c90820b01944a482fd1b4e2bac18b82d7160a291c07d8371020a197207dc31705121d843af87470ea20aa418082a504a604d404c810701f50416032894905fa369c5238aeb062e0b5c27682cd020a1d7c1b7824d0e61041618b82890e8a1d441548301054a03541298104859b1324582891e833b01944a485570a9223e4676894282db01944a488e31616203450e89f9031205b44c886c10b4215c4294416d8a06) (ReplayFast.packedGroup 6 0x6f46118aea837b015458b8463164d06e602a894d003e0b641aa81bd1ede23ec16f8b6b1dc6243c18b819514be09f44a98b17037106f602a88e51e4a01540bf805511ca216c0de41df8ec204341b98a47117207f20dec055003e0b640de8b1720262e644a741bd80aa06e604580b5126106de00f82d906aa31da0bfc01f1c11059e0e88f1e82ab060c11b414382860822092c93102333c445a5408f82520d3a00fc01f00ab404424f401f803e022c02a8f6f016a23dc0098fe31a5e046448582d3155a207441487410d860e3404781891d1224e45f089328233007c7b782eb0752339c08c8467088a019208cc01f05d62c9a047c0b5126223dc7f3832d1266335472b40559ede007c04580b500aa117c0478125202237e2047ca630379015604580b51a5e02d48088be8803f20b4336801f011e2c5c7b7801300aa11945a5811880ab118c808866d003e023c58b8f6f00aa2c5c08d8077173a314410b862480ab17641a981b900ee08647788b9b18a20b141cc844d00aa06da09ccc43056504664a9894d121e25446ef88fa8223006400d82ae820b0b6449540e3877e0ee43aa40c185ae350a049c195083204e415381110d9d01961658acb1685008619682d7157219745de8499092e29342d9859f057637241ab81ec80270464486801304c6252a009c0651292046448682d70126004c49f8167101a202c3e187451b92077c4a18a2514da108439680e309de05542c2802101820a2c0c7817f17ee0832060c06512920464486816710160084428880d002624fc6e481df128629b407184ef05ae2dbc2a48a25084204144fc87c30ffa0a3423783770a320a842cd402182aa1614032894903be250c0718013127e04644868167020a20543dc880d0e8a1f0c336885106da1a4c53483370a9213bc16b828b0042063c5398bf7018233f41ed86ac86db038c08c890d02ce20343b78013127e01944a481df1286038c08c890d02ce37245368a2508161c6c2108105102e1b0c40987d3101a1d143e182d710a206c419b879b0d2213f40e04337837604640328013127e077c4a18a6d144a37241a887fb059e0b1c0ed8dac8363152427782d717ee0f340cb828d0d1a33f4237837714f10556032894903be250c0718549002624fc08c890d02ce37245368a2508421cb440987d3101a1b6c3e18093128a2e7c310888f049e06c2071c0651292004c49f8119121a059c6e481df128629b451283ff0d8e041440a86f910261f4c16b8093123e25040aa869106a20cdc4a2836d11c605741ba803b0722038a1bac1db0aa20bec769888e86db01944a480cb16aa0b3c47c81bb0aa2223a19bc5d100ee046c41c8f6b14b62a8410b86410c4905560098941066e077c4a18093123e17bc3008155128a176c043433783be250c049891f173e2514115cf5b00ed077e0ef8351045615ac471422b83be0d5c08280651292004c49f8119121a059c6e488150f721be4406874505ae21440ae8a5d0842102c378892f102208ac62580c48457204429c80c506522cfa0efc013127e046448681671b92205c3618093123e1a4452385ef0456238c009893f00ca252442881df125d08ae06580771702376457841df85ae1e6c0ae8bcf06e60ca4126819f06f5041603289490026041449f416780ca252416b8013127e31144974119802624fc08c88e302ba01944a482e308ae21446e4816706ae077c4a5865d101a205440b8a4d143a1ee43618a5d026e0ffc1158b7b09aa08a20efc16706a2024c48f8a3f052a077c08c84df0633060c03b4167802624fc6e4811911c6024c3498691148e0c640b3894a8633004c49f815d00ca2524171845710a219744ce8b5d102a205c19787b90d860dcc126822b8c2605ae43b8bae82cf004c49f815d00ca25241718457052a19b432e8815102e1ee4361837306e2100411587590f0a0cdc02481150c5e135a08cc0651292059c4a582e90126247c08c8f630792140c1ad88f905c2004c49f8851125e3f8c228898b188a0f3c4068815102e2cf450e87b90d860d445818c471a621a4c36c8613202e03aa0b3c2e90126247c08c8f6300ca0d6c009884b0bca059c3538c1d035207ec2ad8a6082330d6c1748093123e05ac19e811882d70d6c47c8065129225046be880d143a0a544a580131fc605ac33a409380ca252425b80651292004c49f8093020b1144497409387b201944a48013127e0414486837512960d5417e8851125e19744068815102e0f3c4fc87510f721b0c5758b050bde104c25088e305d23554220815b097a016c02e83c9012608841b78319045215a42eb894484430d5429f836d0dfe0aec1108ca2897b0ba442b85e71fd111061b8837309ae0c5418c831b08020ae411480a307a61102250c5ef06aa004c49f885102ba2b6c1b984d706320c6c137824d082e123c4a385db08d315c4325441380ca2524009893f0cba2c1457588170d860f641e7880d125e0d5442889410826057456d837306320c6c200822907122d32209cb0506aa2bac082890d06ea252c4718d5506b6104c69f894288270ba40098d550bde14ac65b815514c225140c28ff887b30d5434980651292004c49f83c106320d5442884b1095e1304262865d102e1b0c5758373049a108429c892e87830d544d38b0486eb0d540328949002624fc264831d133a1a4a0b3c33d057a))) (q (q (ReplayFast.packedGroup 6 0x15c41f7808100b21c3c08e820b050a192c20883b3075600fc1c7814f85d23d8a08ec2eb15d60b14556828d05161a3c3488825096a0d5c3ee814300820efc2ca40f580fe2784065865680bb208c35a4043808a010c26d84dd0956168478f84bb01ea1e84140864d0bde017207ac33708be090c337405d86061a54082404388fa011419b836d0b42010c22f82370d3a004c2d685af138617843428105058a0c541aa8289060203d2021c0450b42010c02e81cd0d3a01f631385dc80bb011422e807d0f421a742d0805d019601dc31a844d1e1e0e846de405d8d3a10b409140438086004412184c50942115c318805c8207061c51d82fa80bb004403b82131cf6138457081871d29010e02285a105d611f419b807d019a017408184a907d2098c1758337098a128422b82cf059206ec08e867510461f446ff85450085047622282e70302149a081c12b06da040a02ec0cd02560114175833706da0174081c10302c204743e4814f06a21a8202ec55b03f612a202cc05d00b212a2184cf6500bd0c0e4e180448133026421f430198721c3c27f858d0b16170c18440f58ea60c0c18080f501e6162410282290d2e12cc1ff46ed87022cea370caff06ed1b261c788568d4f11d465784d28d330ba479987d48cff0cf460e826503f6047425343118a46148440c869907d219fc253811d06210c3e573810480f7073c03d42518d4e0dda0c1cc110ab6069c0c18aa300be03fc187414384a2050a334c3c90cd230c235dc4930c262bfa35cc3770d6f2d2c00946b58c3232da022c5a1008a08dc358c37700561ab613183370d4f080c5cf402b8abe0edc1ce802a8d4b080c3494669840231341854537835201da258c5a90b4e08a220fc41f09a10c6621c83811131085e2628b4a84130d6c169838c808b085c281845f066e16b42d7866505b20824022831884cb0c441328154863319a4009424780fa05540354045820a0cdc1a88045048e0b1419e82e916da0c6415b424786b20d5c1a8837705160a340658b5517f20b3c1c682d10376091c0ca80cf07fe01043638387007207345888262808b0d641ab8351020a140c1bb836d054e127c15e82c5051a011429c8421048f181c511404586b20d5c4388045095a12bc12380fc808b02c416a815d06b20d5c4388ab50df612bc3cb80450656045a15ec33d16da28fc79382b9057a0b9c64642098d4a098c10b83370b5e32dc1bb833704c613145cf84af096213c43b387cf0e1e1f6c35383570842102c39687790d5608240ba800b072a14da355c4210ed213c44dc8ac700160df44f885370a961fea353cba106ed1a9628181cd0cc91a862b486908d3f080c1bb4217842e0dda34dc355066e1a3665b82628cdf2e7c131415782b6055c39f466994260dda333c0a70b79199619b82f50b4608da2d2c8011271133e19b85a505e9132e0178d4087a70f4c0ab84cf0996108423a87690eb5198e19782ba8c93148429385791031190e54d8d9c8c8315943d2462f87ea2e4c31143d78c660f5c31c42699aaa09a459e4581803a1602003c54b000d06de24c81b684b3156c12c43d18ca60f422fcc56d0bf1000e2d280028c5b18a410c462b89123bb200bc0170d55001e005800688cf19b423342598b9209621c2c86f0709180e00e86b8831b17cc0c645f99f4a33e22f3c2d72031176622a901e8baf1e2c17541e78032079a105c5710415029617480a48b7b007435a459d80361ac2212ce0f05d505ce00d81728737185c21242f38c2e0e6a06cc2f301b1166e54f82f48b072ea416c457f94660b122bdcfc706ed15de7e481048aeb3bdc131456d9f420baa294cddd06ed140663d833689fb28a417544f9900a0db226fc97905b113564bd82c4839729ec1c640c7807a11ac06381cf007a072a036c03d0ada01b2143c2d709a9072e2b68cb900da072c7f8406d839e1b8403682871709135e2bf85791365135617188dd06b629ea264c91b05ae0baa165c0cb05da0b2a1bac54d0a61007e00f8374898b007c643421d803e087225bc01f10fd010600f80408943007c71f4075803e01d224fc01f19c111e600f89a288cf007c35d4465803e160a18fc01f063d118e00f8df488bf007c7ce4457803e3b42222c01f1d25110600f8e108827007c70943f9803e39f21ecc01f1c050ea600f8df285f7007c17d4391803e1a821c6c01f12090dde00f895486db007c4344353803e1a9a19bc01f12d90bd600f897085d7007c4ba42d9803e24ea162c01f12310a9e00f88ee84c7007c4b34237803e257a10cc01f12ed085e5738012841b007c4aa81ed040712b400941ed960a08ac082413588ea11e409a88d88373197457182d7122106de198815b164905fe4a7896909063b6a0b4c01f06b6338208fcb771c2d03de1718ca6816b0fdc3f7408b803e21a4495896d01ee03cc0714065839e1e9202ac909125a2ae4082401f82fe047c00f806505d6208402a4065803e15d417a8f511a6a06bc79b8054803f2dac0dc801f0026019405a8d190115019641d82eb00ca06e449b88e1126623dc02a8b1708ca24e42d18b8316a606da032c11f16d60bac00f8a1717a2019406683f902d1015602a801f05b2022c7f180b5063a28bc41486c3142e27dc2bd8f92823f007c02a811e837b164c1018590837306e4175817f80aa3dbc0bf41b997a2007c16c80550372) (ReplayFast.packedGroup 6 0x86425b85531b8e24a44768f091c550896806839b077a0ad41cd83bd097e168c80b8eab17960b5c1ac8224877b38cc2f989d11cc107c60f883bd078f151410c8983096d0ef625f900d07360ef44938e3715d60b2c74e43c5873a39e21dec5a30be6405c5758bcb06a20d6459e822505c6237a1cdc92907362baa1d6c8ed06b6240a1cdce3305970e742f78e78856b2bac493424980f212820f8cc3d15d6248a072c45d097e03940f88b65043238cc12480430b4a3c7416b865b101a204c3e187d314220b2c15a895b12c6201c1c9832111d6032c03b89e118a20552190c6d10d010ad632d880d0f86284440987d30fee168c34882b5202e25641ac81db0a62296420587fb0ffe002c15842cb8086086432d88130fa620347198b6512ba25941328eb30d221dbc53681db14b20d643fd424981ca07c410c8b6505fa06341658249046e0b1419082d506b60a9a190c2d9066e098c069836d03b638cc25f869115d2405c1ac862308160d6c153839b01621f3c1e2847905161fea124c18d03b638cc10c8b6506060c844ad8963122a0b5c5b18add13ce2034409818f0f861fdc3e982490a2a201c1f98387072a070438f877a864338cc10c8b650642256448882d716c6051c34789eb101a204c3f581b30db61fdc3e9872d0b263f2c1278530864312fc7198691202e0d441ac822505a22fe40904225828e218c41a838904490b2e17e818d1c6608645b282f512d6257448b896505ae279c347865b03760b2c406859b0f861b6c3b789b50c42164c2c88a6d0da907c622e82fd097e0e744e884b7031a010c2d28f1d1c2e29ec40688130f861d143fb8a2d04ca0ad44ad89010b7216dc13e81951c0e07c40dd80370a8617bc6828417075a0e0428c8b7509ea13cc0f342b58be6168c2d38bcb202e0c841ac8639106a0892132c7450f8612dc4b5895d120616bc27881950ede3bbc28c85bd0166180a0c6c4b708c6099419b8237031a0e32132ce1714f60c0c40688130f861d143fb826512b624544808e8b0bce10640ca82b5070e194c27a81e70555099636d85f31e3618cc13d8321048f1dbc12e40e581ca38cc1dd420f9796074e1a882fe81cb0cf41078b7f048e368415b80bb01ca40844f081d300ed091e1078b7f067a0994123810087772aec17f420f867a083c03b439b8f861d9c443834f870e0ac2181c303126d09d63c2827484230cf460e821104e5069603b86890f4212940d28d3c86930cf426141038c3a186c08180110ad60bec0668abc8217260440b86c3101a27e41a186d30d5e0dc4245810b0d8909d6367827486870e2467b4275883a09d431d42bd927223b415e8db7122d09b645c8012816b02d4307407b8ac23784273826d00f50cfe245901c841f1a243d084a5041d0c2e20e8d0486072004499890b09e20b5c32d8add101a204c0cb818f0db61fdc12e430190a609f4629868f102612d43fb83d71a0a405c11242ff967a0af216dc2c701960bea11fc39f089208fa12ecae9179617cc225813b04b90ac6145833e850b0cac36742818726161a135cc271225099e004837d0a810486171812080db0bb4036425f97960cda12ec1431379096e1aa892082e305c42ce424386aa24a2120c2350e99083e1078f8f00d60402102c205183908fe6288b80846b12b4733420787ca0f1a102c6870f3e0d4a0decaed066d022e04581cd04c5022e3d085e30d3a022c4e1810505120b141a1868481171e8430084f70026087c2c280430e1e1d4c3ed8f85138616140218591077e04141aa8695040e12d408283370086164c102859106da06f41de808b063633740204213891223020fdcc0308d907260d181c91de1059e2ff845281032c64228847f155d01fe2a7854d0719011614a82db0395010e02186650b4201f402280430cca01fc1cc84b9084611744f080cb007e0eb41d9838f0abe0f1c6fb407f866e010c17a85a70cca133c17580450b4202040b3807e820739dc081416780f20cdc1ce826302ce0e741318393097e15142bc838d13e21f443fa82f504fa405c65b8b9f0c720d641fa822482cf148c290838f196e0d540828c4d176e01da03fc0430cca3e24021861f00861994022845d01020554066801103a204141aa807e82ab0b3c226816700ed040e7ba82c88103010c1a88f8d00ff010c19b8665076e1a3203ec57900bb2da403b4043808601142d083bb08be01f42d08c810b42011402181cd066e0eec17585b30b62098c03b818903520b1416c83ef06da01743a38d21054e032c4f0407d839a011426285a100fa1a740818011157615c4291815515d604141238deb0482020403f41038206097c136842d08d1040e216857103f6192c12d825d020507ee133826b02070b3c163810300ed01f60e680450b4201f421685711e9a17720e8c077042639540e882ff0207032c08141618976110c274411d8ab61d247548f7f1f6901fe03f8349069e115c802408185620b22021c0450b42010c040869d07360114040869d008603d4262804501021e8434e80430b4212ac2028235047e1a5c1a8835506160412040c0450086109c2d0845f0102058426c811c8103020430b855b1bc2192c263828482c3010c02280f509c6047619b826309ee131417585b10b66117c0228043084e0fbc25f836d0b420b6402e811d0d1e1a441ac83ef03c6188a08ec47d0942)) (q (ReplayFast.packedGroup 6 0x40c06f412d897a1f542f2838f1f51040e2a68b0d13d61a3c40688131c6e04ec36d87d309ee29644478b1f037609541fb86230ef601dc1ca8187077e3ba2005c0330152101c00581018ba201f2005c07b01ca002c06f40e586b60482005c51f0a9a38cc25f89eb130a1a3c71b813b102613dc3e9835b06ea296400585ec81bf38cc77a40bf926a244c6a688e8806300f40184033815200cc2e880bf042201460728e4300a2381408d862480a306b419c8c4d06820e3c02881011cfd00ce05480df020600cc53d410381be02a40098109025a12fc719810302f226142a689eb10261a3c629835102761f4c0cf81bb05b60b3a0cfc1ab0ef60d5c1fb41039c6625ac48189650aa22c3440987d31d661a440dd83510206007a096c0df0152004c08484bf067a0a5417e8e33025a05e44f58351167a28fc79387f082f323fc2ac8300825b38cc4b5890312ca1544586868f101a204c25984b50ffe1f4c0cf860513e201bc1fb86e50ef63aea06fc0a9002604240df835b001704840ed84bf1c66037c09689850a9a27ac4098c5306b20d5c3e983f70ef606ac3fd800b02f20e54297412d926a258c42e891311d2115465480b110261b143fb848b090e2ba480b818b096208a4259878504f6335a06fc96b12ca245c49c81db14da062c45c8c43075e1b1c1ad86f30076166c476865d0162203440a87ff0df20a3406280de80cb196c347880d102612cc25a87ff0fa60a2c4478a6d0ff5016e168855f00ca29ec758812d097a016c7ed403385a20cf40df82b71d6206a401941ad8ba215e45c781ac84570f5c20e41bf867a3cd2072c5d11faa16643d086491c362ee205fc0a90ba208442af8b471e7e0e3c62681ad103209ca054c0e501520bd40df810b04c617dc0ff82c5017e12820ffc2d505a60a9c0e1c35b071906fe05482f501ca042c13185f7094208dc085826309de0b6417a836d078e12fc00980bf058a06fc3878a690ffa1fd425984b50f821d0c80b8c35077906fe27785f7097e0a2c0e181bf0b0206544ff41c3851a0a2c1b684bf071a0d6c15380b1038629d43e787d10f8627e43fa88b91886405c1de8041091609220e1c28b01e322e462190170ff502fe19e82ff08ae278406582c300ee03c415c40a9817e02a407282e105c60a1c08581070bee0eec575814991ea0d6c46f4107820e23a2085c3c50292187478f40bf817e0394054810b1c761a444f585ef078a2562085c3c70cb6405c40987d30fee20343e1845d097e042c575868f1d5a1a4442484ab06b205244928fed07260ff4226862308160ef406587790916237c6628455169105261e28149149d042e1e3865b202e20343e18a4d097e17bc2fb85fd078a24945088c9d1cba004c45c8167021611540ef88e904fa041e1ad88fe8207032c4f089ab059d02fe0728013078e196c40a86f910261f4c054858518a622e480b840b0d961de408181071266256478a89eb03560d440dd82ff058e0b3c48880bf0196239c17d84550162076c6ac41078cb620343e18a11202e314c45c83ff0f0a102c38d842110261f4c3fb84bf020e1a3c348835105fe08ac0e184ef03fe29d20e1c7790e36196c4068745072e070a115c65b101a1f0c508840b0ef21c6c40987d30f0224d44858375100e024c6628b1b0449041e32d880d0f86284462990171172102c3bc84210ed20bf440987f70eae27e425f85ef0bee32741cb822b056a0124245847708ea041c1e18249870e10fa115c65b101a1f0c508871b0e8a12ac11581c3922609240e1850911fe3bbc1ad850b1b6e23a2115c2ff06c20d7c00889e108460e6406582c3082a0d141a5846483ff0ef41858766820703941a483c50bde2aec08140a981520b8417183ac8153257407283c70152090c52389290b0a12fc34885ef078a259413684ef0cb6202c348860d102e1b0c40689f90f8624e4432866d0e6210843b58bd50be21d9c48b829108de0e1c5b38519181606242e283c90686215c6e6859a8153039400983c7015212cc11540a981520394009895d0cb61a3c4068813096a1f0c3e9869106a20d5c17f840b122e1c6c3bc81ff12ca13bc53c8db30ece33145ab822483ff0e740818e788153257449c886501ca17bc1f9865b101a204c3e18a2d04da095c4b2860d0842102c1ff870b0152166c1ad8903029a0ba448b815f832a0bba054c7790cb609b440987d3101a27e449c801312ba219425f8343069e240c003815f1c96122c1c386c5015211b20afc65b102e1b0c40687c312ba219415e82bb019e07fc0af8a64869f1b2c32d88150df224e40ed835b007623b463382bd92ba13bc32d88170d8620343e1893910ca193c15d83cd06a20bfc15e8403069e245a12bc0e50bde0fcc4ae85850a560d244e880b5122e240c0ca825687e71514535821887cb0dcc6318370877b0ffc1cd804b04e90c2e112804906150dfe16a82d306fe0a9a1cdc42107fe0aec367838911690dfe036838c856b17fc2fe816707fe1bfc13a8389090e2fac178843e850b0db43e187450ede3bbc2848a8f0081070e1698195101a204c3b78a2d0386381a124c9f90f861d9c158838706fe14642388d6a844b05dc0e04093930220343a287c307fe024c3fd8a73050a36aa072c0e5049207c60f8822512ba24cc71d892312220a2418b817d1a9a27ac4738dc712b1089611285830afe) (q (ReplayFast.packedGroup 6 0x74c03240bd9c662bac40987d30fee203436d87c3043225444a690031ca63f2c539825c816f38cc5758219101a1f0c50888170d86204c3e986db0e8a2d944a9893912d62574759892912ca11445cf869104aa155452c8dc906a2108435582ff0e5a05d448b81b1049d00ce062803300163c6405e8033016d0316019800b007502de71b86a480f7351c2f98bcb00f62bac1a8828705c62cf446f408b9b8e239a03dcdc9202e10843b485f315d22f2c57584ad1c76104c027cd5b151100ee4a982430d4900ce00583530066310401d8685189a0fa45a3403b80160d4c019884b188211f42d0804f002600ec0458451093e254c6e3807b0a52385a045c2870cba20344fc8439102a1ee43ab808b202e01ec2568c4715d2134c1e984d080f7204c3fb8c571a4a01ec47d408b9ac6254a01dc9311f0e2d2a019c2fd00160d4c019803b050e019404590031e3a31142288a4d018a11f462580b710b225744ad85a915d2169c80b8dc91a8e12b41d7815705061c0c19580b301fa1b7a05bc451188a205437c880d016e168c43080da816f1d144fc886504ca076c05b40c580160ea4019c00b0b422dfc045803307da129a045c2fd031a01940458dc7093d022e14382fd0cba022c4a6895d12b602f61018ae88117204c3fb880d0db60a1c045880d0e8a1f0c05e85e70aa621bc06280db8f861d142f389f9202e37246a3876f092a0dea069c8130fee203436d8246818b204c3fb880d0db6091c4a840bd902a1be4406874513f2076c4a98865016f371c33c88ec811715fc6378917122a243c6358a930b26351c5e58dc91f9605bc0a140659272160c181403b867a1a12019c00b067a0812005c00b00760b6403280b70bc208dc16280c504c613bc019810505120c5c0738655071a28241ad8aab054d019601d83370016022c34e8033020a036c262869509563ae201dc00b00ca00ec07680d308aa02dc2f080bd023e04040ed82d70cb6041c1ad854911cd02f6005806501da00ec06980330026115405b85e10b96161434e8629101a204c40b8a4d0e8a1d443e986c3117203d45368c4308421cb405e82d7026a0d540c341358e8a275c3e184551246152427781490ece0654011ca8f004502f625f89091d560d54143842d0bde02f40ef410180a205f2076c00b00ca034c4e1803b016e17842c2862901da203440b89f90e8a1d443618013117203d45368c4305f21084396810106aa061c1438134830f0a2418b89d9157d04d63968a1b12223c2c0288343079a100c36988c9045203cc182410193f2178434e8923121235843b78343020103d672e8925122617a4348824d1dc9039620584210eae1d143e1876f0a9203040d8858704ce0ac2069c00b018a019201dc0b70bc2242c16b8933007624d43c085490cb620344e18bd5123900ee05b89330bc2242c01d8ced18262472054c28d0b7a3b7c28c406580161a7406985db002604244e18135015201942a2842d0bba194475e826100223c7c07a406580ca196c0728e1680cb204c3e98aeb124e24944848eaf196e223c16b83510376019400f82ce81c70b843ae40d38066004c06d800b026a037c0698b7700a2038c22a81550a9205e608788e682ab043c47440e385ae2d94076880d13f22f5450d89271246038c49240d396ca034c227845502f205f44068155122a2f54493417d823e039432d41558c02204c3e989f10d222bac1c9835111be032c0aa4179922615d44928eeb0cb5034e5b28659080620343e18a1101a605e448a8289124d05e632c880d13f21f0c3008cb71d5605e471d40d392c615d406941358bc2002a069c659101a1f0c50889591cba034c49240e38c02152432f880d10261f0c4fc86db0ece1dbc3e98621020604d4146888f01c61cac12789b882f322e409a81790ad240520bcc18b026b040c1a186210451040e2458f44820311f43d08d4b0872087c1c381e681db19740dc857481bf3c4475640db839a002a069c65f117220344fc83430cbe202c2f88a470d22205c361880d0f8613c430485690806102c210829108da1b4c1c3836f1c96221c1168228816f17842e5869d1386274c05b8347081903162e586110b3202de34e8d61016e08ea054c5ef0bb9014654b8910807718442e5869d00ae173c3d0868b189a10ac2e6856701d900ce4e1800b8152002c17a81090066174401d810100a20f6201dc407020500ce08482630bee0db4021833709ee00cc16281bd020a004c01d838d00fe2bdc0698ae90fea1fcc25a87d10e1e1b6c01183bf111500ee0ed8337008617dc16c836d097e0bf4009835b054e097c1ac835701b60d5c1ac85f718860be41d7840b0d8e1e1438186f30076031206dc2d509ee1c3c32a87db14123e144458c3515ea088c39040c581620b5414682b1018a0efc44587db0fbe1b6c37b873d0fe6036c1b581590c6e04d4243841c80670cdc02185f7080e0e3403f8af70fe61b6c7c2869115d608041a88b6d0209002e054866d0066002c08480df0baa004c0818e6314f612fc804854d0bee2c344f58c5310261fdc755817d11ea0d5c17c827d1a0a1e141154103821204b403b81a50d923ea206fc0a90212002c019845d0206398c53d8e331cc2037c2a68b0d13d61a3c409835109561f4c58f8eab072605f422688f5003f032c00f4103801600cc05484bf0212147c0968eb11c66) (ReplayFast.packedGroup 6 0x314573847f095a22e450988430d1e02dc1b480b507f61a9a048c47f095a202c1e78090818b002c03082e105c623ec1ad88e4811b172c0734061803e003c0058061093e05a417480cb167a35540e6814d168637442bb81851fd6387a030c013001e007c2e585850c52002c32e880b1172039c062800b001e007c2e5801301ce0184046801f001e172c19e8c1d08fa1b1405187f080c3004c005865d101a27e4007801f0b96039c50d880b1172205c3618751129a0d0c076892104b61a4c57585f1148e03dc21c8387184e253c2a484ef14da018420140f788fa122c2398689062a0dbc1828401067503b6007801f0b960cf460e847d0d8a028c15c8da105ce323413940e7852a24c42568a1315ce0d4448e8c1d08fa203c28e88e0818b12b423f856315ce02da048c0b70ac502362b880908057125427785490cba204c3e9880d0f8629643b7802b08160dec1588197151d02161e683ff08a2197440687c309f21524277864f0451016e0ad831b06e100ae2778a34803f003c005801f0bb600ac3584035892200d2015c00f003e176c005801300b6113c24f80a102d2032c015812508a223ec62e894f01c61544409868f0fa612ac7c589f080b70214009800f003e176c00580bd011a11fc062865d00b608d2062c80d13f210e43768240811b002c04289210026007c120808d15d502f64988ae71239021617e8013017a039c076808512c602de23f84ad142604e445c86ff01121ed440684d306d21972044c9f9016d021623f84ad0d1e210c30388b9018a108432e80850dfe2034178808881db039c05e8013003e002c4a88c5d129e13dc0058855196e22e46218a6d06a2102c21080ed050e243c32e880d13f21b6c3ff81030cd20ac415d83bf0b22089c2ca40ed80160bf400785db052a06fc60e8b3d11f611f44728eb101c615742a886c5014e204c37387d31851039e05e800f003e176c0058c090ab62cec33f8381050e197440689f9087211f470e40bd8026002c4988119002612b4007801f0bb6156c59d8a130d1e0d442f788d10239028649b845112a101ee5208b3c803f002c00f83770026085c0e6800e809f1f0c31089f909e21dbc3b3828d0b7a10f41508dec806713c42d780bc803f013c009801f001600cc4a6893301ce256a019c04f0026007c007800b006601ec4a883f90aaa3114050896280f7013c005800f003e004c019807b01cf114462280c588fe1a3c34988b9160a181c1b482b309a61bfc3db87b50f2202de3ab843b05e211da03dc04f0016003c00f8033016e002c03d40339afa24c45f488f701ee23841768032809f004c005801f0d1e20343ab89f911722c14062894d1266256c23f84510c0e013c21d40c59016004c00588b9003e003c31480c5126e254423f85550ac5031600588430d1e20343ab800f0c522e7c0c586070f0a03141ef80ed01ce253a076c8150f7211fc228841e81cf0b2c34740c58d1e2e7c2f783c5126902f60c9851681430b44019401f8016004c25684b3096a25444a680a1129e31742a480b7101a204c3ff87d31bfe32dc1208a6d037605dc1a887fb059e0bfc00f40b7929a253c5718d7d00c9028600984ad0016003c1658aeb0d2224841a8807703aa08fc5c080cd1b9d01ee5858d7d11ca371c47d4033839e1902007c00b001e1a7c01981ed001f002c1a9803300f602dc2f785d113a6003c35b80a0816f174434189d3025216642cb8239136e017a050cc2315d6248462689b714b601da040c4910836352203dc00b001e01ec14380810d6e002c007807b050e020410c865b101a1f0c5088c9d18da114405085f701b62562050c07b0016003c64e8287010225744b285550025020610c865b101a1f0c50888130fa624c44a9894f1846253448790170ede13bc4f389eb14b21a3c6f283590c460e6c07880b30d7d01ee00782190066002c1a98013010201ec64e8b4a80f726fc23e8451163220543dc8c4700f50206005800f18462bac34881d3124101ee58c880d0eae26fc009847d1b922b9c2568081009f11dc2be82b2801f003c16586b6801f00cc0058353009e174400789d3107e1a0c4878561014224843d78c4c809f002c4a9893110aa00cc4a68553009e204c3fb82cb0d220d4412d8349121e01ec190856b11c901ee69289d111f5013e4a68931161635f4472806d11f500ce0058033066e013c1288262809f0424019800b06ee01e4027810504061a52027c03305ea0cdc02182fd13a2083c0c64033801600cc03d80b7009e02f406284df0a9a156462288ff080e0a1a062c00b006601ec02786590cb6127c1438407025902f600580b71272259462280e3050e101c48140b792a6253c4bf80e300c901ee019807b055a004a03dc00b006638cc57588130fa61fdc40686db0e8a013c1a9885512a224c44a9894f0af6394c78c8fcb0d222ba480b8b1f09ee212c1a8835907fa030c143890f08161cb4334824f0a7a165461a837d0561013e019800b009e086432d865905c2019458c816911ed01960b488fa809f203436d800b006638cc57580b7017a013c03d8926809f002c0198e33043220343e18a11016e02f4575806508a22d2c027895b1d3a074c14380db1229013e22888130fa61fdc4068fcb1b92405c6a3842107ee1da429c877b009e256458f8cc51691013e36d87c3009e2b3a032c0331c52))))) (q (q (q (ReplayFast.packedGroup 6 0x28c6bd40d38162030608782a6816b002c00a81cd04c608dc16c80c50a960e342a2842d09de0b1417580b50b820ccc0cb87cd10461f143a3851b055e0e0405882a708d62e8a05ac00b002a0b14146828b039a098c11b82d9018a152c1c682eb016a16f4222810f054e02c421e87970f22282441182af0a1e19ca05ac0ef093a02cc05a80c0818b098c11b80c500160b1417580d300160bac162836d01cd03b624d840e81cf13bc3b387fd0e1e1f3c3e0881d0b3e2964760861881cb0cd424e80b31af502d619a849d016a10ea062c00b058a08dc17580c501a71704199819716590316005823704c613bc17582c501521f3c52c828d05160db40628387071216f40f38661093a3d4a062c00b058a0bac0518aad018329f421c40bd81de127455840b58f2e1e445048823055e144c33b40a98f8627e450e876f0ece1f3407780a8802b005449981cd126a242c05a85490cb6204c3e9880d0026002c49e8f47109a28743e68d6d177e014205ac2d71215007e19a8773022621ca00ac015039a007c05e8b77016a11540bc40b58016073400f801512c2256442c8629016a033c16b865d101a009c00940b5801625844738fb7016202d205ec2d70cb6203450e800b12c2021e3e38012802b073400a80cf010e2ddc2a48154810f073400f8015010e0b5c0e6865b101a204c52687c3143a1f4c50887cd012201ec067815511fd021e005896909de152416b865b101a204c3e1876f0fa61d9c2778a5904da021a046c80d0ede0232043c02303b60a043df4023801613bc43689071c6a008a00ac01f039a0054043854911d211540588ca9016b20344fc8d9b0025021e090865b101a204c52687c3143a1f4c50887cd010e1154474807b89de29646b68660802b002c31488f1001611544b482dd1e86204c3e984ef0a92296400a85850016115416e8f4310261f4c2a4880d0ede1d144fc87c309de02c4436807b0c9e10f41468387056211bc3f287190eee331453b8e99044a16ac57d82330b89005600589691e8620342a4896f002a004a043c659101a28743e6876f011a194c2778507010e23a2046c659101a28743e688bd08060a342de8ee719f9007e0e6801e80a30be4114401f8016244c0288f0b1222211448d801f00260d6c14384890cb61f9c40688130b8228743e98a5911722c0c37e4037811a196200fc00b11ba1174216891300a23c2c488891b003e076c26b812108aa100c32c88130fa629647a388150df220346b687c30bb202d41c083b5075600dc1c98a771fea1fec7508c9b0d2502d667e8b67046205c200fc00b11ba1154785891b00a2100c32c88130fa6244c52c88150df224444068d6d0f86211400f88f30bb2079411486fd0eea13b400380b50cce3b2c2de40b59692028e24480128123155c0ca81e9101a1f0c50e87450ede1f340778d6f1dde08a42de823c811b009c4064089a042159401440878cba20343a289f9016210f41e8807b0bb20a2c14685bc80f71154058873a80c300d432c405784d206046aa404f901a1f0c2d1862101a5007e75181ca802b27e4081804e801f079c15585050029002e005800f003e172c009806100ae0ddc16c82c5095a11fc43882a70196309c1ad8263152a0e3408282d3010e01ec11b40878a96065453688b90d26310c09c82f906a20a1436382cf0e4600e4393405780c2004c007801f0b96002c02b8169184e2a542bb808700f715c4188807a810f127c06581691df22ddc08f880d10261f0c5168a111172021c2568a1308a22d2c4218351121624cc47b89350c16102c16786cb037600e46f340878f8624c4487894d11f6057c4a7405780c2002c143865d0026003c00f85cb0b0a18a402b84ad0d1e17bc04380bd006b11fc01a4057803e19b4005800f0b96004c0308057050e197440689f912620c6400f880d0ea2018400785cb001611f45dc80890d1e1a4c2f7825b1a46166462683e10c91022623e800b00c2243c009801f001e11cc03d892104b60a9203dcbb91eca313202bc28700f61974256868f108620543dc880d0eae161431488b915ce0244485893300ae311c26982b3016a056c37f854909de11dc1b3840280af1204242865d15ce18a42c28091123a24cc485884d117212b434788431426205c36188130fa620343a28057126a1e042a48c430272100c37582bb051a27cc19480e504ee206a02bc3510cba20543dc8813145a1614314852b19da015c05a88f71d120fbc52e855700220dac0668d6503d501ee143865d101a1d144fc88551262243c4a688b90ede040c0468c4b087610e42de86a3070e030455f846d1dc61c0403d8088811b243c143865d101a1d440468355054a11cc582408d92620a1c32e880d13f20d0c48781031172215440b86c310261f4c3a287c30c52248403d88430d26309c4a78c4302720aec072819713e610dc388407b92620a1c32e880d13f20d0c48781030ede22e442a88170d86204c3e987450f8612cc03d894f14da0be421081b1045101ee308808680c3004c005806106ee12b4046807b093d0236009806100160ddc187801300c20b64005837708fe12b419e8b150f1a1ecc21d86e10146086c1534035895a20344058815079e27e43ab85630f7200d421c84751086310c1bc85de80c3002c03082e1011a05a471888f6811b0184009801f0b0a003c314800b011a) (ReplayFast.packedGroup 6 0x3df20adc00b1bf9055e0058f7282a7002c7d241498016175a0a1c00b0ad904e600585ea826b002c6fc412d801637c2094c00b1c29049600584408243002c2fc411f8016397a08ec00b1c710466005834c8227002c27e4107801612a2080c00b10d903f6005839081f7002c4b740f780160baa078c00b1235039e00588f081b7002c49e40d5801625ca063c00b12d1031600589568183002c4b040bd8016241a054c00b1259024e2e0853281231acc06a8dda811b16fc24b8b288117152432d88130fa60e0c4068d6d09de1f0c50e807b102e1b0c04584ed06b2357c0f083e4811715242778a590706094c03783310e723b843b9407b8b8219cc117851680db152432d88130fa620340368327154d01b650e83250a9213bc52c8d6d0dfa13ac441406385f208a4025c331154d011e1448a0c808b16ec2468b288057002c436892d1c720a2418b8aeb160a291c07d8ee51ef60dc412684010e6609fc023804b1b32324c1104023917215a480a818a802b2cbc2da8981101a2874339811518a620c424680150452405c45c83fe802b260440987f7101a1f0c2a982790e9618ea007c00b002a003c2208023001e00541bf82c48047005400782f5004612dc16c82c5046e00ac411801300161d1c3c882eb008a01b41534045891202c46908511087d00ae005899305d5008e005800f046e0bac00a82f50b6a0b64162836d00461d7c3f9844513262cb4411818f032e1f143c88045202e3dec0154045808a127405980e5087e0a341c3846e808b0f8c15d8385071202ac21f402b8842059c41a8c208047002c007823705d6005417a82c5143a264a007c00b002a00ac6fc800b002a00ac10c8023001e25846f7894d122225744ac8451163205b445e880d143a3574005895d102a1ee44b0880d143a19c442c82bb02a61ddc40987d3079e27ac6a3828304aa06aa007c0150056008c0228287001601ec10c800f08a237c2022c00b002a008c03d802b0432109440682870016255c228897310da036a015c00b0056005401180631222023402282dd0115023600589611bde2534228895d188a203450e8a531ad235746a383cf0506080c4214063850e002c0468015004601ec031800f0cba154c4068e731b11018e24f84511b8e018a046c00b002a008c03d808d008a0b746e388f0811b002c00a80230ada1094406895708a225cc43680db00f7002c48d890f13ca245a011c00b004600ae49e8933121600547b889388047002c00a802312c2244470682d70055019630c82bb14b220d433d871909f634140e0402b878e002c4b0802581461dca011c015097e0094005821913660b5c32d880d102629343e187d31422008c7b88a1d0f9a01ec4b24023801608644d982d70cb620343e18a1110261f4c3b78b8d12e625a434789e70d2213bc5368a5906b2188c04980f103b6008a012c015004a0b5c0158065096e0cb4036855311da166c0588bbd0a1e1d92032c2d70cb6013e4068a1d010d00ae012800b002a0b5c2b689730cb600ac085896e80572bb40274025804a0b4409080c714f50096005891b002a245c0518b2e802b002c012801506ee0bac16282d909262ab441187911b820a9c3e2820d008608dc0e68263163a070a007c65d101a27e43a28a1d0f9a0234329800e804b0a1c00a8025121624cc005893d126221340e689350a92196c4068813143a1f4c3e68bc1144a372437e402580160054012802b12c237bc35e894c80570054012802b0016114442a895701220192015c0150cba20343a28a1d13f200940e6802b0f9a02a4007808d0a92364c4a7402b8016197440689f910da25a44ab8a6d1b9200aa046c08d0cb902a6005865d101a287407787cd13f2194c145828d015216f42a48e490871018e42a809111f5003e27a84f300c6003a012c00b1236211448789111316124c6228451079e00bc2e0880d1026205450e87d30f7219d462383310dfa09aa00ac025002a0b1416980c0816b002c1758c8b0a3500960e680b5002a08dc13184ef05b2009400582c505d611140568a2b055102b62198a9b1559009600580b5039a005416c82c5046e0bac1b6828d004a02b41c38389086a143428884450ce629fc36640ad802a07341318237016a00942a5838d058a02b41ad800b05b20b1417582a70162111433988230f220312056c2630a960e34287835b00160b6417582a7014602c469089fb087d0096162828d05160b641b684bf017a0e1c2148799004a033c22d40258016098c073836d05b20e1c1588737086210d414682eb0c520a9c0568195032e0a74012867710520564361824a815b0a3414589c10f96282415780ad066616f2073c00b05160a3416c8431086a0bac2e085130b7a0cd46bc82ae818b028c21f40bd858a0b6405e800b05b20bac051843f0f2235da05ec00b05d610cc150829f1352360a05ac1cd002a098c1628237016a02f406240d385aa0a9a062c2d9058a031400584ef0ffa2074175854b071a034c65a850d1321031600582eb05b213bc3fe8743103a1f0416280c5196a11147968672818b002c27782eb0546146421b8aac817b098c05e854b01830e3416a80c0817b002c14b829b05320a3414584ef05b20bac4fe80bd0b7a1704645867c817b002c14d80bd05d502d605a8015039a08dc16c80c50016098c2a5838d05b20b14175844501a6)) (q (ReplayFast.packedGroup 6 0x1ae200bc017050e001424f865d101a204c40a881713f21fdc37c86c30002020404480f1018a055c06a816d01b6372480b8d051a4a1254532848e8113076c1438005093e197440688150df200043dc8a1d13f222b42a88089121e245c4858c6502d6289417b861913d5022617d849f050e197440a86f90002204c3e9880d143a03244c88d690bee27ac53485bb06a20b1c0dd83750a6a194c00f90170a79020624f8287000a197440a86f9010203c406280c702ae035406d80e71b92405c512842f07fe345a040c287000a127c32e880d102a1be400087b910261fdc50e89f9115a020426a890f122e31b448588dd178a04cc80b86ba8103127c143865d102a1be400088130fa6203450e8a4d019226446b4854d0b76020449888e50bea19843298a58810327ac534813b0cba203450e90170111005e1ad80cf050e0014055810101e2031406380d502da036c05e8c450a9a27ac3478451101a204c040835706b212bc4fc8a2d08420ffc24a801681570014055890f18da1ada055c00501a2051414380050cb620344098a4d143a1fdc4c880c91ad216ec0558855184624c4682868f07ea1982055c65b101a287435b80050155034600288ff120623ec47b854d065a0b32064c00512a6364c49c40ab9b26327200bc01704f20aea04bc35d11050246687862a811f2e9462a8930811335a45e08d470842339415d407d98a6011439f406b9ad2357407782ba80b3214c4c288fe80ab248c79e8920800b001402a82c501a60154162820900090156143800480a728746718bbb04a500862418930800b003c002855b00420224216845d073a2744689403f8b923d9403b811b1bad006e27b880d143a1b6c338859108e22e7a005c3db065e03aa002c021001e006c002803d00160bec018c0cd06c20b22005c45d0ae210b425d8163019213a4226800b011e00c403583a51032149201ec0cd06c23ee403b403187ce3b64074401b804211740078571085a0014018801b05f600fc1d98399007a0042023c55111b500f63d88076803700f400d845d085a004478f8191073201f431e8207082900f622e8571085a1724068861519f6165c3258011081207cc1d94031801e008400280cb13c2004400dc35f03a1001601084bf01be00140788031062e0a2408e80c70202036c6a6817901ce0dbc1b880470aa20d6c05e40058062004c0108e6b000a0d54007842d0ae2242c6ce8aeb105217bc46686c30b9219141b740058062006c09580130042016473584bf0c52024401e80050ebe0a2473589351cba03d4244864315d6163c0fa403d80b20a2431f8c43075e1e7422c84891b3a35ec41188270032025a018c01300aa008200dc01b020a00841628263097e02dc16c401b80421174007857102ba006c08080f1018e02a406d8289023a0c5c0bc837106de35340a8826f01ce011c2a880bd0f7e00f41cc83e70022041c0938031038a068c0fc40478512196c439880d01562f5422384fb08de14fa00dc02102ba11f4009801b1226242c7358e6d0ee6208c2a88a4d11e62c2c08788dc8037003c25f8055051201641918b3100a635ec411881d104e062400d874f01a2399c25a80910966025c49a89631cba190c575858f008d025e31f80970815024606784550121025e3bf86f106460a2404b84590dae190c27d81fa81a315c40684055826e0152056ca1d0d8602b46a0415d804210b4009845d02ba03c4484890b1cd612241aa8b0501ca2f4a0aec02108ba004c0ae800f00aa0a240c08e6b000a02fc406865b0cba02440b28642812300143af8289109a23841aa809080ab02a448e88df0912115402a4181851215c421680c7023a0c5c0bc8ee506e209bc0a884e909562e7c07d85c90c2a0c4a0bcc761149a1c3c32d81658a5a2baa0aec0210026003c09b8be508ba15c421684e902ca1ca403b81a7061104de0548925123a39ac24487730aa2043c47a40e589562e5206fc2c504c60b6408280b781ee00143af832305120db407286a906aa2bac7bd8371148e18340fe40ad981632dc0754071924a038c47a4059800a2802010c00f0042156c807402b8f9231fc1144021804200961bb820d0d590086015800f0a0618a40108059129e243c06288fb065a154401240598c52003c281802b00422a54228805900e2031a02cc45100b1008648580db109a24c449a802111ee0cb40718551101a205c3b98a1d0d86126424b84c1099a26445cf8a6501d500ae01580f7058a0ddc16c820d1e421314153819d0d2100ae0158169018a24c448780a3157100ae314800f0056140c0b4802100b2031c17e8071816e004a02cc65d102a1ee44068a1d13f2003c28186290926262c37183cf0cea311c1198b030db201c407540218cba205c361880d0e8a287448580db109a24d40bc899117822894196802114da372424b83ff01d61ba409b823102ba367a015c1db0056253c4878931018a215412d89211dc61acc00286dd01561d7c4068c0503de02b432e402b83b6061c06f865d101a287402c82410056060206fc45101bd061e0ed858502d219744068a1d00b2060401a802b9f7e00aa0c0c0db000a247202cc90f01e2242473583c11cd9002e005805882ff002c264417d801605fa02ac00b00a9023e005808e82f3002c10e400d801600320bac00b10f505c60058e8482db002c5c6415f8016) (q (ReplayFast.packedGroup 6 0x3c02782e3014a039a027c00f05a20164007835b00a6019c007835b00a618a4009806d0cb220343e18a1105c6013a036c00f03b60b4422782e311be239c4708355063a13bc24486910cea190c582860b0c02208c14784ab096a14043e8858707261134066821515a9019e2a4806585c6239a029c2e311d100e6007803900a6015617080bc80a700e401ec005001e3ac4168805700260084029803d0d32128c15b403d80a62ddc01e4053801e15dc58282e1095a23ea01cc013001e0b4402c800f06b60b8c01c88e4807b008432c880d102620543e18a1d0fa61ee4508817d00aa00f450c85c10b7e310c1c1805300c900ee1a28004807323a4473855511c1003e01c81090076019c06a80c1130220340548ceb102e1b0c4098a2d0fee050c08080390a56274405e80db023a2c1413e8bfb148e0dcc086813100de102c21083ff0e3a1b2c36986cf17ea0e245ad800f07aa2d3202ac07d0ce101164f48d0c80431224010403b80720424033805503e20154017801300ce011401d806d02d20c7a02ac01300ce00e44e884b70cb6203450e810b00a901fe7b3800480fb12247e04073800a073c173864080db197450f808e80cf073401c405b81e6122c18d880880ab3c0c02a848312a619ac4a640599bc60012027c03711c10116017865b165220342418a1d0996248201cc045018e04740ad8045023a00e40638cb701f61754024c0050ae214dc2914045800a01240098039008a21744928965027a197402c80d900f501160028049002600e42818045063a0d544f5886500b6154426f8903091203642cd8ab6808b2124494854d13d6011417b835700c50126002801300720124492831d126a12244f18ab70a8a1154039869911d101260098039009e019c024865b01c61514036807383ee0012038c9e100e5019e0028039002624740388489035e3cd454e8573062a0fc40338ab680930d544068817009228743618d41145e310c65b80970c7e302c1ee8f78809f001431480130072140c2c285c913da01c4027865b01c6151447b85231616015c46d404f86aa0c744068817009228743618d9d1a8228bc426804e80e3004c424891d00e223d4244880d149a15443b98b2913f20cbc1988c43117229b403183af0ade0f6c381809901f101ee49a845511d101b67438aea80b70d5402d406181b603142288ba100c101ae070890280cf115446f405b93d6196c4f1880d102e012450e86c31a8232dc027cc0b07ba03aa024c3551abd00e601c80c1018e152427780db0152040432d880d1026202c3e187d30c7e296408e804916ce0e1c009809700cd012600f80c1018e152432d880b196e27ac27788130fa6296431f88170d8620344fc87c301b604046058013012e0be42f8876708421ba43f0829108de17141c3804906863b146d240398072256449188591c7624cc18e804f16ee0d6c03588e6809f27ac32d89e3101a205c6af849b015900e601c804f10ba249472e8935063a016c10c8b7702aa01ae22a80a3156d016e18e865b13c6203440b8d5f093628743618325160a2bac7bd87ed06dd013e27785490cb6204c3e98f47101a1f0c50e807b142235b40318012807300e406380a90182031406d854908a22c6440b86c30c7e2eec512811d00b6021201cc04f16ee3eec40687c3143a284401c803d09de203450e81d70b7e170440a87b910261f4c7a38a5900ca01b4009406583ae248408f85770c261c92027c1db02d219744068a1d007200f42a48a1d03ae00f42da80390f862844045403d9bde388a01cc94f1dfe3b6a00fc2950009003e22a8038800b003c0848004802f405c03e4005803e0b140ff801f000a098c09282c5002e12fc07e82d9016e041416c800505ea17dc07b8445009e208c41487910e8e1f44361868f0d223dec255835100ca01fc5aa845d007a048c21181d10021019600282f50bee405c07b8445058a0db417b80130912310c210840b00ca0aec61a80b30ca60ac4780843e80cb102c3bc85bb1b76191c0d5404f85b203dc04382c4803f005c002800f0a06007c063816d01b61a3c00280d513d603c45b188130fa612ac1a8854d097e013c07380cb08c20b3c62d844c809f03c400280d516c6204c3e987f7101a1d144fc817f13d60d5c09d854d08aa02c4032806b009e09ec19489db04620aba035c455027618bc0a383db0d81019661a81030ca617ea027c13b0202013415d853d0fd2108458f85c70895007e143801f000a211426a8913122e31b4485865b05ee27ac1ab880d102628743fb87d31aba2c0c032401f802e013c0448059101a204c40b8a4d143a1fdc3618d69003e217449a88ff0b3e0cb47bd8d5d00d609f42ac861902ce3a4200fc80d143a35a440b86c310261f4c3fb8745097e17dc2a689eb065a2ab44c8811107ba007c30c8b03106a296468280808113013c00280890cb6261426f835b161623a2044c1db009e003c2818017101a28743a28d690112217449a832d1aba2c0c1ad80bf057e23a4145871503363482044c80d143a35a440b86c310261f4c3a281db097e15344f5832d155a264408883dd003e18645818a59010305cc513404f800a2594027865d0b360d6c586404f800a013c49c401f865a3dec80b85f70a9a018c00f84e504fa151a00fc06309ca007c329828b06ea29643fd4017800a005c17a82630bee) (ReplayFast.packedGroup 6 0x203450e89f9000616140098489004e10e46ce8c55001a0f6c286823301d5007600180910a9201ea00bc00301821524063400980060084032854900a5000e00b80210006039c06d8455020200244e880bd009e197c40987f7039a035480b827d003a03ec0b88bcb15d234147e583d703660aec0068012802f000c063800901b600840738b0b14da204c3e9880d001e0bf400e80fb09ee223c4f88cb714b20d641fb840b0ef61ffc0bb8ebb012d000e00180211d6202dc00440038042000c03a801f0026005c009801f0042196c40a86f90012000c03a8001101a28744fc85030c52012c005c023001624da00bc04b0042196c40a86f90002203450e801712d6008e011802b0f9234ea00fc01d0011005e010865b102a1be4000804b002d006e4e8855b0c22096461983a10a75005e6968016802b0754058400b8912367462a800b0871000e00a802d0012007432d80211d3a38cc00f8031000621942cd801a8063196c4068a1d1606002400e88130fee25ac4308bc5002e004a016c0150012007403e8938803f204c3fb880d143a258c4b28bb306ca399200ec021001e00142e980770132029405882c11735006e32d81e3101a287458188130fa613dc65b8a5906b2007200ac0150012004400d401d87fe10843e48b29177a126c331401b8c52004c32d880d143a27e400485030912367462a81b504662c0c00d845508720f6c02c80ea8037008447488eb0c02006a00ac0150cb624d44268f11126e004c025801b90261f4c53683b10035001603b811b1e0e001200ac009002300fc007400d88aa0cfa004c0210022039c06d84550182003c17e8b0b101a204c3e186db0fee002407d81e3001a03540a48171024205d45448ae91f960052006c1cd0022036c01080e71616002407d81e3018220343e18ad702a6204c3e986db05c61154080800f05fa031c0068129111e29645cf8cb7018604ec396801d006614f412780af0d5626e423886c4803b004406d802101ce2c2c004815310261f4c0638a5901f6078c5cf8cb7027601bc38e888f05c6115411282448013004406d802101ce2c2c40987f7101a27e417184550182040400480d5202e007425f80131172314c1a183ff067e09d200ec01101b6008407380c516e6004a004c0110012309c06340098022036c01080e7161620344fc80c108aa00740078013068622e42c288150df2204c3e9875705c60bf4277838314b20fdc21084030ef61e0c02a80bd000e007c004809b013a027c1e1843b01ba11ec23e845d085a039200ec6290022036c01080e71616031422a8585006a004a00ac16f0da900460228021009a01d432c880d0f86287401e8011003a1f64009848900290076008804d0042011403a8659101a1f0c01e85850026007400ac0731266005449c4011808a003c04280a9106e00c41a88011073e00b2026c0450042013401780750cb201b440687c3143a34343ec811500261234244832f126e01660118228809b309c022c045005e01c401080131d6201643f340458b0a01c40108eb11f76203440987c30fa6284400980590fce1dcc119804d003a0114499404d80e2008475880590ee61f9c1198fbb101a1f0c50888130fa60cc4048804d00f7008403d409180421eaa026c8b904a50076244800f05fa19647468b49101a0cc4197801d13f228743ab8d9b0ce20f6c02683070f061c0c4dd837901210156007805500ed01c6042803b004301c4010806101aa2fe41a889eb0142031a00ac01511ed01f649a8003126d01ae03e806a802f22e400b407180e2032c050cd3f0141032e0658021001e01845fc8351029a3a72065c0cb004208640078135025a124c228865908ce3a344068315143a19c42d080a1019a0d6c0ec818504e500167d48004819f3cd400240cd84d20012065c0d9000903260978004817f25f400240b98416001205bc407000902ce59e800480eb01d400240b19ed20012056ce27000902ae71080048153361c00240a59ba60012050cd55000902665688004803f007c3824097803e1b9a046c01f0525022e5a280048113007c0cc408783520012042c2e7000901861748004806f23dc2a889348043003c01080051eca053a010c07100420d6c0898629001e00dc06380610025011649a88b9008900860108071801e018e00282e91aaa2fe4065803100e101665bb8489091a213447b893300b224d47678a6d00c5019e47b8557126500de01b800480430d6c0108012808b0cc41294021800a18a40078021006f159404240218042033c5bb8067006e0112033c00505d2003c5fc814d06a200bc05086910fce1804033408580520d847d140458cb220343e18a1110261f4c50e88f71266016449889351b9229b4767808d008a094a040c65d143e1f6202ac0050342071a022c613036d00f60228864807324d42a48932806f2d2400e8036801f003c0848038801f003c04080551d620b4402b803c8073001400780811d6200e46a8805505c20772040c005080e0014007835b007202046c38d391ba21cd46a7408185c6057a03ec54d1a6d01ce47b82e511c101b640f86588073001401c800f00e63544758404f817a0b940734039801e0b4401c804f00ae3ac2033c2e111fd016617088f680af001402b8269167a032c2308e25056e3c7c1b181411e0a113405c8119074e041c0b0404f800a)))) (q (q (ReplayFast.packedGroup 4 0xc7427782d901da004c6ce84a1160a20a430584b50d8609c2007c011001e018402b401180020044131823703b60a9c00980030012000416c810506aa0c74277864309123674148828f09422c1441188290c16183425a87910d86016c205842100821c540498387016a10e421f808901ae3012008c10f001f0004082820d0017000434d400980020db2001c0f70003003c01080030a8a0004005801101aa050c2ac80bd00ba0c3404583eb0156002409c80ba80230734000400b8002000c2a2802100e2002c03a80111d62197440689f9143a004c2448b22802300440388095000500460388021001600047588075001e006c32e880d143a004c001854500fe3d9401482f30132017c1b080ff0296021c57780c903062e0405683a10746168409f808e801701c400180010042002c03a80671d62028c040400b80e2000c25b8c27000100260078001039201da000c0010006003c00480c70a9a154406a80b9017900260048001000601ac007800b0132033a005c0030a8a0e3c05f40098002140c00180210c52002475880370026122400880170cba1b1455b880d00320cc44fc8a1d0015005e0018037004201ec22a80468013000405c800e800300740048003002e00e4316865d101a2874000802f001b315400940018042197440a86f90002) (ReplayFast.packedGroup 3 0xbd2003c1cd0002000c00982d90912002c17e80070a06098c00783370086131427b868f18aa1a4410984b50966208c412835106ae1e443ee80b308160ebc2c98591054e1dc40bd83b9077e02340538c36801f001c01f800b8002001c082800b0b920122003c001001e0bf4131823700220a9c0098017071a0b64004800309de152c2448c4301da0b7c5368ecf000e006402840078012000c76784ef06b21864210840b104620a415d87790fa21c3c1988159015e045c04f8007012d005e008801680330f2c0014017810a00ea008c00f00c60004012400f8002000c004800f054e08dc1318011071a3b3c2a5810506aa)) (q (ReplayFast.packedGroup 2 0x414000800506ee003400984ad01060eda006c0050002004c006810b06ed0036000800b0006002411b800d071a12b403482d8801b2744002c0010016003c13185f705b2001405b838d1f061fcc50e800d00050016000800b04c617dc00780070006000426785a1000a1282007c00700020492005c0070002) (q (ReplayFast.packedGroup 1 0x8dc03c838d096e09f47b68bcb16561fcc1ab8359065e0cc436d87210715003e0068001066d0036002800f001a005403b400f801e042c002400f8002) (ReplayFast.packedGroup 0 0x140848005002627440068001000e000c004800f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472480 : (runProg 6 (evenMask 217) (s2472480,get4 s2472480 0) p2472480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  intro h32 h58 h59 h61 h63 h64 h91 h96 h100 h105 h107 h122 h127 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2472480 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1004,(R u7 Z1978 7),(R u63 Z2817 63)⟩,⟨⟨(R u71 Z313 71),Z3951,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1193,Z2331,Z3204⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z4043,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,(R Z1450 u61 61),Z2511,Z3445⟩,⟨(R u65 Z821 65),Z1693,(R u100 Z2693 100),Z3668⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3875,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1060 6),(R u100 Z2038 100),(R Z2854 u127 127)⟩,⟨⟨(R Z391 u41 41),Z3974,(R Z391 u41 41),(R Z391 u41 41)⟩,Z1277,Z2353,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨(R u70 Z673 70),Z4082,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1487,(R (R Z2588 u113 113) u122 122),Z3508⟩,⟨Z873,(R u100 Z1826 100),Z2753,Z3735⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3905,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1100 70),(R Z2143 u58 58),Z2890⟩,⟨⟨(R Z495 u27 27),Z4000,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u91 Z1353 91),Z2436,Z3337⟩,⟨⟨(R u71 Z720 71),(R Z4133 u109 109),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1517,(R Z2645 u123 123),Z3560⟩,⟨(R Z919 u27 27),(R Z1874 u5 5),Z2771,Z3775⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3929,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1146 71),(R u107 Z2256 107),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z552,(R Z4021 u106 106),Z552,Z552⟩,(R u32 Z1393 32),Z2470,Z3388⟩,⟨⟨Z769,Z4151,Z769,Z769⟩,(R u91 Z1572 91),Z2677,Z3616⟩,⟨Z963,(R u70 Z1938 70),Z2793,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1025 u5 5),(R u71 Z1997 71),(R u63 Z2821 63)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3961 u109 109),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1223 57),Z2335,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u6 Z642 6),Z4049,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1454 u61 61),Z2548,Z3458⟩,⟨Z845,Z1710,Z2704,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1069 6),(R u100 Z2048 100),Z2859⟩,⟨⟨Z428,Z3980,Z428,Z428⟩,(R Z1292 u58 58),(R (R Z2380 u106 106) u109 109),Z3317⟩,⟨⟨(R u70 Z679 70),Z4086,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1492 32),(R Z2593 u122 122),Z3515⟩,⟨Z880,(R u100 Z1835 100),Z2757,Z3746⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3911,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1116 7),(R u107 (R u105 Z2211 105) 107),Z2907⟩,⟨⟨(R u107 Z507 107),Z4004,(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2442,Z3352⟩,⟨⟨(R u71 Z729 71),(R Z4137 u109 109),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1529 u96 96),Z2649,Z3568⟩,⟨Z928,Z1905,Z2780,Z3782⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3933,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1153 71),(R u100 Z2266 100),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z575,Z4026,Z575,Z575⟩,(R u91 Z1404 91),Z2483,Z3412⟩,⟨⟨(R Z789 u96 96),Z4156,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1593 32),(R u100 Z2681 100),Z3623⟩,⟨Z972,(R u70 Z1949 70),Z2802,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,(R u71 Z2003 71),Z2833⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3965,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1235 57),Z2340,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u6 Z650 6),Z4056,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1479 u89 89) u125 125),Z2557,Z3488⟩,⟨Z856,(R (R Z1744 u97 97) u106 106),(R Z2721 u61 61),Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3897,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1076 6),Z2128,(R Z2880 u64 64)⟩,⟨⟨Z437,Z3984,Z437,Z437⟩,Z1306,(R u63 Z2392 63),Z3321⟩,⟨⟨(R u7 Z695 7),(R Z4115 u106 106),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1497 32),(R Z2616 u59 59),Z3524⟩,⟨Z889,(R u100 Z1849 100),Z2761,Z3757⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3921 u109 109),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1124 7),Z2235,Z2911⟩,⟨⟨Z534,Z4008,Z534,Z534⟩,Z1375,(R Z2456 u64 64),Z3375⟩,⟨⟨Z739,Z4142,Z739,Z739⟩,Z1534,Z2656,Z3591⟩,⟨(R u91 Z935 91),(R u6 Z1915 6),Z2784,Z3787⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3940,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u32 Z1168 32),Z2278,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z580,Z4030,Z580,Z580⟩,(R u91 Z1411 91),(R u57 Z2493 57),Z3425⟩,⟨⟨(R u1 Z800 1),Z4162,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R u32 Z1610 32) u64 64),(R u100 Z2685 100),Z3635⟩,⟨Z977,(R u7 Z1962 7),Z2807,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3866,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1048,Z2019,Z2839⟩,⟨⟨(R u1 Z373 1),Z3970,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1271,Z2345,Z3301⟩,⟨⟨(R u70 Z664 70),Z4060,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1483 32),(R Z2565 u58 58),Z3500⟩,⟨Z866,(R u107 (R u100 Z1777 100) 107),(R (R Z2748 u113 113) u125 125),Z3725⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3901,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u70 Z1091 70),(R (R Z2138 u41 41) u58 58),(R Z2884 u64 64)⟩,⟨⟨Z459,(R Z3994 u106 106),Z459,Z459⟩,(R (R Z1318 u89 89) u122 122),(R u107 Z2413 107),Z3328⟩,⟨⟨(R u7 Z704 7),(R Z4119 u106 106),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1512,Z2627,Z3550⟩,⟨Z897,Z1860,Z2766,Z3762⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3925,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1130 7),(R (R Z2245 u36 36) u43 43),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z545,Z4012,Z545,Z545⟩,Z1389,Z2462,Z3382⟩,⟨⟨(R u32 Z751 32),Z4147,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u63 (R u32 Z1544 32) 63),Z2665,Z3598⟩,⟨Z947,(R u6 Z1923 6),Z2788,Z3803⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3945,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1176,(R (R Z2301 u41 41) u61 61),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z601 u5 5),(R Z4039 u109 109),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1421,(R u57 Z2502 57),Z3437⟩,⟨(R u1 Z808 1),(R u1 Z1647 1),(R u100 Z2689 100),Z3645⟩,⟨Z1000,(R u7 Z1973 7),Z2812,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3839,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1013,(R u71 Z1991 71),Z2818⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3952,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1196,Z2332,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z633,Z4044,Z633,Z633⟩,(R Z1451 u61 61),Z2541,Z3446⟩,⟨(R u65 Z824 65),Z1698,Z2695,Z3670⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3876,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1063 6),(R u100 Z2042 100),(R Z2856 u127 127)⟩,⟨⟨Z421,Z3975,Z421,Z421⟩,Z1283,Z2369,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R u70 Z674 70),Z4083,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1488,(R (R Z2589 u113 113) u122 122),Z3509⟩,⟨Z875,(R u100 Z1827 100),Z2754,Z3737⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3906,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1102 70),(R u107 (R u105 Z2198 105) 107),Z2899⟩,⟨⟨(R (R Z499 u27 27) u43 43),Z4001,(R (R Z499 u27 27) u43 43),(R (R Z499 u27 27) u43 43)⟩,(R u91 Z1354 91),Z2437,Z3339⟩,⟨⟨(R u71 Z723 71),(R Z4134 u109 109),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1525,(R (R Z2646 u113 113) u123 123),Z3563⟩,⟨(R Z924 u27 27),(R Z1875 u5 5),Z2776,Z3776⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3930,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1148 71),(R u107 (R u100 Z2257 100) 107),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z553,(R Z4023 u109 109),Z553,Z553⟩,(R u32 Z1394 32),Z2473,Z3390⟩,⟨⟨Z772,Z4153,Z772,Z772⟩,(R (R Z1584 u96 96) u127 127),Z2678,Z3617⟩,⟨Z964,(R u70 Z1940 70),Z2794,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1027 u5 5),(R u71 Z1999 71),(R u63 Z2823 63)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3962 u109 109),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1225 57),Z2336,(R Z3210 u122 122)⟩,⟨⟨(R u6 Z644 6),(R Z4052 u106 106),(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1476 u89 89) u125 125),Z2551,Z3469⟩,⟨Z847,(R Z1715 u36 36),Z2706,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1071 6),Z2051,Z2862⟩,⟨⟨Z431,Z3981,Z431,Z431⟩,(R Z1293 u58 58),Z2382,Z3318⟩,⟨⟨Z686,Z4087,Z686,Z686⟩,(R u32 Z1493 32),Z2594,Z3517⟩,⟨Z882,(R u100 Z1846 100),Z2758,Z3749⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3912,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1118 7),(R u107 Z2214 107),Z2908⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z4005,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2444,Z3353⟩,⟨⟨(R u71 Z730 71),(R Z4138 u109 109),(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1530 u96 96),Z2651,Z3569⟩,⟨(R u91 Z929 91),(R u6 Z1909 6),Z2781,Z3783⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3934,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1155 71),(R u100 Z2267 100),(R Z3104 u122 122)⟩,⟨⟨Z577,Z4027,Z577,Z577⟩,(R u91 Z1405 91),Z2486,Z3413⟩,⟨⟨Z792,Z4158,Z792,Z792⟩,(R u32 Z1595 32),Z2682,Z3629⟩,⟨Z973,(R u70 Z1950 70),Z2803,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3862,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z1041,(R u71 Z2004 71),Z2835⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3967,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1237 u27 27),Z2341,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u6 Z651 6),Z4057,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1480 u89 89) u125 125),Z2560,Z3489⟩,⟨Z858,Z1746,(R Z2722 u61 61),Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3898,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1077 6),Z2130,(R Z2881 u64 64)⟩,⟨⟨Z440,Z3987,Z440,Z440⟩,Z1312,(R u63 Z2396 63),Z3322⟩,⟨⟨(R u7 Z700 7),(R Z4116 u106 106),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1499,(R Z2618 u59 59),Z3545⟩,⟨Z892,(R u100 Z1850 100),Z2762,Z3758⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3922 u109 109),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1126 7),Z2236,(R u57 Z2927 57)⟩,⟨⟨Z537,Z4009,Z537,Z537⟩,(R u32 Z1386 32),(R Z2458 u64 64),Z3376⟩,⟨⟨(R u32 Z742 32),Z4143,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1537 32),Z2658,Z3593⟩,⟨Z937,(R u6 Z1918 6),Z2785,Z3789⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3942,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1170,Z2280,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z590,Z4032,Z590,Z590⟩,Z1415,(R u57 Z2496 57),Z3427⟩,⟨⟨(R u1 Z802 1),Z4163,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R u32 Z1612 32) u64 64),Z2686,Z3641⟩,⟨Z989,(R u7 Z1965 7),(R u63 Z2808 63),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3868,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1051 u69 69),Z2025,Z2844⟩,⟨⟨(R u1 Z376 1),Z3971,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1272,Z2346,Z3302⟩,⟨⟨(R u70 Z667 70),Z4061,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1484 32),(R Z2566 u58 58),Z3501⟩,⟨Z868,(R u100 Z1778 100),(R Z2750 u125 125),Z3727⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3902,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u70 Z1093 70),(R (R Z2140 u41 41) u58 58),(R Z2885 u64 64)⟩,⟨⟨(R (R Z469 u73 73) u106 106),(R Z3997 u109 109),(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,(R (R Z1319 u89 89) u122 122),(R u107 Z2415 107),Z3331⟩,⟨⟨(R u7 Z706 7),(R Z4120 u106 106),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1513,(R (R Z2641 u113 113) u123 123),Z3555⟩,⟨Z898,Z1863,Z2767,Z3763⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3926,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1139 71),(R (R Z2248 u36 36) u43 43),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z548,Z4015,Z548,Z548⟩,Z1390,Z2463,Z3384⟩,⟨⟨(R u32 Z755 32),Z4148,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u63 Z1549 63),Z2674,Z3613⟩,⟨Z951,(R u6 Z1924 6),Z2790,Z3805⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3946,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 Z1178 32),(R (R Z2302 u41 41) u61 61),Z3198⟩,⟨⟨(R Z602 u5 5),Z4040,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1427 u96 96),(R u57 Z2503 57),Z3439⟩,⟨(R u1 Z809 1),(R u1 Z1650 1),(R u100 Z2690 100),Z3651⟩,⟨Z1001,(R u7 Z1974 7),Z2813,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3840,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1019,(R u71 Z1993 71),Z2819⟩,⟨⟨Z315,(R Z3957 u106 106),Z315,Z315⟩,(R Z1210 u96 96),Z2333,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u6 Z635 6),Z4045,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1452 u61 61),Z2545,Z3454⟩,⟨(R u65 Z830 65),Z1699,Z2700,Z3689⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3877,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1065 6),(R u100 Z2043 100),(R Z2857 u127 127)⟩,⟨⟨Z424,Z3976,Z424,Z424⟩,Z1286,Z2371,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R u70 Z676 70),Z4084,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1490,(R (R Z2591 u113 113) u122 122),Z3510⟩,⟨Z876,(R u100 Z1829 100),Z2755,Z3739⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3907,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1103 70),(R u107 (R u105 Z2200 105) 107),Z2901⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z4002,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,(R u91 Z1365 91),Z2439,Z3341⟩,⟨⟨(R u71 Z726 71),(R Z4135 u109 109),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1526,Z2647,Z3564⟩,⟨Z925,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2777,Z3778⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3931,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1150 71),(R u107 (R u100 Z2258 100) 107),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z556,Z4024,Z556,Z556⟩,Z1395,Z2475,Z3408⟩,⟨⟨Z778,Z4154,Z778,Z778⟩,(R u32 Z1589 32),(R u100 Z2679 100),Z3619⟩,⟨Z967,(R u70 Z1941 70),Z2796,Z3813⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3859,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1028 u5 5),(R u71 Z2000 71),(R u63 Z2824 63)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3963,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1226 57),Z2337,(R u63 Z3231 63)⟩,⟨⟨(R u6 Z647 6),(R Z4054 u109 109),(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1477 u89 89) u125 125),Z2553,Z3472⟩,⟨Z849,(R Z1716 u36 36),Z2707,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3895,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1073 6),(R u100 Z2054 100),Z2863⟩,⟨⟨Z433,Z3982,Z433,Z433⟩,(R Z1294 u58 58),(R u63 Z2385 63),Z3319⟩,⟨⟨(R u7 Z688 7),Z4088,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1494 32),Z2595,Z3519⟩,⟨Z884,(R u100 Z1847 100),Z2759,Z3754⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3917 u106 106),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1120 7),(R (R u107 Z2221 107) u123 123),Z2909⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z4006,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R (R u91 Z1373 91) u123 123),Z2448,Z3372⟩,⟨⟨(R u71 Z732 71),Z4140,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1531 u96 96),Z2652,Z3570⟩,⟨Z931,(R u6 Z1912 6),Z2782,Z3784⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3935,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1156 71),Z2268,Z3158⟩,⟨⟨Z578,Z4028,Z578,Z578⟩,(R u91 Z1409 91),Z2487,Z3415⟩,⟨⟨(R u1 Z795 1),Z4159,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1601 32),(R u100 Z2683 100),Z3632⟩,⟨Z975,(R u70 Z1951 70),Z2805,Z3824⟩⟩⟩,⟨⟨⟨⟨Z35,Z3863,Z35,Z35⟩,Z1043,Z2005,Z2836⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3968,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1269,Z2342,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u6 Z653 6),Z4058,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1481,(R Z2562 u58 58),Z3491⟩,⟨Z860,(R (R Z1768 u36 36) u43 43),(R Z2726 u61 61),Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3899,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1086 70),Z2132,Z2882⟩,⟨⟨Z442,Z3988,Z442,Z442⟩,(R Z1316 u89 89),(R u63 Z2398 63),Z3323⟩,⟨⟨(R u7 Z701 7),(R Z4117 u106 106),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1500,(R Z2619 u59 59),Z3546⟩,⟨Z894,(R u100 Z1851 100),Z2764,Z3759⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3923,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1127 7),Z2239,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z540,Z4010,Z540,Z540⟩,(R u32 Z1387 32),(R Z2460 u64 64),Z3378⟩,⟨⟨(R u32 Z745 32),Z4144,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u63 (R u32 Z1538 32) 63),Z2660,Z3595⟩,⟨(R u91 Z939 91),(R u6 Z1920 6),Z2786,Z3792⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3943,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 Z1172 32),(R (R Z2297 u41 41) u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z596,Z4034,Z596,Z596⟩,Z1416,(R u57 Z2497 57),Z3433⟩,⟨⟨(R u1 Z804 1),Z4165,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R u32 Z1613 32) u64 64),(R u100 Z2687 100),Z3642⟩,⟨Z994,(R u7 Z1967 7),Z2810,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3873,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1053 u69 69),(R Z2033 u36 36),Z2845⟩,⟨⟨(R u1 Z382 1),Z3972,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1274,Z2348,Z3304⟩,⟨⟨(R u70 Z668 70),(R Z4079 u106 106),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1485 32),(R Z2567 u58 58),Z3505⟩,⟨Z870,(R u107 (R u100 Z1780 100) 107),(R (R Z2751 u113 113) u125 125),Z3729⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3903,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u70 Z1095 70),(R (R Z2141 u41 41) u58 58),Z2887⟩,⟨⟨(R (R Z472 u73 73) u106 106),(R Z3998 u109 109),(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2432 u109 109) u127 127),Z3333⟩,⟨⟨(R u71 Z714 71),(R Z4121 u106 106),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1514,(R (R Z2642 u113 113) u123 123),Z3557⟩,⟨Z902,Z1866,Z2768,Z3764⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3927,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1142 71),(R u107 (R u100 Z2254 100) 107),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z550,Z4016,Z550,Z550⟩,Z1391,Z2464,Z3385⟩,⟨⟨(R u32 Z758 32),Z4149,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u63 Z1550 63),Z2675,Z3614⟩,⟨Z952,(R u6 Z1925 6),Z2791,Z3806⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3947,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1181 32),Z2329,Z3199⟩,⟨⟨(R Z606 u5 5),Z4041,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1428,(R u57 Z2505 57),Z3441⟩,⟨(R u1 Z811 1),(R u1 Z1653 1),Z2691,Z3661⟩,⟨Z1002,(R u7 Z1976 7),(R u63 Z2814 63),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3841,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1022,(R u71 Z1994 71),(R u63 Z2820 63)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3958 u106 106),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1213 u96 96),Z2334,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u6 Z638 6),Z4046,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1453 u61 61),Z2547,Z3456⟩,⟨(R (R Z840 u89 89) u113 113),Z1701,Z2701,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1067 6),Z2045,(R Z2858 u127 127)⟩,⟨⟨Z425,Z3979,Z425,Z425⟩,(R Z1291 u58 58),(R (R Z2377 u106 106) u109 109),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u70 Z677 70),Z4085,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1491,(R (R Z2592 u113 113) u122 122),Z3512⟩,⟨Z878,(R u100 Z1832 100),Z2756,Z3742⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3908,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1113 7),(R u107 (R u105 Z2209 105) 107),Z2906⟩,⟨⟨(R u91 Z506 91),Z4003,(R u91 Z506 91),(R u91 Z506 91)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2440,Z3351⟩,⟨⟨(R u71 Z727 71),(R Z4136 u109 109),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1528 u96 96),Z2648,Z3566⟩,⟨(R u91 Z926 91),(R (R (R Z1903 u69 69) u97 97) u109 109),Z2778,Z3780⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3932,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1152 71),(R u107 Z2259 107),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z574,Z4025,Z574,Z574⟩,(R u91 Z1403 91),Z2482,Z3410⟩,⟨⟨(R Z786 u96 96),Z4155,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1590 32),Z2680,Z3620⟩,⟨Z970,(R u70 Z1944 70),Z2797,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1035,(R u71 Z2002 71),Z2829⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3964,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1234 57),Z2339,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u6 Z648 6),Z4055,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1478 u125 125),Z2554,Z3477⟩,⟨Z854,(R u100 Z1731 100),Z2713,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3896,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1074 6),Z2061,Z2869⟩,⟨⟨Z434,Z3983,Z434,Z434⟩,(R Z1295 u58 58),(R u63 Z2390 63),Z3320⟩,⟨⟨(R u7 Z694 7),(R (R Z4114 u106 106) u109 109),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1496 32),(R Z2615 u59 59),Z3521⟩,⟨Z886,(R u100 Z1848 100),Z2760,Z3756⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3918 u106 106),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1122 7),Z2223,Z2910⟩,⟨⟨Z527,Z4007,Z527,Z527⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2450,Z3373⟩,⟨⟨Z735,Z4141,Z735,Z735⟩,(R Z1533 u96 96),Z2654,Z3589⟩,⟨(R u91 Z933 91),(R u6 Z1914 6),Z2783,Z3786⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3936,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1163,(R u100 Z2269 100),Z3178⟩,⟨⟨Z579,Z4029,Z579,Z579⟩,(R u91 Z1410 91),(R u57 Z2490 57),Z3417⟩,⟨⟨(R u1 Z798 1),Z4160,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R u32 Z1609 32) u64 64),Z2684,Z3633⟩,⟨Z976,Z1958,Z2806,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3864,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1045,Z2011,Z2838⟩,⟨⟨(R u1 Z370 1),Z3969,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1270,Z2343,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨Z656,Z4059,Z656,Z656⟩,(R u32 Z1482 32),(R Z2563 u58 58),Z3495⟩,⟨Z863,(R (R Z1771 u36 36) u43 43),(R (R Z2747 u113 113) u125 125),Z3715⟩⟩,⟨⟨⟨Z141,Z3900,Z141,Z141⟩,(R u70 Z1089 70),Z2135,(R Z2883 u64 64)⟩,⟨⟨Z443,(R Z3993 u106 106),Z443,Z443⟩,(R (R Z1317 u89 89) u122 122),(R Z2404 u43 43),Z3325⟩,⟨⟨(R u7 Z703 7),(R Z4118 u106 106),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1506,(R Z2620 u59 59),Z3547⟩,⟨Z895,Z1852,Z2765,Z3760⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3924,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1129 7),Z2242,Z3052⟩,⟨⟨Z543,Z4011,Z543,Z543⟩,(R u32 Z1388 32),(R Z2461 u64 64),Z3380⟩,⟨⟨(R u32 Z749 32),Z4145,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u63 (R u32 Z1543 32) 63),Z2662,Z3596⟩,⟨(R u91 Z942 91),(R u6 Z1921 6),Z2787,Z3801⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3944,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1174 32),(R (R Z2299 u41 41) u61 61),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z599,(R Z4037 u106 106),Z599,Z599⟩,Z1417,(R u57 Z2499 57),Z3434⟩,⟨(R u1 Z806 1),(R u1 Z1644 1),Z2688,Z3644⟩,⟨Z998,(R u7 Z1968 7),(R u63 Z2811 63),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3874,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1057,(R Z2034 u36 36),(R Z2853 u127 127)⟩,⟨⟨(R u1 Z385 1),Z3973,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1275,Z2351,Z3307⟩,⟨⟨(R u70 Z670 70),(R Z4081 u109 109),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,Z2580,Z3506⟩,⟨Z871,(R u107 Z1789 107),(R (R Z2752 u113 113) u125 125),Z3733⟩⟩,⟨⟨⟨Z188,Z3904,Z188,Z188⟩,(R u70 Z1097 70),(R (R Z2142 u41 41) u58 58),Z2888⟩,⟨⟨Z474,Z3999,Z474,Z474⟩,(R Z1321 u122 122),Z2435,Z3335⟩,⟨⟨(R u71 Z717 71),(R Z4132 u109 109),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1516,(R (R Z2644 u113 113) u123 123),Z3559⟩,⟨Z905,Z1869,Z2770,Z3773⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3928,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1144 71),(R u107 Z2255 107),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z551,Z4018,Z551,Z551⟩,(R u32 Z1392 32),Z2469,Z3386⟩,⟨⟨Z761,Z4150,Z761,Z761⟩,(R u91 Z1571 91),(R u100 Z2676 100),Z3615⟩,⟨Z956,(R u70 Z1935 70),Z2792,Z3808⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3948,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1186,Z2330,Z3200⟩,⟨⟨Z609,Z4042,Z609,Z609⟩,Z1431,(R u57 Z2506 57),Z3443⟩,⟨Z814,(R Z1661 u41 41),(R u100 Z2692 100),Z3663⟩,⟨Z1003,(R u7 Z1977 7),(R u63 Z2815 63),Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472480 ok2472480)
