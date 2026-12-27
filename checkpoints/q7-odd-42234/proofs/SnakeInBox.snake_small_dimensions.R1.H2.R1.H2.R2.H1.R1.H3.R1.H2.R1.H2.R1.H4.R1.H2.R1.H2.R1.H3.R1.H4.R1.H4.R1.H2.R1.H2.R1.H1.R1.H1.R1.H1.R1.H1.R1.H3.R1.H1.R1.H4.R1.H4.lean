import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2438883 : Store4 := (node (node (node (node (node (lf 548899) (lf 68723570860085) (lf 136904835670185) (lf 102266661453876)) (node (lf 6789122479188201341064) (lf 43435608825923) (lf 140754468700348) (lf 6789122479188201341064)) (node (lf 1368103) (lf 131955422773452) (lf 3178785) (lf 1368103)) (node (lf 11879686313) (lf 6241820701) (lf 3440993) (lf 11879686313))) (node (node (lf 385055) (lf 139100905971885) (lf 69826572574799) (lf 138550948364346)) (node (lf 4093878299) (lf 1477224663142154248) (lf 141304359002353) (lf 4093878299)) (node (lf 32438613270563) (lf 120960776315028) (lf 3391797) (lf 32438613270563)) (node (lf 103366442524820) (lf 6376087639) (lf 3424627) (lf 103366442524820))) (node (node (lf 1243039678521868309) (lf 12819325087) (lf 9445818464107210014896) (lf 139652204838996)) (node (lf 4228128799) (lf 7315497029) (lf 3285391) (lf 4228128799)) (node (lf 12685025453) (lf 136903762043093) (lf 3227973) (lf 12685025453)) (node (lf 12416622745) (lf 140202699579599) (lf 3506557) (lf 12416622745))) (node (node (lf 10671562903) (lf 4765294659) (lf 140754200232120) (lf 136355548954736)) (node (lf 2214830105) (lf 14966989007) (lf 3244303) (lf 2214830105)) (node (lf 11879702695) (lf 104576584825608357357961242) (lf 3424597) (lf 11879702695)) (node (lf 136901614182553) (lf 15906709669) (lf 1245208) (lf 136901614182553)))) (node (node (node (lf 145140366901257) (lf 68723570810909) (lf 1639371844329504812) (lf 119858847760436)) (node (lf 1269787) (lf 5839069255) (lf 69827243532351) (lf 1269787)) (node (lf 11745435815) (lf 6107619411) (lf 3309861) (lf 11745435815)) (node (lf 3959857203) (lf 68725718556701) (lf 3408231) (lf 3959857203))) (node (node (lf 1695903) (lf 69823216705583) (lf 140203907735759) (lf 119860189937736)) (node (lf 6241394717) (lf 8560226109437932765320) (lf 17249067249) (lf 6241394717)) (node (lf 1417261) (lf 1761367) (lf 3522869) (lf 1417261)) (node (lf 12752191638) (lf 6376054815) (lf 3424633) (lf 12752191638))) (node (node (lf 12147990677) (lf 17114325151) (lf 9445818463007429755056) (lf 136353804124246)) (node (lf 4228112407) (lf 14832771277) (lf 3514795) (lf 4228112407)) (node (lf 15906349229) (lf 136903762043033) (lf 3342663) (lf 15906349229)) (node (lf 2039993) (lf 6376104017) (lf 3408255) (lf 2039993))) (node (node (lf 1761431) (lf 5570617411) (lf 8389615675) (lf 139654620758136)) (node (lf 2617548835) (lf 16040714443) (lf 3178773) (lf 2617548835)) (node (lf 16040452267) (lf 120960977551514) (lf 3359063) (lf 16040452267)) (node (lf 94905178124558541550665754) (lf 24025874470) (lf 139648178307096) (lf 94905178124558541550665754)))) (node (node (node (lf 13423149193) (lf 12685107357) (lf 139104396091597) (lf 139650057355316)) (node (lf 1270064574955225115) (lf 118211393167559) (lf 1720444884831944766) (lf 1270064574955225115)) (node (lf 31339370061861) (lf 1744981) (lf 3162411) (lf 31339370061861)) (node (lf 33538661834773) (lf 121510733455517) (lf 3309933) (lf 33538661834773))) (node (node (lf 1269909) (lf 12819325103) (lf 62129856946257) (lf 138551887888456)) (node (lf 14832345243) (lf 1486230763086635074) (lf 17249018097) (lf 14832345243)) (node (lf 7315267629) (lf 1540278906820018198) (lf 3440955) (lf 7315267629)) (node (lf 1515577) (lf 69825364451407) (lf 3539321) (lf 1515577))) (node (node (lf 117110136316053) (lf 17248526521) (lf 2039929) (lf 131956025983066)) (node (lf 14966595743) (lf 5436465223) (lf 3178765) (lf 14966595743)) (node (lf 4228259887) (lf 136903761928345) (lf 3457353) (lf 4228259887)) (node (lf 12416622761) (lf 193520355475488) (lf 3539327) (lf 12416622761))) (node (node (lf 31338296188951) (lf 46734412128323) (lf 2072701) (lf 31338296188951)) (node (lf 1351717) (lf 1712209) (lf 3162391) (lf 1351717)) (node (lf 1450033) (lf 6241869901) (lf 3490135) (lf 1450033)) (node (lf 104466222637226) (lf 16712081641) (lf 116559507521576) (lf 104466222637226)))) (node (node (node (lf 1417373) (lf 12685058205) (lf 1135039063399170220) (lf 119859250413626)) (node (lf 14698373275) (lf 44535120437257) (lf 140754602934462) (lf 14698373275)) (node (lf 10920724715757726105608) (lf 1531274456545771540) (lf 3309867) (lf 10920724715757726105608)) (node (lf 11363464596172608782356) (lf 139103053717661) (lf 3457393) (lf 11363464596172608782356))) (node (node (lf 29139004497941) (lf 2089151) (lf 1657386792661942320) (lf 1736788)) (node (lf 14832345237) (lf 5167996997) (lf 3195139) (lf 14832345237)) (node (lf 11611234469) (lf 122060287959190) (lf 3277119) (lf 11611234469)) (node (lf 66524279021593) (lf 140202699612375) (lf 3391869) (lf 66524279021593))) (node (node (lf 152834129723415) (lf 1153025970829459616) (lf 25233924152) (lf 1966192)) (node (lf 12819095703) (lf 6375989319) (lf 3293453) (lf 12819095703)) (node (lf 4228243495) (lf 1117012018828214424) (lf 3342667) (lf 4228243495)) (node (lf 136901614280857) (lf 1941737) (lf 109961363914776) (lf 136901614280857))) (node (node (lf 10330428900450345598984) (lf 13758963909) (lf 141304224522429) (lf 10330428900450345598984)) (node (lf 11611218085) (lf 7583965261) (lf 3490073) (lf 11611218085)) (node (lf 1369155862660497452) (lf 68725718605901) (lf 3342685) (lf 1369155862660497452)) (node (lf 104466155389082) (lf 16712016041) (lf 131952670539816) (lf 104466155389082))))) (node (node (node (node (lf 17314627618) (lf 68723570860077) (lf 1941613) (lf 109963242962996)) (node (lf 7969822186296669536392) (lf 47833655337027) (lf 139104060407996) (lf 7969822186296669536392)) (node (lf 2751782947) (lf 5839167571) (lf 3211553) (lf 2751782947)) (node (lf 16174686381) (lf 8389369933) (lf 3490145) (lf 16174686381))) (node (node (lf 647199) (lf 139100905971869) (lf 69826572574767) (lf 139650460008506)) (node (lf 6241361947) (lf 1477224663142137864) (lf 17249067261) (lf 6241361947)) (node (lf 1342097980676988962) (lf 118761551593620) (lf 3424565) (lf 1342097980676988962)) (node (lf 101167217803412) (lf 6376087631) (lf 3252619) (lf 101167217803412))) (node (node (lf 10537345173) (lf 17114325179) (lf 8892402629997261095088) (lf 119861129461846)) (node (lf 6375612447) (lf 7315628109) (lf 3350935) (lf 6375612447)) (node (lf 15906250925) (lf 119311441764505) (lf 3342661) (lf 15906250925)) (node (lf 16711622837) (lf 140202699579551) (lf 3539325) (lf 16711622837))) (node (node (lf 118208171548823) (lf 5033730115) (lf 136904768684216) (lf 138554572243056)) (node (lf 1297054836638056472) (lf 16040730831) (lf 3260687) (lf 1297054836638056472)) (node (lf 12819243183) (lf 122610379350171) (lf 3473749) (lf 12819243183)) (node (lf 1531963) (lf 15906414757) (lf 131951596797976) (lf 1531963)))) (node (node (node (lf 110512261243017) (lf 11658617006051033448476) (lf 16980517101) (lf 1474612)) (node (lf 50031738724379) (lf 5839052867) (lf 69826438225983) (lf 50031738724379)) (node (lf 11678318759) (lf 5839151171) (lf 3408169) (lf 11678318759)) (node (lf 1482805) (lf 105181121517887267174711324) (lf 3424615) (lf 1482805))) (node (node (lf 1695919) (lf 69823216705567) (lf 140203907735727) (lf 1638472)) (node (lf 4093878293) (lf 8560262138234951729288) (lf 141304224751857) (lf 4093878293)) (node (lf 3020251173) (lf 52232641470535) (lf 3178809) (lf 3020251173)) (node (lf 12349390998) (lf 8523604047) (lf 3449251) (lf 12349390998))) (node (node (lf 14295474325) (lf 17248542909) (lf 1007699) (lf 138552827412566)) (node (lf 10805829787) (lf 15906513101) (lf 3547567) (lf 10805829787)) (node (lf 8707709976289488486564) (lf 136903762026697) (lf 3375433) (lf 8707709976289488486564)) (node (lf 12416524441) (lf 6376103969) (lf 3441023) (lf 12416524441))) (node (node (lf 14429708439) (lf 1613893) (lf 8523833435) (lf 139654889193596)) (node (lf 2885984291) (lf 14966972615) (lf 3195157) (lf 2885984291)) (node (lf 12819226791) (lf 122060489179290) (lf 3408215) (lf 12819226791)) (node (lf 94905178115550791936065562) (lf 24025546790) (lf 98967321215016) (lf 94905178115550791936065562)))) (node (node (node (lf 368669) (lf 16980091067) (lf 139104396091565) (lf 109963645616186)) (node (lf 12550643867) (lf 13826064583) (lf 1720444884026638398) (lf 12550643867)) (node (lf 31338833158153) (lf 51132995625029) (lf 3195179) (lf 31338833158153)) (node (lf 33538930286613) (lf 139103053766861) (lf 3285391) (lf 33538930286613))) (node (node (lf 1269911) (lf 17114325179) (lf 1657386792662171728) (lf 139651399532616)) (node (lf 10805813397) (lf 13826097355) (lf 1157564759124410608) (lf 10805813397)) (node (lf 7315234853) (lf 1540282755446259734) (lf 3506491) (lf 7315234853)) (node (lf 31339638497305) (lf 69825364418639) (lf 3187075) (lf 31339638497305))) (node (node (lf 117110136348821) (lf 17248526513) (lf 3080313) (lf 136354072559706)) (node (lf 10671579287) (lf 6376005711) (lf 3195149) (lf 10671579287)) (node (lf 7449485359) (lf 977398781112287384) (lf 3162443) (lf 7449485359)) (node (lf 12416622745) (lf 1585318752055590944) (lf 92369177608216) (lf 12416622745))) (node (node (lf 31338296188949) (lf 46734412161093) (lf 1711436586065690716) (lf 31338296188949)) (node (lf 29139809902627) (lf 5436465225) (lf 3211543) (lf 29139809902627)) (node (lf 62125695688745) (lf 8389369947) (lf 3359067) (lf 62125695688745)) (node (lf 104466222637210) (lf 16175145161) (lf 117659019165736) (lf 104466222637210)))) (node (node (node (lf 1679517) (lf 16980091061) (lf 1957999) (lf 1523770)) (node (lf 1286173) (lf 1477224663142154308) (lf 1153061708313116862) (lf 1286173)) (node (lf 10920724719606218129416) (lf 1531270608053633044) (lf 3178801) (lf 10920724719606218129416)) (node (lf 11363446580124630417428) (lf 995415378645057692) (lf 3482023) (lf 11363446580124630417428))) (node (node (lf 46731190542357) (lf 17114325167) (lf 1657386792527724592) (lf 131955623329876)) (node (lf 14832607389) (lf 5436448837) (lf 3219847) (lf 14832607389)) (node (lf 12684992683) (lf 118761685827734) (lf 3350935) (lf 12684992683)) (node (lf 1405189058262794264) (lf 122610245099679) (lf 3416479) (lf 1405189058262794264))) (node (node (lf 152837887868951) (lf 1153025970829394080) (lf 25233924152) (lf 2031736)) (node (lf 14966579351) (lf 7449731143) (lf 3326221) (lf 14966579351)) (node (lf 7449468967) (lf 1794139) (lf 3195219) (lf 7449468967)) (node (lf 12416524441) (lf 1908933) (lf 116558433779736) (lf 12416524441))) (node (node (lf 10330428900450345582600) (lf 14295834821) (lf 139104127525053) (lf 10330428900450345582600)) (node (lf 12148088997) (lf 7583965257) (lf 3162395) (lf 12148088997)) (node (lf 1369155862660481064) (lf 68725718605853) (lf 3318163) (lf 1369155862660481064)) (node (lf 1548349) (lf 15638012073) (lf 136350717116456) (lf 1548349))))) (node (node (node (node (lf 40134926082057) (lf 68723570860061) (lf 68727060930637) (lf 116560312827956)) (node (lf 7969822190145161576584) (lf 47834058006599) (lf 1153060608667254972) (lf 7969822190145161576584)) (node (lf 3154452519) (lf 6107603027) (lf 3277089) (lf 3154452519)) (node (lf 16174686377) (lf 8389369885) (lf 3514795) (lf 16174686377))) (node (node (lf 148439304618014) (lf 9298010295745849426076) (lf 8523735119) (lf 116561655005256)) (node (lf 2214830101) (lf 128106595147973) (lf 141304358969585) (lf 2214830101)) (node (lf 11678351531) (lf 120960574849172) (lf 3473717) (lf 11678351531)) (node (lf 103366241058964) (lf 8523604059) (lf 3375481) (lf 103366241058964))) (node (node (lf 12147957909) (lf 140200551866543) (lf 9445818464107209818288) (lf 1753174)) (node (lf 2080595991) (lf 13758980293) (lf 3449251) (lf 2080595991)) (node (lf 12684992677) (lf 136903762043081) (lf 3211591) (lf 12684992677)) (node (lf 1515689) (lf 1004422578034032798) (lf 3359103) (lf 1515689))) (node (node (lf 14429659287) (lf 5570601027) (lf 8523849851) (lf 139654083887216)) (node (lf 10805829785) (lf 13893198023) (lf 3293455) (lf 10805829785)) (node (lf 16040468655) (lf 122060556427466) (lf 3490133) (lf 16040468655)) (node (lf 34638710399003) (lf 129757942939812) (lf 136349643374616) (lf 34638710399003)))) (node (node (node (lf 11275534473) (lf 12685107381) (lf 16175177933) (lf 131953475846196)) (node (lf 50031738740763) (lf 5839118407) (lf 1720444884832075870) (lf 50031738740763)) (node (lf 1384489) (lf 6107586627) (lf 3424553) (lf 1384489)) (node (lf 33538930286643) (lf 121510733455565) (lf 3457383) (lf 33538930286643))) (node (node (lf 13825851550) (lf 1432179320012783646) (lf 131957436039342) (lf 131954818023496)) (node (lf 6241361941) (lf 8560262142083443769480) (lf 17249050873) (lf 6241361941)) (node (lf 4094009387) (lf 1540282755446358086) (lf 3359035) (lf 4094009387)) (node (lf 104465954029718) (lf 8523603999) (lf 3473785) (lf 104465954029718))) (node (node (lf 14295670933) (lf 17248542881) (lf 679987) (lf 139652339056726)) (node (lf 10805829783) (lf 15906611405) (lf 3383707) (lf 10805829783)) (node (lf 1433647) (lf 119311307448473) (lf 3408201) (lf 1433647)) (node (lf 16711622825) (lf 6241787937) (lf 3473791) (lf 16711622825))) (node (node (lf 1253401) (lf 42336097181763) (lf 8523833403) (lf 1253401)) (node (lf 2886000675) (lf 16040714439) (lf 3227925) (lf 2886000675)) (node (lf 16040452263) (lf 1810525) (lf 3424599) (lf 16040452263)) (node (lf 94905178124557991190806554) (lf 196819963920422) (lf 102265856147496) (lf 94905178124557991190806554)))) (node (node (node (lf 630829) (lf 139100906021037) (lf 16980484301) (lf 116560715481146)) (node (lf 14698127515) (lf 14362984647) (lf 140754603065566) (lf 14698127515)) (node (lf 89462576903014139050622984) (lf 51132995624981) (lf 3244331) (lf 89462576903014139050622984)) (node (lf 33538661720085) (lf 139103053766813) (lf 3375473) (lf 33538661720085))) (node (node (lf 10335994004) (lf 1564847) (lf 1657386792662171696) (lf 117661971955796)) (node (lf 12684894365) (lf 1679437) (lf 3162371) (lf 12684894365)) (node (lf 7315365933) (lf 122610110881943) (lf 3522875) (lf 7315365933)) (node (lf 66524279119913) (lf 69825364418591) (lf 3219847) (lf 66524279119913))) (node (node (lf 1237015) (lf 855787295642878112) (lf 25233924152) (lf 138553095848026)) (node (lf 12819095707) (lf 7449747535) (lf 3244301) (lf 12819095707)) (node (lf 4228243499) (lf 1117012018962530456) (lf 3195211) (lf 4228243499)) (node (lf 16711622837) (lf 193520355377184) (lf 98966247473176) (lf 16711622837))) (node (node (lf 10330320810210796666888) (lf 1459208065542299714) (lf 1711436586065690684) (lf 10330320810210796666888)) (node (lf 29140078370853) (lf 7583965263) (lf 3227927) (lf 29140078370853)) (node (lf 62125695672361) (lf 6241869853) (lf 3391835) (lf 62125695672361)) (node (lf 855787295844155546) (lf 16175145129) (lf 119858042454056) (lf 855787295844155546)))) (node (node (node (lf 1679533) (lf 16980091053) (lf 8523751535) (lf 131953878499386)) (node (lf 2214830107) (lf 12101424440460528091144) (lf 140203706269886) (lf 2214830107)) (node (lf 128104984289445) (lf 1531274456545656852) (lf 3309873) (lf 128104984289445)) (node (lf 11363464594523139899412) (lf 1135028616360984732) (lf 3359091) (lf 11363464594523139899412))) (node (node (lf 46732801155093) (lf 17114325151) (lf 141303419363561) (lf 136353669906516)) (node (lf 2214846491) (lf 7315529805) (lf 3227907) (lf 2214846491)) (node (lf 15906218155) (lf 122060220711062) (lf 3547567) (lf 15906218155)) (node (lf 1515701) (lf 140202699612367) (lf 3441021) (lf 1515701))) (node (node (lf 1253527) (lf 1153025970560958624) (lf 140754200363224) (lf 2064508)) (node (lf 1318945) (lf 7449862223) (lf 3162383) (lf 1318945)) (node (lf 7449600047) (lf 51133398278171) (lf 3375445) (lf 7449600047)) (node (lf 16711622825) (lf 1908901) (lf 117657945423896) (lf 16711622825))) (node (node (lf 119307817394325) (lf 14295867589) (lf 140754468831452) (lf 119307817394325)) (node (lf 12148121765) (lf 132505178579145) (lf 3195163) (lf 12148121765)) (node (lf 11879702697) (lf 6241820749) (lf 3375457) (lf 11879702697)) (node (lf 33539064504365) (lf 136905372803273) (lf 138549740404776) (lf 33539064504365))))) (node (node (node (node (lf 145138219417609) (lf 68723570810925) (lf 68727060930605) (lf 117659824472116)) (node (lf 7969822190145161560200) (lf 5302198343) (lf 2089087) (lf 7969822190145161560200)) (node (lf 3154436131) (lf 5704933443) (lf 3227941) (lf 3154436131)) (node (lf 1080961229026328744) (lf 68725718556749) (lf 3359079) (lf 1080961229026328744))) (node (node (lf 1433759) (lf 1564735) (lf 8523735087) (lf 117661166649416)) (node (lf 4093911069) (lf 119311039013061) (lf 17249067257) (lf 4093911069)) (node (lf 12483674283) (lf 990910679573102740) (lf 3506485) (lf 12483674283)) (node (lf 12752191654) (lf 8523604055) (lf 3408249) (lf 12752191654))) (node (node (lf 14295441557) (lf 17114325167) (lf 9445818464106941382832) (lf 131955757547606)) (node (lf 4228112411) (lf 14832738507) (lf 3482023) (lf 4228112411)) (node (lf 15906218149) (lf 119311441666201) (lf 3227975) (lf 15906218149)) (node (lf 1515673) (lf 1144036915261587614) (lf 3383707) (lf 1515673))) (node (node (lf 1302679) (lf 5033746499) (lf 8389615707) (lf 138555109113976)) (node (lf 88521290514584) (lf 14966972619) (lf 3326223) (lf 88521290514584)) (node (lf 11745452199) (lf 122060556427418) (lf 3539285) (lf 11745452199)) (node (lf 94905178124558541550665770) (lf 24025874502) (lf 138548666662936) (lf 94905178124558541550665770)))) (node (node (node (lf 13423018121) (lf 12685107373) (lf 16175177901) (lf 138550545711156)) (node (lf 1270046982769180699) (lf 12027664488512367419458) (lf 1720444884832075838) (lf 1270046982769180699)) (node (lf 31338833174565) (lf 12470404365078758056002) (lf 3457321) (lf 31338833174565)) (node (lf 31339638579221) (lf 139103053766869) (lf 3506535) (lf 31339638579221))) (node (node (lf 1237141) (lf 1564859) (lf 1974385) (lf 136352864600136)) (node (lf 10805813403) (lf 8560262142083443753096) (lf 17249050865) (lf 10805813403)) (node (lf 7315234859) (lf 1540282755446358038) (lf 3391803) (lf 7315234859)) (node (lf 12752044182) (lf 69825364451415) (lf 3506553) (lf 12752044182))) (node (node (lf 117108525703317) (lf 12685090993) (lf 203417839091762) (lf 1785946)) (node (lf 12819112095) (lf 5436465227) (lf 3178761) (lf 12819112095)) (node (lf 3288719399) (lf 136903762026649) (lf 3424585) (lf 3288719399)) (node (lf 16711622809) (lf 193520355475536) (lf 3506559) (lf 16711622809))) (node (node (lf 18143619768341) (lf 46734143692867) (lf 8255135803) (lf 18143619768341)) (node (lf 3422871587) (lf 16040845519) (lf 3277077) (lf 3422871587)) (node (lf 16040583343) (lf 6241869909) (lf 3473751) (lf 16040583343)) (node (lf 103916399583387) (lf 196819963920422) (lf 109962437656616) (lf 103916399583387)))) (node (node (node (lf 147339658756124) (lf 12685058221) (lf 16980484269) (lf 117660227125306)) (node (lf 120409073885339) (lf 1646665) (lf 140754603065534) (lf 120409073885339)) (node (lf 10920724719606218145828) (lf 1531274456545771588) (lf 3260715) (lf 10920724719606218145828)) (node (lf 11363464596172608782372) (lf 139103053717709) (lf 3441009) (lf 11363464596172608782372))) (node (node (lf 1220629) (lf 1564831) (lf 13577312605488510795824) (lf 119860995244116)) (node (lf 14832378013) (lf 5436448843) (lf 3187075) (lf 14832378013)) (node (lf 11879686315) (lf 122060287959238) (lf 3277117) (lf 11879686315)) (node (lf 66524279119897) (lf 122610245099727) (lf 3375485) (lf 66524279119897))) (node (node (lf 47830836387863) (lf 1153025970829459632) (lf 25233924152) (lf 139652607492186)) (node (lf 14966579355) (lf 5302214727) (lf 3260685) (lf 14966579355)) (node (lf 7449468971) (lf 1117012018962432152) (lf 3244363) (lf 7449468971)) (node (lf 136901614280873) (lf 193520221159456) (lf 102264782405656) (lf 136901614280873))) (node (node (lf 10330428896601853558792) (lf 1459212463857246274) (lf 1711436586065559612) (lf 10330428896601853558792)) (node (lf 1315075283132653602) (lf 5436448841) (lf 3424537) (lf 1315075283132653602)) (node (lf 1369121227842879528) (lf 68725718605909) (lf 3440987) (lf 1369121227842879528)) (node (lf 103366643761306) (lf 16712016073) (lf 1376296) (lf 103366643761306)))) (node (node (node (lf 13691617436) (lf 16980091037) (lf 7584210991) (lf 136351925076026)) (node (lf 1946378261) (lf 1477220814650114056) (lf 141304359002361) (lf 1946378261)) (node (lf 8560118009301034107016) (lf 120960776315076) (lf 3375413) (lf 8560118009301034107016)) (node (lf 103366442524836) (lf 1826911) (lf 3391859) (lf 103366442524836))) (node (node (lf 46732801187861) (lf 12819325103) (lf 9445818464107210014928) (lf 138552693194836)) (node (lf 2214846487) (lf 6241755205) (lf 3260675) (lf 2214846487)) (node (lf 11879686309) (lf 119311441764553) (lf 3178821) (lf 11879686309)) (node (lf 12416622761) (lf 140202699612319) (lf 3473789) (lf 12416622761))) (node (node (lf 14429659287) (lf 1153024871049330848) (lf 140754200363192) (lf 2080894)) (node (lf 2214846489) (lf 14027448519) (lf 3211535) (lf 2214846489)) (node (lf 11879702699) (lf 104576584825608357357961290) (lf 3391829) (lf 11879702699)) (node (lf 16711622809) (lf 1613989) (lf 119856968712216) (lf 16711622809))) (node (node (lf 119309428007061) (lf 1630279) (lf 140754468831420) (lf 119309428007061)) (node (lf 98967590600869) (lf 114912791199944) (lf 3277083) (lf 98967590600869)) (node (lf 16174686383) (lf 8389369941) (lf 3408225) (lf 16174686383)) (node (lf 33539064504349) (lf 136905372803241) (lf 139649252048936) (lf 33539064504349))))))
set_option maxRecDepth 524288 in
private def p2438883 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2e418f459380d206a22c2c47504020dcc304457b88ce11a430c45758b1615b4144833300aa0fac08081ac8ae315c430c846708e515ce09c80fe8ae30dcc30c453b845e1b2200bc53b002d00962bd802489af164c26b44bf8b2612fa001c593000512f62d184bc8a0f168c28344f58b4613d2276c5a309d90c3e2da830e8aab16d42aa45138b6a144a275c5b509d514462d98510889f16ac227455b8b76167a29ec5bb0ae914be2dd852e89b7171c26d45358b8e15ca272c53d0a69138e2c28570889f168422744db8b3a113a187c55b061d0096272802489af138c012401789b6005a26ac4d5002d12fe26b8016800712fc00144bd897a000a38fc4af0e3d1b3e12186ce8f3b0fe4362478583c21e12030c1c700c11cee1fb873a8f3712b43c4479983aa139a162c2c505651e5e1fc84628f2b002c04242e388820b8c22445238d521c9a26ec5ab0a4509de26e802484c30a84151826104ed1e4e1c2820908ed1e461d68490807300e410481988f1f02b40cc44d9802e15ec26c478d875e0c24196478b86e618da25cc4b9000515062d185408f13084c23f4787824a07c23c2c00b06a202123c1c46706e611ca3c0c16703f1032e1dc849c815f032c05780e687ff0ffc22f477f88021cea3bec1c500d21bc23bdc3090c6d14a60e2820d0a511c0620787008ef3009426e851a8eef0a24229873706651d7e2de8581070a1d7c23b439787320e5c00f4061846e01840d4477585960bfa2cfc59f089d1dce2158245092d1dc61ff86c48edf10ac12384968edb0fc41f2476b849212623b4c341064113762d984dc8dd3194c1a586288ad31ba42b447678312065a393c4650e4d1d962328472899300f426485c08ac316ac2b044f78b5613da3aec75d0b991d8e25384608ec3113418c454f8b56153a3afc0a707a11d762c683e68e5b00cc396475b847212722cdc32d07ce16342b745998b361662389c4530e260c5a34ac41d05121a5424644e189c20092352c6a508a51b0636084528aa716cc2a982b08eb3009427185930a0a038a3abc1b708ad1d56251871a8b0716142c1475388d2080423b47518486125a3a7c7090af9171620e848c8b2b17142e385948e9b1c3c23b474b8da616f23a4c41d0e8f1bac24647458b7215fa3a1c1cf01091d061a086988e7f106c24b473d809a069238cc0650e3116a639c85a908a51cee1a284628e730bec1e7458b8b56162a22cc6b108b11b9614484cd85f60cb42b484cd0afa0f3a2d4c6e50b5115960fd8476899313242b2872e8d071a0c39747378e12169239ac41b08851cce18183168e63075c22f472f86060c62396c2b306d51cae250847e8e53128423e4727874e1232392c40309051c8e1838678897316d425c44d389a60092390c03903311c7608083e889a3134400b44b7807a0c6225ac4b709691b0e144832c8d67114c01e86b18b5e1ac418c4417895e105c10f84110d85105e240847f07321b5a10fc21f0d65087610e8415082e1c7238fc21d0826104438ec67d003e087c240421d88fa11fc10e867c80f706cc002807a8cfb0e5433e471b84721262290c21b0341142e28585208e330d0c19d41198202046238bc5a708a51c5637584908aa3166c2a8432784f60c9a389c55f0b4d1c460e784608e1f1a9c2db470d8692118a285c5bb0a151c2e1d386ef0d2b1a54196456d8b5615b2341c68306591c262e385688cff19fc246453981ba0212116c025045a138c2c985388dbb0a241f344f189e216cc28042d385a61b720bec17d04a9139e106819e8987009426184e68e0f0bec1ea470581320daa262c52303d2131429847038386118a380c40d003d1bfe10d84808dfb1094246450d8b56143237dc41108911b5e20886d68df308e435b46738ce6148a37bc3f908bd1bd61a586f387ee118a378c22f03511bbe1d384908ddb123c375c5c50dd313342d284528dcf1234353857c8dcb13142c046e38aca11dc26485c08cff19fc2e246e184fe0f9a36fc3ab07aa1b7616a848c8db716ec29046d98d52123236bc413003d1b562d784f98b0a13e2355c455083a1aaa369c4550da313142d444fb8b6613ea16ec49105ba123a26fc0250122137c27ec5b509f91b3e0d4825103e51b3610d81bd04b11b2e13e801e8a1f070c0d444c7898e143a364c21303e51b1e20b801e8d8b077422f46c3872e11f2360c5a70b7316ec2dc46bf8682118a35ec34108c11aee0ea845e8d730e9424846b7837a06a2294c0fb033d132e26585288d6b169c22b46b3843a007a354c6a908ad1ac626485648d5f12b423046ad8336149e2b285850a4d157e2dd855e8d57123c354c5a50d4f171c2e246a587ce161c2d246a387720cf2260c4c101211a861b984768d3f12b434ec1c908bd1a6e0f3852d899a14b234cc1c908c11a5e146832d05ba0f9a34ac56d0b56172a349c1d50962117a2a3c5a30a8d1a2e22c85178d161482260c4ff0982145c0914691838606aa347c1890402065a2c3c5c70b0d1a361a083388d1716ec2d3458d8b361632344c03706311a1e04c83668d0b090c0f946838cfe15a2340c243093919fe266855c8cfb0e4c00f467b848607c2269c4df0977005c25d84d2896b12d400146798006005c25a85b309a119de0018025097216d426f467589be0092339c4c50b7919c622784550b3a171c2d2466f80ca0cea336c0510645) (q (ReplayFast.packedGroup 6 0x1a9c24883ab075a123c10081890a5a079c0ab81e90b7a13742b0835b09ae19d427f8091007e067418c80eb02f1136e01f819c85ab1fdc0484299833a0c64079817880b7078c046859f00b60b5203ac46107ee0d4a02dc22904560d6c100837f0ea616f42df85b70b82158427b84dd0b3214b435385830f6e136c0e484510312200413b867509c214ac27e84f5037600f425b819d063a1cbc0bc85f300b603ac0f580910e7603842f783d7053201d226dc1c90312066401e84db0ba51ede40281b303620dfc3a985c10b0616fc2cc82270f9a1a741fb83f10bb2178c17d841d0f6d1f362db85c10b0616fc2cc818909b71f3418184da8f9b089c34c869d06920d443e6862707e2122c32382fb0f6f10e43db83d685ab0b542fd837f0d821d4a16ac2290456089c23881e306fe1d4c2db85c10d4e160c40281b1036a06cc2f2880701370f4424683cf01ba0b5412c825d04ee050428082250136038a403c227074e1f0c324480586fe1d4c2e085830b6e1a9c2de84dd0ac208a411582010ece1fdc0cb827181e609c4400c3ab100109c613b82710ce9200e36483ce88b31074306403b84ee19d43fa803b02f2116201dc03b04e3134413884b88fbf0e9c3fc46df8fea12dc0bcc3070971056e1a487de822b115c2d386db032e1fdc2d785830b4a1a9c23680f30006201c1158229091603b640180e30dbd00260c484570b4e1b6c0cd803d032e1fdc2d785830b4a1a9c2d684c70a5e123c24883ad0756045c40282770cea133c280851b09a213f43fa80e301220f5c0f682f705f203b400481790229054e1a387de822f054c0ad81169013055c269480588ae169c2af88048007115c2d286a709220eac1d6848f0b4e1b6c3fb852f01e6062400183070ab5000e00184bd09fe1384048815703d9201e22b85a70db61fdc2d286a70abe123424783ad075608a4402c27709c219d426887f5097a09c61838271062d200e280850304ee1fd4400c2d3079d1ffe181844e8ffb10d421981730d911fee1f8845e8ff30c0c19747f7831207fc01f8198811b023410e865c8fe3066404f81e8861f0c3c2ad47af89fa144c0918671812207aa151c005054515e607183d28acf1074331438b802e15e41c544df82ae137a20bc2e7058902363058189082e02343d785670bfe190432b83050fe219c433447f18c821c442f4836f060a062425b84db0ab9159e20b808d0f5e17dc2b387dd0fe11fd61c0837d09751fce0da81978312065a3f8c5f7036a18e422b85a50b5e1a9c2c1864f092208a411581e50f4d1fae1b884ba8acf1ebc3f587dd0acd1fa617b82a28e4703cc07a87228acf193c32d87af092218e43f481e586de0c140c481b3007a12dc2ae85670a6a132c1b081e503311ab60d9803d0d5a12da3f5c5cb03121fac31e86530fdf0c1422747eb8fd6193a3f6c37d0fb11fae2e585610c720c141b784b70fd31a641a485e08fcf0fc42f147e58e72178a388c3490e211f8e1a0845c8fc30d0c3efc0650671105e20b865f0fbb0e94327474181c60f5a33bc105020619da20bc4170cbd14fe06f82770a7d105e3a084170cb91f6e1b887d8882f1f4c20b47d985ee0f3a20bc7af082d1f4e2e586d108a6196a3e8c1c70f8701940d4419783fa03d40cb47418e8202323dac65905f618aa278c7cb091902363e1808c899b0c0c3e9408d8f5e133404686690bfe193432087b50c21023626687a30f5e1f4431a86490be6190c303830506de06d422b85a70b4a16bc2af853d0d4e160c18c8361092200f404684f08fa31ebc3d184cd0fa11f562c183ce8fa3182c327818906121f54248822b045218e43e8865a8fab0c243e947d188a60dbc2d786b30b061e9a266c65f099a19123e6c3f107ee191c3138609883a1b9c39c44cd8f461ebc34e83f107ee1f3430286090fa21834301830306de13323a7c74f0e711f361fb83f10f9a18dc314865106061a523e6c30903120fdc1f887cd0faa0cb23e6c56b09c6157c2e7848d083a1f3431d87d7807a0dbc18c47d586120a24316841d091a1f4e22785ca8f9b138c38485cf0afa1244246822b045210743d3863a8f871e8c3d787c30f9a1954325866b06121a741f883f70cc61a5431847cd8cbe1f3430547d187ee0a2430147cd8f4619143d787cd0c9d1f3e2e4848c8f9b0c240c4855b0b92105e24684170f97107432c4671836a19c23e1c60b0c8a06243d787c30bf617d418487c98ab61c5a3e1c1890f5e1f0c2ad83090c9d1f0e2d387c28f8f05cc21c47c5845608a426947c38cb61f060da84568f7f01bc1e847bd80aa06a23ddc1b103311ee61a787108f6f05c406e825c8f6b06d40c483030ce1022e197808b06c11ece13a85538aa614fa3d8c1890ab51ebe236846f0cad13c611487a6811702fc04580e309e201623d6c0e3097e14122abc2b1097a155a3d5c6090742181a3d4c50101c51e9e182836f079e0f4416984d70a0a038c04e80a506c20c642b085768f4b0c2419746df87a21b7c1be84d28c3311b423586188f471e8c1d283a70c851e8e32683a10cad1e861b98652855b0b8417582ac8f3f19842f283d1079e038406f86c985f20bd426945c780a608640d045bb86e6195a2dac4690c3516ce233864e8b570dcc32745a38bd217fc31985a185f60014150459f88d21194311458586e6190a2b8c57b0ae21614239459d8646) (ReplayFast.packedGroup 6 0x18ea406c8050c6e18f4404c3730b611fc60da81b30fe219a2062c0c501211fc63dc85e88b631d2c3a9405b80b6197a2d1c5a30cc90a1633a82f3050a0a82285c0c71019137e0aa81228257028c0f4411b81ea065c098850b023501e6345819880b7016c1ad8189011a08040f1859f0b6201e42f8812b0362137c24885cb0b9215b436885b90a5e1d4c3c9847503d2079c1c1812f097e13fc22985fb08c20d041a585f30bde0244062883689bf06c41d385f309be1af42fd44df836e0a9640885d28257062410080bd054a12442e585c909ba16e429787670ea607a40f3812b01d60e0c26c84bf0a3213fc4128090854b02f40c48201075a0eac26f83a70be60eac1d6839f017a0624100875308ea0db41c183c909da115c2fd83410ed21f8c18f8337006e09ac13f82a5033217bc2928551053513b60c485a70b4a1b6c29786a70ece079c2478133101101e60c4820103c6167c03c883b036206d40d9880f0922172c2e484dd0ada14bc0f481e70b720d6c0c4820103c6167c3a9879308ea0e0c09784ed0d3219ce3f8883089db0d6c2f284d5097e13b427f88450ce61922422c7e10f860eec1db8833846a00b2407c3a71066203c2f2483b817a130234dc0bd0d3520b626c882c817b062410080bc905b203428c882489830d6c0c48201105a16f42db84dd0a5a1a9c3b3819703d2079c247849101e6055c1d684c0905b0d6c34dc18904021d4c23a83830d36102424885cb0b921374297876703d2079c26880f3101a1444412c021024501e61ad81890402211403c81b30bb61c4431a83a70dde172c2e484dd0ada16e429787530f2611d40f4838310761fc626884bf09aa13ec2778673808202440ce80c501e60ccc1978269097902f63c985bd0b6e137429687f080f30d6c0c48201104a00e42c884910b96172427b84dd0b7214bc3a981e903920e0c406845f018a02f403c83f7000a189201cc7930ce600e22c8c3ab075a0624100840909bf16dc29686a703d2079c26f848e88130eac1d6818904021d4c23a83830d3612ec26c86750b22102424785cb0b921374297880d03d1102621184088d37062434d48258312080441286ef0b96172426e85b91059209641285da908b0d6c421c63d036a210622b81890402169c2d285b90db614bc35387530f2607a42488383075a20322d8c5b10bed20f62e0858307a120de14483328fb30e0c3ec481381d604ac09144f389e6140c33a80e3107920461cf83a70fc217ca3f3c2290456080422b85a70b4a16e436d852f0d4e1d4c3c984750ece0e0c099867109761364408848c8b63016c0f1808d0b3e16c441b8639036606c4373c2290456089c0c4820108e2078c34c845f069e0d2c41885d9074e1b9c2de85b70b821374353858301360e0c1c2883f103603d4275804103391b9e1d38229045608043a9879308ea0e0c3f384bb10261b9c40d47e7880e1f9a41fc4bb0f5a19d241ec3d505a2016602c83329077101c31d883987e21a7241bc08d03c6167c02d85b1036a196a415c0f50339206e281867501c60bcc1ea480f873e0e9c3f086488b6316c414045d183921bd22d8c35b105616c4272c2010312137401c876701e6065c114822b09ca16dc2e0852d0d4e160c405822904560624100838310351396100818909ba00e40cb8767045208ac3a984750706203426884d904ee16441d5883703d613942e8880f091920de26e803907061344288883581e6048a417c1c90e7516c626e8201031206641ad882f0b82160c2d88385014a0f441cf83a7104620ce34c883186820d3c2ee45b1905e17042c185b70d4e14b426e8197045208ac2d887ad8756200416983830f5a0f522d8c20109ba1d9c0798189032e16c2417c20109ba0624416c199032e1d4c3c98383097e13bc020482b8a6216f42e587530706080423a879306b619c41ad86fd104d20a626c85910811209e114822b09ae19d427f88268ce308a411581890756135c33a84ff0ce1209e3a98383040211d43c9822b031219c2412c7110c69208e2ed815b0c690a762de881885030a742de84dd0b82160c2db86a70a5a1b442a78280904309ec1f2481f845208ac0c48201075616c2140c2010312066422b8281070a00e405285e507a220760e38806850308043b380f3032e0d6c40e836d07060a0240ec22904560624100881b900216c63d78674853b1d4c3c9836d070616c426e854f0da20a060c48197097e13bc1008199006e12ec114822b08ae18f433a832504d609ec31782f30082001440a82810539202e406880a8b630d6c40c84cb0b62115c32d48198a621d4c1c18793045208ac0c482010ece065c40680f31017136440581ea8b7f08a411585be902f09ec18f48158ece065c07986788b7f115c2d386db032e12ec33a83ab0b7d204e25d84d9102319d42c8880f88421022406c197097e13fc0484671897604bc33845bf8b96160428185bf0ce91ffe34587f28b7f0b4c07183d480b7062404681e30b3e016c2ff837f0ea616f43ff81b5036616fc33447ff86fe1d4c2de86d109ba062410081e30b3e115c0cc8669007a16fe2f487110ffe193202dc08d03c6167c02d85be9017146409147cd83121ede22785bc85ab062410084d704ee13fc16a875308ea0e1c1c484d10d37065c097869b0a3d0b560c485bd0b6e137429682d503d116fe1bf87530b6e))) (q (q (ReplayFast.packedGroup 6 0x12bc33084230cea1fd40fe84c5032d1026001837d070206cc1e483ab08da122c04d87f5095e07f40cb86610a4a147c0ba85990a5a19c421b40f5874e0e7c1b680f50bb6102431a44cf80ca168a07ac3a7073e0db407a85e50c92102603285a306c909c6172829281eb0eac1ad86d30fea026c004400387560eb400a82290005001e1ad846d0312016c0038271092208ac11480f50bfa17ec2f881b70eae00f425785a70b5e17e436d85830fee06641e781fd0d9103d62368491045208ac0d980f50c7e18f43ab86d3095e169c2d7863b0db6160c16d880281eb06cc2368491045208ac24681890812199c25786610842026c27e84cf03fa03d40cb86ad0a3e05e4296812103d6004c04844cf836600f4036879f0b02158426e86df01e6066a204c46d0eae00542d78583100109c6236818904e217f42fd85f1036e1d5c01e85a70b5a157c36d8599063a1fdc0cc81fd095e17e435583ab075a08a4245809b04ee1b2425d851b058205dc21b427184e218e216dc18903fe1c82138c35b08da09c42478113000700f40d9846d03121d5c2d386db0006066a138c3ad075608a400a865a807711b40c4855f0db6065c138819a802b00f40d981890eae1b4c2d3855f0db6066c079803a800f11b402d80150bfa17ec003848d095e10742fc40078ba611b41cf83ad07560e9c2f9806506720cf41a3827f0bde0b6c2478007095e17e2003c2fb0846114c13b85ad099e154400382a085b70e9c2f9839f00ca0cf413f82270916071c0d68453020216b42c683ec802b016c00a863908da123407681138cce12bc20e866081db11b4248822904561b4c28b80818f8216bc2c180ec802b016c1cf83a7002a18fc31e85db0c6a06d4032845706720cf42d783470b06004431281c7095e18ec17d83d701ba0204018836706d60e4c17282b2802b11b402d8015091e0e9c1cf8189081213742a786d10f82199c2f2864900ca0ce419e834704fe18bc16d81ff007e1fdc0ce81130b860a8216dc4090da21f041d386490bca0e7c0328339068e18bc19e827f0cce153c1d583ad06b611b40c482db0afe12bc297866108460bec33a829b09fa09cc04884bb03fa07a2204c3a7073e11b40c48531081207fc28b81e90bca1924044806506d6168e19c833d05ca0d1c149440986b6102400485e48813160416dc3a706b60b6c004864885b70eac1d6839f06b6019419c83470012199c31784af0cc2108c08ac2fb04ee1022004c1b508da045400440158b460b6c00a45a38da21f0440e85e485b70e9c28b85e505b6192228bc1b508ae145c3fb42db844e1f4200ac581074e11b416d80150b4619240da85be8b470e7c36985e500ca0ce40e383470b451b4e0da87fe8b47160411483ab075a09dc28080e307ae168c0da86670c5e170e17d84af0cc1168e00a846d0b7e201a16dc229074e0eac1d682db0c9612bc13b85a30c8d16ee364874085b708a41d583ad05b6071c16982770b471b24204c5010e810b6e114822707560eb413b850101c60f5c36487c305a7179c25785e2853b080c23a812f03cd046e21187c6813708ac1148674811b0b4c16d82a080b7016c3054071892208a4115847708e60f3c4008203057a134a02dc08d00b601c42ff809b0c821fc404d86410b761d4c2e085830b7a1b442a784570cd2046c34e83f707e218cc39c866482370e7c3d1871106821f8c19b83f707e209fc2d1409b8b761d4c2de86570312078c2cf87ee80e3016c0f1808d0b3e11c408d81b1053a17d41b983a510761d4c113822b045216f42db85c10ac215b43538583081217c404d85fb0f72174c230834107a217cc03887a4813717d41d281b1036e026a204c3a503620c1425b809a853b046c02d808d036a06cc14e8408899716e43a9440983c6167c41d86530bbe170c20482d50e1d0a7608d81b3036a06c402d81e3011a167c14e84cb06221b9a2e1c7b90bbd132e08d81b1036a06cc046805b053a203c114822b044e078c2cf84710f421d4c2db85c10d4e160c04d429d845208ac11381e30b3e11c414e82d50ea616dc2e086a70b06132c1d2809a8997177c04d84098e221e8a16ac37f0f150a760c4863d0ca61e8418282858f6e1d4a08dc05b0312023410081e30b3e046c2fa8373074a1d4c2de85c109ba15b436885830332115c2fd81c90fde17c43dc84610ba60d041e885f300de1e9208dc05b03c602342cf811b017a20ec142851f09961a9c2e1840909210a1641d80bd031208040f18767032e03cc2c884910b9216e429785710ea607a40f382c31059046e16a81e3045608a43698451053a149426585510b8615c43a9879305860dcc3dc81c90bbe11841a086e90c86001408d84bb05090a7616a86d3045208ac0c482010ece065c0cc80f3053a0dcc1d287530b6e170429a86a70b0620943a985c10b0616dc35387a990020f44272c277014a1ea214ec29d0f7213942ef46d3845208ac1138189040211c40f1868b06e61d4c2de85b70b82137436885350d4e160c3b3819701e6115c369882580720ade1d28801079e19d425d84b9056e0c341af46d3874a17940e3809a8d17194c3a5868b0da6206216ac1890402209441d863706fe1d4c2db852d0d4e079c247849105ba055c1d682d490770dcc1d2870f8ea61c3c2484825901a201431b8373074a1d4c2db86a7091a1a741f88811883a) (ReplayFast.packedGroup 6 0xe94000805b0962198c05485e7069e077c09585cb0b9e15b42c181ff002218c417d82b50246192a15ac309065e0f5402a853883ff000400382dd00b6195405485e703be1bd2095c001000e0b7402d812b0ca902a62588663074a06cc09585cb09ba0b6c0cb85d1015218c2095c4b10cc60e94089408783660b6c0cb84ba802b037c26940078002016c00382dd056a172c2e485cd0b9e13742a785990b0612c404385e703be198c297835b062211b40c481fd0ace0c3c37a863105f61ce4219801503fe04aa043c35b03660b6c0cb85670cc60c440e482f706820d2c32580870c610bde23182f706da1bd4318800505f61ce4150839f074e09fc19b864a85ef0c7c13583f703ca18c215ac46d056a123a16ec001095a016a140c7250869021e1d382fb0e72005421940078002016c113822b04520a042e585cd0b9e13742cc8583000e06cc25685e70962198c20e808703fb0e7c1d382f6810f07f40d88189010e07fc0ce80ad064d07f60d8811105b9021e0d8830f0366179c1a7818903fa021a187c17505bb0c3c21c40878366179c1a781b10d9210e41e981710222037412a81fb033a1bd401b8011010d07f61ad831106da0c6c190803701eb06240fe882a800f016c00082810b9e160c2e685990b9214bc2e584dd095a12c40e4866305ba0624114822b044e0d6c188846d0626107407a800703fe0664193c0a507a60c3e17d830e800f065c0c486c9000e10e41e9850302e2037412a81fb0ece03cc3d740f5832e03d418dc0150ff90c4e0cb822904560c4416d86c9083a1ff400a83ce861f1bd431842f782b6192a140c46d05020b761cf83a7095a192c169c0690d190ad625885668503123425884ad0acd000632d8001017b06d42fb40018d52000414080bd101217d205ec46d06b61f9c24882dd075a115c23680bd0402169c2dc875308ea0e0c276428180020b4c23682b5050220ec42142d386fe16c2140c46d101a201414042b5800211b415a83a505a61a2c42042d3862211b414080bd062211b414084c0856b0c4423684910502202434542a58e460c4c17c83ce83db0c7418d837d0e45079617d82a2825b0d3419341238686071c03287c3049a0212076c10507d102a618885cf0b06172c2a7800505f61f6c26a854104c1009617d873901520f5200ac2c3071500063e980010cb9001e36485788003016c0008113095e1962001c33f102d000632d865d000e06dc22b85a70db60b6c2d685990a5e0e9c1d583ad074a0e7c001846d0312016c00085f50be60e3c00a8367067e02242f780ed091e07b40f4812d02ae07ec33a8025090612ec28e8403095e0bdc0bb843b0bf103b61d583ad0452122c012851d095e17e417d8433087204c40bb4001800e06dc22b85a7074a000c236805b0da603b42478001095e107432840018a5e0e7c2368189071e0d9c04481ed02ae0e9c1d583ad074a0c4433a85130246000418740ed8da606dc22b85a70db616b42a88599074a016c32781b705b60e7c00a838f09160e9c1d580ed013612bc25d8647056a0be410f8725086503b619f80ed071e122c1d583ad01361ff425d8403056a087c24140ed873e0eac0f280ed0f890796257862c81db001417b82a104fe0206034833c802b0e3c190803106cd001e1d3839f0006020400a83a5073e016c07682a5036a1f042d386db01ea16b42cc852f0da60e7c1b6836701120f241d383ab075a0c442368189000e123c0f681570cea13ac289812301e601040cd4007873e131400340f58312133a00ac3a5073e016c00a80ed8f461f842ef4015874e0e7c00a80818bce1f843254015873e0e3c1b38089074e0e7c00a85f30fc2174a00ac1b50f82169c36d85af0b0614bc36983a707560eb41cf846d0312005424781e903da07fc0ab84d70a0a16ec003c4af000d00561d383ab075a0e7c23682290136135c2828513031212bc00385bb03fe1d9c004c83503d5001e16987e10c8d000e236818900b6001c0018491045608a400a85f50bf617c4182836f0d66002200ac46d092208a4115848d010206cc00a863f0c7a18dc3ab84af0da6169c2d7863b0db6160c21082db013612ec3648371079d0056236849103ca0054329408188da124424680810c7e18f431b81b5095e18ec21084550136169c2d786db0b061fcc07683750fd503b62368491045208ac246842109ae14140c484090f5207fc0cc408188da1244114822b031203b43298009860a1e9c227858080070e941d683ab0bea195431b865300061b4c3e08517001216bc114809b0b06135c3fa8505095e038c32886c907ad001e02d800701ea02042fe84af0bf2044e23685c48103020431c846d091a044c00ac46d092208a411586fd002902062368491045208ac2468189010218fc31e81b5095e18ec210845509ae169c2d785050db6160c3f98409099f07fc3c7440981c61b241ea408188da12341c0811308da1244114822b0da6020207ac36d08da06241cf83ad075603d42fd85f106ca0d9c04484cf0ba606dc3ab803d0b4e1b6c297819903fa1fd404d8409091d133e1d385f3073e133a204c1ed03d204b40ab87f50ce903d61e483ab08da03d40d984090c7e18f436987c10b4e16b436d859905b612bc31d86ab098b122c04d8433058612ea204c1b307560eb41cf836d06b611b40c480030cce0d9c0448409091e)) (q (ReplayFast.packedGroup 6 0x884111801e84530c143eb413b83e604ec0fc42038386069a0ffc20106ee0664293831883fb129c388419b896220e20cbc321064602ec365417587621bf20b9c33b05d60a4a0adc40b08f9055e18283608247162c36e412188da08a4089c423091d044620a86c6821f03d408784d107061014239410f870a081423b401585f61ce43ec83d5070a0052081c5810ebe1f6426840f5840603ce203847481c7172c2e785610ada160c39787bf0ff1004e009860a8153040c1f4408d86ce00c4192405b907a1d4a01fc2f9058210ca01dc2830119009619f831e8027000432f4009880a10ca000c0010bed001e35385c48003001c000805b00260024236883b040200ec1d683ab004a0dfc3a985b70d4e123c0c485b70a5a079c0ab81e90b7a137426b867509fe1f340bc809101e6136a012c02500760e9c1cf8822807711b424885c90b721d4c01cc37f0c710096236883b004a12440d9846d031200e441d8590804b06cc0c480390402172c2e484dd0b7214bc34781970ea607a40f380f3070620b2004c4b100120e7c1d380250076208c1cf83a5074e02a40c482010ea616f426e85b70a5a15841d5822b08da026c27e8299007e02440f580e30242048a071c753045600fc1d5822909ae14142e085830b7502a605485e280770dfc411402588da06240d98039074a00ec3a985bd0b6e1374296868f032e009201dc46d031206cc01c848b07560e0c1bf83c9007618ea004c0090392038c2e0858308da16dc353848d0b7a1374114822b021e03d43d4837f1021043e07185c10b0611b42db86a7091a062410085bd09ba043c0888113007e067407981231002026a091c179089d044e236822904561eb43ac83d0822318ec2ed873902b61892087c38507060dfc3e284210c75038e114822b040211b43a9879308ea0e0c1bf863b080e1f1425f84210a0a12342e7858308110026114822b040211b40c481b3007200242de85b70b82137429685350d4e160c3478199032e1234079803d0c76108404d87c50f5e0de415b400988da06240d98039045208043a9847507060dfc1b9863b080e1f1426c84210a3212342e585c909ba14bc347850b0011031621282870eba1bf204ec27b06450236185832c8027000400983a7073e0b4c322408782ea101c21a403b81361f140438175080e14942cc8436804b03cc40f4013800e0804000846d0312016c0f1803b013a02340e480130b9617242e7856d0b7214bc2c187530f2615c41c18373080e177c26884fb004a07a406283730dea00443148123106e1612012c3830976140c11582290811004e046846d091a1084248822904560004003803b00b602740e4820101c616f42db85c109ba14b42c180250136144c1e880130eb1009607185c10b0608a411583730dea135c31485050049038e23681e30ea61e4c2b88383080e1f12046c05b0002001c01d809d096211b42f1865103be0dcc41d8753044e16f43e18647011a15d4316409d896208042368189036600e404e80e30b96172426e85b903321d4c01b836d07061da42c288150616113a071c46d092212342108229045611b40c481b30072038c26e81970d92044c1b980a58ea61d141e7409d88da06240d980390ca20dcc41d8753045608a42de85b70b82137429a86a70b061a3c0cb80f3056d00ee000805b0962001c100846d007602742e585c90b9a173c26e856d0b1616e429785990b061d4c3c9847506da0e0c052846d040211d4203875307060db43c9835b06220624088869b03d219cc1908037033a043c20e83e8822311b41008475080e1d4c1b683830f260624115822902e620c40884173845208ac0b94111864200dc0cc819d02221b2420e843882e712ec27940a58bc60d3c190803701ea20a204ec46d03921234258841d02e5004e0098189014a0274004819c82e711b424882270bc605cc3e1864682e711b42f1834f08c61244113808d0c5a15d42de875306da0f6c18f408d869e1bca01dc35b000e08042368189036600e401d85cb0b9213742dc852f0d1e065c3a9869b01e60e0c1158229101500ee000800700b612c41ad846d091a1074236848d092206cc0e486f50c5a001401d84dd0a9e1a3c04680f3013612e4043826d0fd1044e0d9868f01e6065c1008189045208ac236803901361b2404387af07061f5429940e3845208ac2368189036600e410085bd0ea611d413b8383080e134201dc46d0a6216f440c85250aa2023441340078002016c00384ad0bf9001e000805b000e12b401d863e810b073c386403b8962198c01d85cb0ac213dc26e854f010a0e9c325882f0c620bec0898189036600f416d82a300f6066c13983cb0e4612da042c5cf0b0617342cc85cb0ada038c2f381df083a07b4008863105f61ce43f6843907aa0e040b9817501ba12ec40d80bf0ff2021432541ed83be056e1a886f282570c0c19640e38b9e160c2e584dd0ac211b40c481b3007a0b6c0cd81ed054a113a01dc0e30076044e0fe85e6807712c4331846d00761074247403b874e192c1d583ad0962198c114848b0136072439d863105f600ea071c4b10226198a042c06506920212070c06506921d0a012c2fb07aa009407140a982b6191a01dc12b05f600f40d985810b2e10e40ba87f507ae038401d84bb0a9a02a2095c4dd0a9e021c054c2730545001e00382dd0caa) (ReplayFast.packedGroup 6 0x13c41cf87cb0b5a16342c386e1010113061138592886f10dc196412980a604a225dc2010312079a1e6c1b5037217521d8c65f079a00ec32d83f307ea16c41d883d980d206f40a843cd807618ba1cec7cb091d00ee1ec803a8687083c0b0426184860de41de83bf09521dcc0164215877a125201dc03b050619f410a822f013207ca01dc03b0cbd04a61c88324807700ec094865b0f96163c03d82270dd904a62c7839f0e8d01ee04c8687027607cc1b5839101760b1c1ce40778a6e03fa01dc65f0dde0fcc1fa80770cb6163c1cf84530b5a16942c686a70e12124437e862b0c8a17dc01d82890cee1dda03bc6ef073e163c1f983f507b601dc03d865b08a6169c2d285af0b721a9c2c1839f0cba18ac0948207809a0c9203dc3f30b1e1bbc1cf84c080ef196c260831108a6169c2d685a50b5e1b442dc85510d4e13e42c1848d09221bf40ae860b0cba18ac2fb875f0fb204a418f8325068600dc2f08077000a01ec06482610cea0f3425d820708ed04a6248848d02ba0db41c8847707a204a428344c18cb6114c2d385a50b5e16e43538583092212340ae865d0c5618e41bf850b09811bbe32f83f307ea1c143774051863e0c9402883568ddf196c2c783b188a6169438486a70b5a163431586450bee1bbc1d3828907621ddc01d8677819219da382c3f30e0a02020fbc1f703e51e2e39786448e0b09c4382476985f618923aec7cb0cbd1d2e31582990c710d8e30982990c290b761b1813b0721096e253825b05ba125a3a3c65b0e871bac2784741830a071412a47378c5618e4322872586061b0a170c2e105de11120d5c65f0c56191432c87cb03561b72365c42b09521b2a391c62b0ace1962390c1c90ec51c4e39c862a8dbf1b7c325470f8b3e11da386c1c504ad1bfe21581268cef19dc1f5429b88a616b42a8829a8def06dc2f046f38c3a000430645918c420dfc30a45858b0a19a214dc62b0f6a164414d46e983ce031c0484131887204c421944df83d6137c0f446d388d21b4a373c6170dbe1d4a372c6350d86189236fc37f0c691b5620e83a70e8d1b4e10081ea867700bc19d46cb82fe1112364c1d5034107de11f81f68d2b1a5432646c7895a0872359c7530c1506fe0df81a28d5b114c2d385b90cba1aa630587530c351a86251821c8d3700e423b46958c2e0004303468f8cae182a345c65f0b6b11b430d45b18b6a19722c7c58f0b6119ce2cf846d0c4119c6248848f083a165a2d8c5b10cd5195e000861a8c5f0fd42e845e587f21746009861a8b8715ec2dfc1bd033d16ee30b83030c2916c6232865c8b4719ac1d3864a8b2f19941d3864687db0fb43158591851219122c7c4650cbd161e1d386448b0b0e9c324401b8036007411244138442104c23f4079864a00dc03c445b87860f040164109821206ba0b0c22f03e504fe11b883280ef06e4002845b0daa01da09ec13f030d02de0b0818681630b3425680b104b6095c05b81df003e04f405781f481630b340a1801f016207ca0e3c1c70de115ee10c8217003d12060e684628823120423e841104d9083e108820f003d15d611781a68ae30d6c2bd86a0841704d4105439187220e3400f4147828e069229fc3bd077e00b21eac4970a5a06ba150c2e906d600cc351426184c214fc1ea4287850e0bcc15044e389c619ac233865689c711942358654835716342e6858f09c610741d381ab0d85159e1d386948a9b01a40d74495885212522a0c23d047600b229cc0130c0114de0a281f08a6707240d342b3858e0aca298c0db0a5905be0b7842c8a5b05b4016452785aa11ca1d9c10d076500060c580008a4b119441f451f821a004a14ec46905390006243800083ff06240ff40f588d203d2276c46909d905d62358174856b071415a451d8c7e19ac3ef864a8a37084c240451784f60c92267c1bd099d144e01b81a08627086c189450b88ee0f4409a85078182029a282c3a506e60f3a281c43b02a113f61bf874b0ec913de1f8869289b70fe426d44f387561bf2276c20108e913ae0e8819e89b70d3c26bc1e108c5134e25387b8899f08e40d344c588a61cdc1c042838426120a0e9c1d3050513061bf876487af0b0c15e83d6897b0e2423b444b870e09cc18b443d86061c4a21dc02f0345037e06f83d0886f00cc1b34333895e1bfa196c1c503510c2e2c685cd0e4d06ae225848c82d706f40d04151835605ac0d4411382a2044a102c47308ee101410284d080af161c3848435065a0ccc212830b00ad10d62c383e688470b3405d801e861b0c3425e40a78fb20f3c1e882f3014e134a210c4af030a112220ac46b075e1232204c21b016e120208bc0b701cd0416082811707d10f4e14483cb86120e8419643b3890e004a1d8c3b30df90e2e0b6849687070bc4154438186120e8419740c3894e117a060c0c1018612421bcc49d087a12621bac1c700ca1bc20b5c16b02150dc60e684a70ded0b6e25482da866f0ddc2338476864f0c141bb83188637141c07b41f7824a07da189c4af08fd03ce10380f2861f0e94235849106c2089c044c08903e50bde1c3847283ff0c140ff420b897e14dc105410f88d2043a0ffc03d03fd0b760b2818685b708e424b42d388da08ac3c842b788420eac24642b5821208d40d642a5895a117a14cc3030dc90a4e11984a70931015e1f580570ced0a0e02881a084db)))) (q (q (q (ReplayFast.packedGroup 6 0x26e0c88081073e1b1c2c7865f013613c2159c2cd0831096e0ee84b107fd064611781c90b2601d204dc5cf0b0618e432c865d06fe1c4a03ec36b05660d9a03ac645033606440ea8451013608340d0879901fa14a419584a7058e08cc12d807d00e90cae31c86c708a2026c0c881d5041a068432e858f006e0dfc397855d0d4e197c1d384f08323066c31c86c70322129c228809b046612641cf865d06fe19643a583f70d39064631c86c70b1e197c3e583a7091a172c2e485610b7219741bf869b0c161cbc0c884cc85a70c0c341416582ca172203ac07508bd04ee09d8124851707343cb427585160f9a0d5c2890b41026e32d809b01020e7c30586c704ea066c0d586170c3a18842c8862305a60d8a0d5c6c704ea066c040839f035619ac1bc846d091a172c2b6858b0a3a015438e86908357191432f81ab05a70fdc169427581020ef41df84a70472080c1c5802c82cb157c2dc855b0aca11320a0c0fb0875026e04d832a81a3111c3ba84408137108c1cf818b0336059404d86170c9a191c236841d091a17242dc81410d8e192a04dc61b0c720c0c0b2819b073e062c0c4809b0d16113c2ad85cb0ad61c941cf801309e20344319409b8316026c25684610ba1026e13a809a82cb186c1de8639073e059432286c70606077c25382750a821d8c24b83510836166c144863082cb0efc1de839f0d8e062425384010c961b7c01685dd040208ec01e875300b6125c2de80dd02ca13743dd825c880309d432e42ad89621162068c3510016100415683c701b603443c24461839a11ec1a9846088f7100436244598ee2004a165c2cb060109d6181827488470204195c63d0656187a20fc2fd0df50cae324830304ea199c20f86a10cd2161420e832a883f192418182750cce1c7c330420581ea0812204c4870ce102c6058879a87df10bc3ae420588d2081208ac1bd022902c623d80b08767062c1d9438988d61ae21c1c1890da50bfe126840880a312a402842e3837a1482142c149084509d60c4837f08d20a1201fc03f04e9041e20f810707d1038e13f83828103038c256808081c7038c01d86bb08be07342e841bb88920b8c17f40e38eaa02060e480810076117c071846306921cec0078249022b03ec2758253023d038e32e80810076117c25880c30c720dfc2cf865f0f961aa42db86a70982123a040c03b0102075406180e3037619ac2d183790ce612342e5856d0a3a015434e81150a1d06ee322803b0102038c0dd82d383aa18e406187cb0606167c1bf87270b9617242b0844f0b7211340fd870e837700ec04081d502f3030c32f411582a2092c074c0fb09d5038e01d8693010300ec0cd869d094e0204310863f0c1e026e1bc8388810300ec34e84a70392118c0cd84510b3e038c31a86df0c2e191c30386e70c9a0624100841d0b7a16dc2e083b30ac213742c586a70b0619c4169848d0242200404d827709c214ac2a3808100da07b40dd86270fee0452040c63506a6177414b803d096e0674040817901d20fba071c03b0d3a129c2cf819b01c607b422c86050c22183430183030acd116601d869d094e066c07181ed0cbe1164181859f0e451166250861481c700ec34e84a7033612f430286110baa11641bf83a701c512f601d869d094e167c0cd84bd0c2a16442dd86230c3a175c1d384b7083a19fa25ec03b0d3a129c0cd84a10bc200e42648752894308042cf86410c760e9c20e848d0b9216e434d43898cd6192c2d1838881c7038c393449b8692135a226c44d0d120682222c2cd0592112210bc03d0bc100ee01d82470076085c2f243dd84b2097c11a818686f3198c20e866a861703f40d142c783aa1d8a150c1c307f209861ee8502842f085c123803a842f00ec1fc81c3042e09260348150842f00ec1fb82170355091e253871a842f0fc401d421585121c2a0dfc30b0db900ee01d865a825303ec0df403b82521a8401d4181848e1272014c029004e10b20a5c2ed054104a6094804f029605bc216816d035e00cc396836b058e0d9a0a5c12908a6169c32e85b905d216c41ee836b06ca00c41b6847703f6069435441418dce181a094c75b007501fe0c08254809f013c32d4051885608ec24d404f809e098401d404f87e600ec10a83bd077e013c20584a10e521cac33e839302820bfc1bc8444809f00ec10a83f307720e7c1ed84bd009e114c2d287090e6d013e32e85b107720efc1de839f08a6169c2d785b90b06013c028812904920e441c687010306085c17f814b0dfe1112027c23909f20db4192831f06ae01fc03e804f04ba09640c1822489f311cc1e7802d08060bc43654379885600b210ac03b042a0de2124c0fd0722014210ac03b097a09241238215005912ee23484ba897b12a401d447989521c6a21bc0390cb910ce0ed825c82530064094438986060cae23687cf08da1ec2059c0b3016a0682136c1c50b2509a61d38626843b042c0d6420984da120a093c2090979020616c832b04d20a3a01dc65f0cb6020401d81bd0436067c1f080fd0cfa120a01dc38900761a2c04084f90dd60fec3e5839d09e2089c1cf81270806114c2d685990cb21ed42194127886e08741c9867d08f203e40c0814b065a049c015872c89f300ec34743898e3e0206040865e870f0e241c384d08103020432d43b1805e0cb2040c03b0762114c33985a50d4e) (ReplayFast.packedGroup 6 0x1ccc139826f0ada16042b7858d0a7a0e84169830502ae03bc04f84b50a02021401182f30af1021629e830506be03bc2ab401185ba091c03a865103da18b4070856b00220f4c323401180220212070c55f048e01d4328863b0cc60ddc182825280230914331824700ea194431d81ed0c5a077c09586470e220fe400880e0825719941bb8289075e04ac16981bf0ad5094e0df8318849f013c3284247869e073c23183f902e509160ef876284670d841af809f04c619e20b9c05d02a102061a4808082bf0d04240411784be095c0678116816302c4027858f0d1609140af40b1819a07c4058817283e316cc32e40b1893e146c11980b082e705cc32f41c7878212520c3c745066d05162b086390bc2193c114860a826f091c16d83630852036a096c629060a1892066c61b08de193a05dc4ab07e2102c05d845f049e11fa05dc40b07e212ac224845d08fa11fc22280bb0376007c15381450ed9022e253875080c306a436680cd057d016e2f581b70ba606c4030812d0bea04dc2f680130472016c3e885f280b708e4194805b0bfa0d943aa405b86120e84237837300b61d4c2de85b70ada14d40454137845e06c42f581b70ba61f0c2f9812d0bea071c02a84c4825b17ac0db85d30362013c00985ed045e0b1204dc44304a610fa030c5eb036e174c0d88061009e004c2f6809b0bfa026429d409b836217ac0db85d300c2013c2ff836b0f8617cc1d385f908ca1d22030c5eb06d61f0c2fa85f3074217ac1b581370b02061c2fe8061002617b4109809a80c3128c3aa806101bb0bc424b409b8bea0e842fc853b013603741e8870700620db41b785ef025a17c20c3c5bd0b020dcc23383d108ee1d4c06e81fb013617b209bc56d0f7a0e0204dc255013604dc0f8409b8136061a1b5c239045e17fc00085ec86cb0b6c21480db035103be2ad80ef07d50c3e30387ab074e013c308429987420a6217bc3f90e6100a624c849700520bc617780d885d312b43ce417f82fe1602172c1c50de10b760ef86ae85ab1d3c1e940d1875a0342168c58f09e10b1602e81a8819715b42b080d501961b9212ec6410c6e034c28240b7816e097215fc0b301cd0aee1d28632851b18642464275895a1aea126c63d06ee194a053c0a702bb12340ae8490848b0e3c03a423b8d4e14d4187422585360c5a107c22f035d081635b8012835b072411c81ac837f16e42af8467060a0cdc2398317026a02ac0d5c2c1105105360a681aa830310740df417f8a9e0a8a095c3af025503560bf80d50c6905fe06a877a82e711ac327416f864600bc0b9868c81c3038412687c2829b152c38483d2829703f400f414785aa19541b7863e81b7036c06c40e384f20aba06cc3c5009e0f1a065c0d501960c6206ac3050606190a05fc36f074202fa065c2d506de195205fc5a70b4a16bc2af87090b061ccc1e583cf04d6038a03ec21b095a11fa03dc40505ed01be0728432809f013c03a80bf00f601bc0a5841880df01ec05f806f005a01f424c8147019501f606c80d500fa1a8a0a3c4a9085903d607a8387040901ee32d86a10c8a01ec229804f0b6218e42d3855f0b72197421b869b0d521cbc0fd81bd0a2501ee05f82390d4201ea09cc0450251049609c812480df013c03a80bf00a202fc015806f0c8a009c0c0816f0a5a1532037c65b017e014435081470cb2013c22983030b4a1c242d6858d0b3202fc0a686970302106c13a86dd00de0ea426186750a8600fc21e83c902621fd205fc3bd077e02fc016414986fe169c2d285af0da2157c38485830ebe1cbc09587f9079e0f44168817e817f013c03a865b077202fc32240b584ae0974107857b029202d411240bf809e05341cf81470d4201be21b84530b4e16942d7855f0e12160c39787f902560f44037828d017e13920bfc0bf00de1d620a3c04f0c71034e3b4863a80fb01f41b54079850a051a027c04f04f605fc0698079007602341c880fd07ca0a1439e417f809e09ec11d817f0cb501f6172807c82ff034c0bf80790119043e014810e83b7076c3ca40d380f2034c34340798476196c03c8391071a113c122807902ff0e3c0bf424580f2090c16e4079809e09ec103804f04f6205c1a686a1048a182c32e861b0bc2062410081b700f10916027827b064a00c429f83bf077a091401786cf07a90a6e15f82bb079d043e06a849c81a309dc087404f8476196c02780d1071a113c1c8427185e21cd2027c0d1071e013c0bfc36d0d59013e02780d101a70e3c119807a81a30344027847881a30344027836504e20d9c0bf833d01a600b4174875a82ff0a6c027808c81a3013c1b2802b058a0232027c3ff0476013c1df83bd005a10ac254817f01a10ffe11d839f08460db41c8838d071e196c1ff84010cb61104227c57b088f03f439e44418d821aa21ffc3bd08460efc1ff442384760ee432d8423053709ac14d4423864a0ee411d831f008e0d5a20cc3b90eb5100633185a90c610ffe016824505b90e2e39c86028527011c19141d9869e076433683db08c508ee253823b077a1c6a11dc293094e00b411d84970a5a14ca1b1c239039206a2195c4a70d390a4e25383bf0ed5085e232874d091904ee09d81f883c3085c305415f895a146a04dc15f03e102060f0879680eb01d404d83b9052602020c8c2430931026e03a882f0136096c0c884f70ba1)) (q (ReplayFast.packedGroup 6 0x4ea0aac27b05560abc16f8294825f055415840f787f60e64097400387f6000c07b812f822204ba04fc09f0c8d055e36b8485072e060c08b41558aaa19d20a5c4db03ba1bd400781150f39051e0a585c2824f03ec1fd8820814300ac0e2813f02f9005e29e85b9028e11cc23b836106be101c20280a104ce0b5c00b812680a312a40e3805080471194011405180a200b2099c76f08b5047e07d84eb03a20fd407d8185023e15ec20683e5034609e4022800e813b0cfc04e412f904203e41cb41278ab20ac207bc33f04f6167207ac21f08fd03ae01086b4818f03ec07f40ad822605da048c6510f1a191a020c7170043057c32f85b908d2080423b83850b7213b4234820108ee0b0c02081330a5e062425f84ff02ae008407581e703d608ac0484021808216e4276813308d2080423b82c309b2146425f84ff0a5e062426f80910042031c0bf40418db60624100819d014616e423484ed08ee0b0c0568829040216e4234847706fe1b6c0c48201033a11a429785b909da04bc0f5829d018e11dc056876703c603dc0db804109d213ec2b880908147000436d85b908d208040c484ed08ee03cc16180f50622028c1ad837b024e1d9c0ce84bf09de01040db87a0824f028c29785b9040211a4079847709da0b0c1bd84d90a3205541ae87b08147057c0c5851f01ee07942dc8469040211dc079852f014503de000865a81eb16e400080f502be18f423481270cd205bc10084770db606241d980f703ae067207ac16f0b72057c23480f3040211dc29781e501ea19041d980a381ee028c1c1815501d60c6c28a40f78b7213b4234820108ee0b0c079852f031212fc26c84ff0a12146407b81ed02a903d60f285b909da11a41008477058603cc29786db0312049c07a84d909f61444284815503d206640da80f703db03ac37441e98b7211a410084770312075a0f2c5b908d2080423b84ed058603cc36d81890ece06740db80ad097e13bc02081d7862a156a0b7c5b908d20804000847709da0b0c07986db03120d6c19b837b049a12fc26a84ef02de1d9c0ce81b7008105be2dc8469040211dc297818902de156a0bfc813097505562348201031207a41c18155102505e61fa8185038a047a0b7c35d061a03ac1c1415f8402078c2dc8571019f013c32740018002049423482010b7216ac23b4001833619640b780cf00020fe40af862b030219120b7c0750b7211c40a3875282af0dcc265414d84ca156a092c04f0cbd046617a83a3079d03fe10d85be80e7197c07f80b10232075439d807501aa051c3d184f10b9617242b685b9024a054402a802f065e01cc325411980ea04620a2c4150c8904660f681190cbd03fe32f80ff00ea07b408cc0b10f9605142e587dd091903fe1fb827481e3090411f802c81cf01d427140cf83da033a069c1d70f2d033e37a81d503ba003407f40a7895a075410d825704be033c17f80e68107020c30d4039839200e43e58178810b075406140398f96197c20d803904720912030c061010a08dc15f40398cb20fbc02783f70cb219741fc862b08360fbc327808b0b56186c01c863904e619140fe82a1010500e61f7841b0116186c2fb862b09a617840a6864506820b1c305816f00721d4a047c04d07b60c8a039c61b016211dc0fd86c90d6500e62de854f04d617dc3da862b05461782003c64f069217841a08345069200e4047847109c6001c33285f90c760e9400280a70ac2143419381b3006e070c36481a303f603c419b85b70b821a9c2c1849107a2089c03981190405029e2c085bd0b9611dc2398135014d001e1a08345069200e4047847109c6197c17d83a50a0a001c2be408f88e2138c3168633025a18942ec808f01a616042bf85610b7208a419384770c0600dc0fa40d381a6158411483270c0600dc36481fb066e16dc29a81f681a715dc0fb408f88e2138c069862d057618cc09686250bb20c5c2ae855f0ac21a9c29a857f0b7a1d7c0ab835f079e037c23b847300f60b3c218813509a2124c27d87c5011d034e0f285db01a617c40bf825c83cb11c42718305062e15742b1855f0ac21a9c2a8857f0b7a04ac23b8473026a029c2ff81e50cc9029e06f83a5014d07de1d2835f0a0a1ce414d8263059e1eca01cc341007107d60fd86c8834b1c643f082eb027e1f0a042c21b010a067a0cbc1a301fa065c0d040ff84f60fdc1a582af05560b7c07f405380a60e5c11081f480a707dc088805304460c941f181a483ef0134192827d041107d6223839681270f94380840f0422024c0fb41b38ca2058c114860c8107193c31c85e10c1617dc0d981fe808f011c041408983f60222092c20d037a08bc37881a7006607d40b3812509cd09ce1b7829881ff09ec165830107ca007407f4259809a04a2127c61307a6185a066c24f0199094e11c870c81830eb406083d081bf0eb406f424f809e1a2a122c49f092d077e17d866280e3119403840d188ca0342087c48705a1035e06b810e837f01a437c412b825617a20b1c0110bc504ae2ec812b0fc9052601b8326827b0e942fa412b874a177a042c25f010a0962070c66b06f21bb2068c4530e92169c2d283ab0b721a9c09080d0809301240d0409f86520e841278596810b058c09e40238b4a0524353815c802301b40f6824700220d2432380b10c7618b403a865106de0a241e5856b0abe) (ReplayFast.packedGroup 6 0xd5a01fc0010c9100ee000835880730ad411a82048057090c01c81af005619ec0b3810b00720b92015c243007206bc015816703de04ea015c03905ca00ec01c824303f206bc06b803f0056042a01fc243035209441ea403b80720b940288243035e042c0b680270d0100e612180a3048600e40b4868100d2009a01cc033027500d60f8804f0b1d00560218034800f000432d4005869a0552000c001000e00e4002816f0682023a002c007000203bc0cd803f00760184042807d0cba01d40028014810b01f4000800703aa197c25386bd0c8901f601f829700020ca40b7807d0cbe049432784a706121b0c2b784cf04721634080873f07d901f60008007009a00fc03a803b000a0a2400080070652066c030865d02de060402b854b053e09ac0ea818b06160c941b6839101be024201cc001000e075435f816f010a197c0cd80b10072172c2784039807e01f40cd8039024501f6000800704ea19740ea86bf02de021432f803b007e01d4002819b002b02c4065861b0c8e107417d848d0236172c2e685cf0a9e16642c18287010e005203ac07500c301f40304075833600fc03a865f02c601f432e8181014a177203ec247000d00ee000800700760764003800100fa174a052c00701de000203ac03f0336058c000800703aa013c32784a7058e040c35e88310cba05bc1b982d48077001c00081d500ea029401d804f0c9e129c18486bd0be500ee01f80a5033617e417d806d0162197c01d841d091a03142e585cd0b9e162c2cc858307d2018421c81310cba053c00a40a5800201f4003407580ea000400380ef000e00042f9807d87f2052a01dc39f0cbe000400381d5019605bc1a086bf0076034c09e40758002075401f8329051201f432f8075044e06a402a83310ada172c0b780a480c3018400040a58cbe066c05884f080fb0ca40cd8001007e013c32784a7020619740b7837305ee0b542fc4075807e02c410a40078002075431c80070cba09d410d819f07c201f2000c0a50002096c02780dc80030294363865d009e197c05880cb0c3601d4278860b0002172203ac0a500ea032c1cf816f00760542052c0bb0c72039c32f84a70172193c32e8373018605bc01f80e70cbe032c30d813701aa0bec16a80a481cf039c174848701b9039e06184870196186c32e82ad0c9e0dcc1d2803f0196186c06a82fb03020296052860681ab00fc065861b0c1a191c01080d481870d0407380cb0186186a073c3410e41030e14580128177001c32e8103000e197425680cb02ee186a01fc0cb0c36039c0618625000e197408a803f05d2004a01fc0e701861894003865d0436075405d862d022a197c363864f05760dbc09680b10196107414685cb0b9217342e785610a7a16642c18317089a0d7c08c814d0572154c01f411581ce030c31280070cba040e25680b88187039c1fb869f018503be1a081d5011e1afa073c1c90dea18aa06fc56d00e1037606585d081ab15ac1e940cb83921bc42ba822f0066057a061c65d000e18e2060c04500ba070409440ab852200b2004c2f900110146254813309521dac02840a9837a069a008c3fb0021028e01981f8811b028c35a408b80620582044c0af0e81011e1a6804681070e7c3d18391011902062d78583002e2004116407188ca16042de85cb0ebe0f3c239847700e20af4105407b869a0482039c0dd0e35005e2d785830b4a1a9c060401181f22082003c007062201cc03d801101060d4a008c01100f60d44315401180e605bc003804f0c9e0044040837f030e1ce2008c07b06a201cc0b78007009e193c233830506fe0c44238808900221ce42c0857f0b16032c2dc8527002e04d407780a8811310bc04040838392030c1fe817c8103073c00884a50ff501ee390800680e7001c0fe800706e20c44003804f0656022c1508082800f066c238831101ce0dfc003816f00ea193c06a807b0102172403985b90a7a11dc04483608103001c0b783110cbe11c407384f080f7197c238831101ce001c1138409045e01ce2e485b900e60dfc35440738622001c03a80d50cbe070c0c5816f08e2039c0554007862201cc00381150f39001e03a81c3000e0984381407380e616dc35385bd0ac2197c238831101ce01d432781b3074a1712039c0810cbe0dfc238831101ce11dc3b2813500e60c4403a864f0cbe01ec06f862c8103197c238831101ce0dfc0e6877f02561d9423b8135010201d432783a501be18b430185d9083a19fc11440df8cbe0c4403a864f074a11c4073837f0c12058c0d9855d0abe1584353857f020613cc0ae80df04ed04ae04085c10b0616f42b0865f062201d432781b302560e94114838a81570dfc238810f02ca182a045c08b094e07240c885750de20bbc29840a9860a157c2dc844b062e11dc13780ab0cf101ee1d2837708ce0c1420e8609091a17bc2e585c90b9a15842c585b90a7a166418b8319015201ec043823282a3072435f4129825205420bec239094e00a20bbc79d002505be32283a70742033c32f406f847a01ba090c27b0525047627a84e0808f002c0e5805d008d01860e18061054904560ea873b07f2126c00781148237046c2ca812080ef15cc03b40b9817608e43aa8699048a00a422d833502da06b2013c02b004e0362053c0b904460682030c0bb038603fc25680a7023a01820afc1f902ce))) (q (q (ReplayFast.packedGroup 6 0xc431c8457085e13f400b860b085e169c2dc808506fe01f409a80230abe06ac18e81e106ea191200bc4570b4e16e41bf807d09fa04d42d286a70b5e160c05c80170abe16b42c684c7002617b4300808510520b041eb831d007a065408287588063001c018865e80c7028c01086148063003c31c803108ae00a402bc0230c8900c6018800f0c72115c01485a70b720dfc03e81fb045e0dd403140458c2a01e4011861680630114305400f800e197c007803100d2115c2d285f70c5619141448037074e015c02c4069801e004c30d83f304f608bc03b80928063197c00780130052186c22b80310087169435383a506e60e240728080806308bc047806900e6026410787810059003e3058029030a0fd40758035045e1df4007827b08ae024c07c80830062197a007c05d0efa08bc007804302f20f7c1d8832280bb08bc02e832c8063169435380ab01ca0204033836d0132035a013c0310b4d009601380248023009c00840038006031202fc00300bd005e01380168103009c040404f8006013a077c00303bd039e01387c881cb009c0ae40df804e1d2205ac00301690376013839c81b7009c27840cd8006168a064c0270db1031e01384088037000c00d40c3804e0ada05dc02701e502e60138800815f009c35540ad804e1232055c027092101860018060814f000c30740a58006179a051c0030c7d02860018662812f000c3354091800618c2044c0030c95021e013847480ff000c2fe407980061882033c3a5004e16bc2c185a50d4e169c2dc878306e6100c03c40638112058202dc02706fe063c0c686e30ec1014e0118452808b00d40144037804e0ed438a80c90eed00d635a80318042186a014c0030cb9009e01a80038006009c0de8029095e03741998313014e0b340614029843612bc0e985c702ad009e3058003095e102c3c48027005208e403340298cae197a013c00308160fd421084af030a009c20f80f48007000c0034027895e102c0dd82c902b5000e0018027094608e401440278006128c3aa83c1078601a402d40038cbe000c013804505c5009e32c86eb0122009c04b80030f960334246839f074e054c32240278122009c00980970c35009e048810d0f96025c066848d091e114c2d6859901c9007e1b780de8007196400f80c705c603fc0de803101fa000c0438249017602e417380db004e04fc10e40038006007c171803700c618e200fc01f0146007c3478003003e000422b85a50426039c31c401f8006007c14b80530c16033430d8189004a18e200fc0910f96043422985ad0b4a1664353801f019a0e7407285c480a70714109822f0a7602bc050807f0f0d000e02980030122028e04b868e80071bac0014097813214ea001c091000602940e280a3015a164c0214091874a11ac3a1404b80ca024402582b5015502461a3866e803f0714109822f0a7602bc04b825500fe007c0b88091050100be17d802e81cf0c141b7823a81cb1ed40174001879a000206fc453074a0c1423585a70b4a16bc00b855f0a7a1a9c2c180df062e0d7c0ae817504c604ba06fc37d044903762088413010d034e1e9864c815b0c8406f80dd063d029611380a50b6a0e72052c0a3050603c411880a500860c8401880b905ce02ea052c0a3005a02e404b811080970394025409d8b321a9c0174079891a09c41e74063860a114c1b786b08097018c1a381da805f0eb41d58489091610e409881130ef202b2012c41d08a61a943e487490b5a0c1c18182d9075a16340694011804a06dc2f486d50bc5000e00180f70a2e012c017811108fa120c125832c8007000c03c809d0022145c32f8031005e0294003865f0f9600d422b85a50d4e13c41cf81450171029601a81b1000e114c2d281a90d4e089c1ce401180f20274001800504f6001c052801108a6197c2d286a70106043a052c36d000e018420182b3050a050c05284570362045a052c65f0b4e16942dc86a70eca168c087407984f6049c026832500f20aca04ec007013a182c32e802b011b1964046861a813b000c0028007007f1bdc3054025807e06dc2ee400587f6002c0024003800609ec012836d013a0134018833f06760a440178339073e029407380ef067e0274017833908b60cec1488541021103be1f7866481cf000c04e804d067e09ec19d827f004a0db4017865d07ce16242dc82e50d51029601a87cb091a17242dc865d042e1aa40fd80f103e501ce04c80b880cf12a402880730ede042c03381ae810f02940434071874a01c204dc259001a06f4026826102d6065c04d804305520bb414a40e385fa038a070c1bd0b8e051c13e8206811f02c404c8342810f024400f402d811e021c01640df806202ea06ec417006202e206bc13b004e02e206ac3810bb9034e14785450a9212e408384c281970fec1f240c5836e186c01085e6815b02b40bd404f806a013a011c3a70045030e1ad839a81770da432740b986ce193a04cc0990c9d025604a864e81630e3432740a5872a193a04bc0970c9d028e1c7864e81230e4c327408f8776193a043c3b70c9d021623880350f2501f6238803508ed013e070804e80e708e4039405b8a820f52000c05b0001016622982890b4a1c2421a8059084a109c08e405f806a198c3a4804e802b017c00a4001800217ea03ac00106a9018600084b2809f000433340438002) (ReplayFast.packedGroup 5 0x4600883d90001004612c8000801f00040de85c7028e002e05880e0801305240b5400586e601c2001c18b0003001c01480050012182c001802b001e000404640038012002c30580050056000a005c0090c16033c1b984570b4e16e403e81fb00160b9401986848017003c04640098c16002c00880050026197c0008455083a02bc2d680c90b1a0eb41d580088023003c32c400b801e197c002800b002206dc2f1877d01a2186a005c65f0016005400784570b4a1a9c06380eb08ae169435380c30b5a163420e80df075a0026004822c802b197c00580af044e09b2005c005001e178c3ab80eb0b4a1874353877d002900160028028801305641f44005801200ac002860b017a00d2004c005001e004c32f8009017a1834300837500490026007865f00160dd4004830f01be1832004c37508ae169c2dc808500da001400f80bb08ae169435385af0b0616b42c68599083a037c2918009075a17cc0768524803f003c22b85a50d4e005604f80da8017003c32f80050de610740578523044e1f4434a4005802a033c305801f0056001403c808903120c240734005800a00f4229400587f6002c00284530b4e00c401080bf0c2d007e11c826c802b003c32f801f002a18340118025861e037a011c00f0c1a0dd40688600802b007c0138375002a003c32f810d0046006e22987cb0035008e14b80050c72114c02d800f00460094323401f801e197c086801f0122012c066805e803f003c050865f08a603bc027805f0b5a02742d24015801e197c3e5801506ea00a42918644802b0054014401b8b4a1a9c06385ad0b3202b404f802f04d10056086800f002a11542d385ad0b4a00842cc86a70c3a184c057802f01bd0056023804b006e115a007c007002a003c11c84a90056182c0d881b7017a0614129801b016a17840c284a900a211e403782e101b10056003800f002a00b401f8607061e18440368039003e180a01cc61100f6181c05380530c0900b6016803f001d00b600780bd036e0054016863900521c5c1bf855f0b7201f40c9878a806f169c0108044805b017403d802d012e0104311402d805a009e0138452805b03340448091003f00dc02c4015800e182c007801500021df4001800e802b003c03283750072007c30880a70a720fd40c2801500ce114a00fc00f06ea019401c8057017a00540168097003e028a016c0410c46010c2294015830a0fd4032802d067a09b409f82ed05be110c38080950029000e001871680af003c0d881a480730ad401c80bd0c01003e0038029001e182c0158034807b169c2d280210e12093a018c0630c09005e02b8638801f001c32f8029001e)) (q (ReplayFast.packedGroup 4 0x240d881410df1000e2298009036200340088003000a0924009800f0b4a0114353801c8007114c00080090022001400781b10b8e051c009800300150046006865f021a005c00d800101f6006400b800d00c2197c00481b1002200ec22980150876169411383390d4e0e7c05540178002003432f8009036203a407d81fb0af610ec13c81a9003e089c20180dd0b9216e4043804e802701fc0dc80a4801b0034014400f8bfe06e42f4400d8042003c009800d08a61694384801701a618ca00bc00308a5003e00481b10026003c2ff81b902e617a2007c021001e005c2294021802600240d882488027047c0004009805211542d385b9002600842d287090011008622a85a70b72004c067857103f60004026816a8013157c00080cf0df206fc02a80010ae20e040fd80090c69006609c8000801b006400640138052004c32f401f800203ec065401d81b6034404f400b80160002009c01308ae000e3688002803300040de85c7028e09f4380800505fa026a009c013001e005c22a400d87e6001403a800d01c600040de857b0092051a00ac001037a00640a3801d01521f4435b806b08760afc07d80b6802711542d286a70026005200cc001037a006410c80b301d20f7200ac001037a130406e400581820002001c0030009004e000811f07b1) (ReplayFast.packedGroup 1 0xe000c002808b02d60002002c20d0001000e0008003037e15a400080090016001400186f900aa033c1c080d5037217ca005c0010006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438883 : (runProg 6 (evenMask 217) (s2438883,get4 s2438883 0) p2438883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  intro h44 h48 h52 h53 h58 h59 h64 h91 h96 h112 h113 h114 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u32 := (R u96 Z1587 96)
  have u49 := (R u113 Z2488 113)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u115 := (R u121 (R u114 (R u113 Z2516 113) 114) 121)
  have u117 := (R u121 (R u114 (R u113 Z2519 113) 114) 121)
  have u97 := (R u121 (R u114 (R u113 Z2522 113) 114) 121)
  have u81 := (R u121 (R u114 (R u113 Z2523 113) 114) 121)
  have u2 := (R (R Z3929 u53 53) u117 117)
  have u66 := (R (R Z3930 u53 53) u117 117)
  have u3 := (R (R Z3969 u53 53) u117 117)
  have u67 := (R (R Z3970 u53 53) u117 117)
  have u8 := (R (R Z4005 u53 53) u117 117)
  have u72 := (R (R Z4006 u53 53) u117 117)
  have u51 := (R (R (R Z4153 u53 53) u115 115) u117 117)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z368 73)
  have good : Claims4 f s2438883 := ⟨⟨⟨⟨⟨(R u1 Z17 1),Z1488,Z2693,Z4049⟩,⟨Z574,Z1747,(R (R Z3207 u122 122) u125 125),Z574⟩,⟨Z898,(R (R Z2061 u72 72) u112 112),Z3469,Z898⟩,⟨(R u96 Z1200 96),(R u48 Z2342 48),Z3760,(R u96 Z1200 96)⟩⟩,⟨⟨(R u7 Z295 7),Z1525,Z2814,Z4088⟩,⟨(R u6 Z641 6),(R (R Z1824 u44 44) u52 52),Z3292,(R u6 Z641 6)⟩,⟨Z1009,(R (R Z2166 u105 105) u122 122),Z3564,Z1009⟩,⟨(R (R Z1318 u89 89) u122 122),(R u48 Z2383 48),Z3837,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R (R Z443 u2 2) u9 9),(R u91 Z1572 91),Z2907,Z4122⟩,⟨(R u7 Z694 7),(R u6 Z1924 6),Z3324,(R u7 Z694 7)⟩,⟨(R u70 Z1097 70),Z2252,Z3635,(R u70 Z1097 70)⟩,⟨(R u91 Z1404 91),Z2425,Z3878,(R u91 Z1404 91)⟩⟩,⟨⟨(R u91 Z506 91),(R u1 Z1644 1),(R (R Z3101 u122 122) u123 123),Z4162⟩,⟨(R u48 Z752 48),(R u71 Z1993 71),Z3385,(R u48 Z752 48)⟩,⟨(R u71 Z1142 71),Z2299,Z3710,(R u71 Z1142 71)⟩,⟨Z1421,(R u114 Z2580 114),(R (R Z4027 u53 53) u117 117),Z1421⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1500,(R (R Z2776 u50 50) u53 53),Z4054⟩,⟨Z580,(R u51 Z1754 51),Z3227,Z580⟩,⟨(R u91 Z929 91),(R u57 Z2076 57),Z3495,(R u91 Z929 91)⟩,⟨(R u57 Z1223 57),Z2348,Z3786,(R u57 Z1223 57)⟩⟩,⟨⟨(R u71 Z312 71),Z1549,Z2840,Z4104⟩,⟨(R u6 Z648 6),Z1848,(R u96 Z3299 96),(R u6 Z648 6)⟩,⟨Z1057,Z2170,Z3570,Z1057⟩,⟨(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u48 Z2389 48),Z3860,(R (R u91 (R Z1371 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u73 Z453 73),(R u91 Z1579 91),Z2911,Z4129⟩,⟨(R u7 Z703 7),(R u70 Z1946 70),Z3337,(R u7 Z703 7)⟩,⟨(R u70 Z1103 70),Z2259,Z3651,(R u70 Z1103 70)⟩,⟨(R u96 (R u91 Z1408 91) 96),(R u48 Z2437 48),Z3882,(R u96 (R u91 Z1408 91) 96)⟩⟩,⟨⟨(R u91 (R u73 Z516 73) 91),(R u1 Z1655 1),(R u57 Z3112 57),Z4166⟩,⟨(R u1 Z795 1),(R u71 Z2000 71),Z3412,(R u1 Z795 1)⟩,⟨(R u71 Z1152 71),(R (R Z2327 u105 105) u125 125),Z3716,(R u71 Z1152 71)⟩,⟨Z1451,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z4031,Z1451⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u96 Z1510 96),Z2793,Z4062⟩,⟨(R (R Z602 u5 5) u9 9),Z1777,(R (R Z3234 u59 59) u64 64),(R (R Z602 u5 5) u9 9)⟩,⟨Z962,Z2117,Z3517,Z962⟩,⟨Z1275,Z2362,Z3816,Z1275⟩⟩,⟨⟨(R u73 (R u65 Z399 65) 73),(R u96 Z1562 96),Z2862,Z4111⟩,⟨(R u70 Z668 70),(R (R Z1875 u5 5) u53 53),(R u96 Z3308 96),(R u70 Z668 70)⟩,⟨(R u6 Z1073 6),(R (R Z2194 u44 44) u59 59),Z3593,(R u6 Z1073 6)⟩,⟨Z1375,Z2396,Z3864,Z1375⟩⟩,⟨⟨Z463,(R u96 Z1626 96),Z3052,Z4136⟩,⟨(R u71 Z721 71),(R u7 Z1965 7),Z3372,(R u71 Z721 71)⟩,⟨(R u7 Z1118 7),Z2269,Z3656,(R u7 Z1118 7)⟩,⟨(R u96 Z1412 96),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3886,(R u96 Z1412 96)⟩⟩,⟨⟨Z533,Z1698,Z3158,Z533⟩,⟨Z845,Z2011,Z3422,Z845⟩,⟨Z1163,(R u48 Z2331 48),Z3722,Z1163⟩,⟨(R (R Z1476 u89 89) u125 125),(R u114 Z2684 114),Z4037,(R (R Z1476 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u96 Z1519 96),(R Z2803 u117 117),Z4081⟩,⟨(R u73 Z625 73),Z1812,(R (R Z3260 u123 123) u125 125),(R u73 Z625 73)⟩,⟨(R Z975 u52 52),(R (R Z2140 u44 44) u58 58),Z3524,(R Z975 u52 52)⟩,⟨(R Z1292 u58 58),Z2374,Z3829,(R Z1292 u58 58)⟩⟩,⟨⟨Z433,(R u96 (R u91 Z1567 91) 96),(R (R Z2884 u52 52) u64 64),(R (R Z4118 u53 53) u117 117)⟩,⟨(R u70 Z677 70),(R u6 Z1912 6),Z3319,(R u70 Z677 70)⟩,⟨(R u70 Z1089 70),(R (R Z2219 u105 105) u123 123),Z3610,(R u70 Z1089 70)⟩,⟨Z1395,Z2420,Z3874,Z1395⟩⟩,⟨⟨(R (R (R Z495 u3 3) u9 9) u27 27),(R u96 Z1636 96),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R Z4158 u53 53) u117 117)⟩,⟨(R u71 Z729 71),(R u7 Z1976 7),Z3378,(R u71 Z729 71)⟩,⟨(R u7 Z1127 7),(R Z2275 u112 112),Z3670,(R u7 Z1127 7)⟩,⟨Z1417,(R u114 (R u113 Z2568 113) 114),Z4020,Z1417⟩⟩,⟨⟨(R Z552 u44 44),(R u114 Z1731 114),Z3200,(R Z552 u44 44)⟩,⟨(R u114 Z884 114),(R u48 Z2025 48),Z3437,(R u114 Z884 114)⟩,⟨(R (R Z1187 u8 8) u32 32),Z2337,Z3749,(R (R Z1187 u8 8) u32 32)⟩,⟨(R (R Z1480 u89 89) u125 125),(R u114 Z2688 114),Z4044,(R (R Z1480 u89 89) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z1490,Z2753,Z4051⟩,⟨Z577,Z1748,(R (R Z3209 u122 122) u125 125),Z577⟩,⟨(R u51 Z902 51),(R u57 Z2067 57),Z3470,(R u51 Z902 51)⟩,⟨(R u96 Z1204 96),(R u48 Z2343 48),Z3762,(R u96 Z1204 96)⟩⟩,⟨⟨(R u7 Z296 7),Z1526,Z2815,Z4089⟩,⟨(R u6 Z642 6),(R (R Z1825 u44 44) u52 52),(R u96 Z3294 96),(R u6 Z642 6)⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R Z2167 u105 105) u122 122),Z3566,(R (R Z1027 u5 5) u53 53)⟩,⟨(R (R Z1319 u89 89) u122 122),(R u48 Z2384 48),Z3854,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u73 Z448 73),(R u91 Z1573 91),Z2908,Z4123⟩,⟨(R u7 Z695 7),(R u6 Z1925 6),Z3328,(R u7 Z695 7)⟩,⟨(R u70 Z1099 70),Z2253,Z3641,(R u70 Z1099 70)⟩,⟨(R u91 Z1405 91),Z2427,Z3879,(R u91 Z1405 91)⟩⟩,⟨⟨Z507,(R u1 Z1647 1),(R (R Z3102 u122 122) u123 123),Z4163⟩,⟨(R (R Z760 u8 8) u32 32),(R u71 Z1994 71),Z3386,(R (R Z760 u8 8) u32 32)⟩,⟨(R u71 Z1144 71),Z2306,Z3712,(R u71 Z1144 71)⟩,⟨Z1428,(R u114 Z2586 114),Z4028,Z1428⟩⟩⟩,⟨⟨⟨Z187,(R Z1502 u32 32),(R u114 Z2790 114),(R (R Z4058 u53 53) u117 117)⟩,⟨Z590,(R u51 Z1760 51),Z3231,Z590⟩,⟨(R (R (R Z947 u67 67) u81 81) u115 115),(R u57 Z2078 57),Z3509,(R (R (R Z947 u67 67) u81 81) u115 115)⟩,⟨Z1269,Z2354,Z3787,Z1269⟩⟩,⟨⟨(R u71 Z313 71),Z1550,Z2841,(R (R Z4108 u53 53) u117 117)⟩,⟨(R u6 Z650 6),Z1849,Z3301,(R u6 Z650 6)⟩,⟨(R u6 Z1063 6),Z2181,Z3581,(R u6 Z1063 6)⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u48 Z2390 48),Z3861,(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u73 Z454 73),(R u96 Z1617 96),(R u57 Z2924 57),Z4130⟩,⟨(R u71 Z714 71),(R u70 Z1947 70),Z3339,(R u71 Z714 71)⟩,⟨Z1105,Z2263,Z3652,Z1105⟩,⟨(R u91 Z1409 91),(R u48 Z2439 48),Z3883,(R u91 Z1409 91)⟩⟩,⟨⟨(R u91 Z519 91),Z1693,(R u57 Z3117 57),Z4167⟩,⟨(R u1 Z798 1),(R u71 Z2002 71),Z3413,(R u1 Z798 1)⟩,⟨(R u71 Z1153 71),(R (R Z2328 u105 105) u125 125),Z3718,(R u71 Z1153 71)⟩,⟨Z1453,(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z4032,Z1453⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u96 Z1511 96),Z2794,Z4078⟩,⟨(R u73 Z612 73),(R (R (R Z1795 u67 67) u97 97) u115 115),(R (R Z3236 u59 59) u64 64),(R u73 Z612 73)⟩,⟨Z965,Z2122,Z3519,Z965⟩,⟨Z1281,Z2363,Z3823,Z1281⟩⟩,⟨⟨(R u73 (R u65 Z405 65) 73),(R u96 Z1564 96),(R (R Z2880 u52 52) u64 64),Z4112⟩,⟨(R u70 Z670 70),(R (R (R Z1901 u69 69) u97 97) u117 117),(R Z3311 u112 112),(R u70 Z670 70)⟩,⟨(R u6 Z1076 6),(R (R Z2195 u44 44) u59 59),Z3595,(R u6 Z1076 6)⟩,⟨Z1389,Z2399,Z3866,Z1389⟩⟩,⟨⟨Z466,(R u96 Z1628 96),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4137⟩,⟨(R u71 Z723 71),(R u7 Z1967 7),Z3373,(R u71 Z723 71)⟩,⟨(R u7 Z1120 7),(R Z2271 u112 112),Z3661,(R u7 Z1120 7)⟩,⟨(R u96 Z1413 96),(R (R u48 Z2459 48) u64 64),Z4015,(R u96 Z1413 96)⟩⟩,⟨⟨Z539,Z1704,(R (R Z3179 u58 58) u64 64),Z539⟩,⟨Z847,(R u48 Z2016 48),Z3424,Z847⟩,⟨Z1170,(R u48 Z2332 48),Z3733,Z1170⟩,⟨(R (R Z1477 u89 89) u125 125),(R u114 Z2685 114),Z4038,(R (R Z1477 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u96 Z1520 96),Z2806,(R (R Z4085 u53 53) u117 117)⟩,⟨Z633,(R (R Z1820 u44 44) u52 52),(R Z3261 u125 125),Z633⟩,⟨(R Z977 u52 52),(R (R Z2141 u44 44) u58 58),Z3545,(R Z977 u52 52)⟩,⟨(R Z1293 u58 58),(R Z2377 u112 112),Z3830,(R Z1293 u58 58)⟩⟩,⟨⟨Z434,(R u96 Z1569 96),(R (R Z2885 u52 52) u64 64),Z4119⟩,⟨(R u70 Z679 70),(R u6 Z1918 6),Z3320,(R u70 Z679 70)⟩,⟨(R u70 Z1091 70),(R (R Z2220 u105 105) u123 123),Z3613,(R u70 Z1091 70)⟩,⟨(R (R Z1400 u27 27) u32 32),Z2421,Z3875,(R (R Z1400 u27 27) u32 32)⟩⟩,⟨⟨(R (R (R Z500 u3 3) u9 9) u27 27),(R u96 Z1637 96),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R (R Z4159 u53 53) u117 117)⟩,⟨(R u71 Z730 71),(R u7 Z1977 7),Z3380,(R u71 Z730 71)⟩,⟨(R u7 Z1129 7),Z2276,Z3699,(R u7 Z1129 7)⟩,⟨(R u96 Z1418 96),(R u114 (R u113 Z2570 113) 114),Z4021,(R u96 Z1418 96)⟩⟩,⟨⟨(R Z553 u44 44),(R u114 Z1733 114),Z3204,(R Z553 u44 44)⟩,⟨(R u114 Z886 114),(R u48 Z2028 48),Z3441,(R u114 Z886 114)⟩,⟨(R (R Z1189 u8 8) u32 32),Z2339,Z3756,(R (R Z1189 u8 8) u32 32)⟩,⟨Z1481,(R u114 Z2689 114),Z4045,Z1481⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z1491,Z2767,Z4052⟩,⟨Z578,Z1751,(R Z3210 u122 122),Z578⟩,⟨(R u51 Z905 51),(R u57 Z2070 57),Z3472,(R u51 Z905 51)⟩,⟨(R u96 Z1207 96),(R u48 Z2345 48),Z3763,(R u96 Z1207 96)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1532,(R u51 Z2823 51),Z4102⟩,⟨(R u6 Z644 6),Z1828,Z3295,(R u6 Z644 6)⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),(R (R Z2168 u105 105) u122 122),Z3568,(R (R (R Z1053 u69 69) u81 81) u117 117)⟩,⟨(R (R Z1320 u89 89) u122 122),(R u48 Z2385 48),Z3858,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u73 Z450 73),Z1575,Z2909,(R (R Z4127 u53 53) u117 117)⟩,⟨(R u7 Z697 7),(R u70 Z1938 70),Z3333,(R u7 Z697 7)⟩,⟨(R u70 Z1100 70),Z2257,Z3644,(R u70 Z1100 70)⟩,⟨(R u96 (R u91 Z1406 91) 96),(R Z2430 u112 112),Z3880,(R u96 (R u91 Z1406 91) 96)⟩⟩,⟨⟨(R u91 Z510 91),(R u1 Z1649 1),(R u57 Z3106 57),Z4164⟩,⟨(R u96 Z771 96),(R u71 Z1997 71),Z3388,(R u96 Z771 96)⟩,⟨(R u71 Z1146 71),(R (R Z2323 u105 105) u125 125),Z3713,(R u71 Z1146 71)⟩,⟨Z1431,(R (R u114 Z2593 114) u122 122),Z4029,Z1431⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u96 Z1508 96),(R u114 Z2791 114),Z4059⟩,⟨Z596,(R u51 Z1763 51),(R (R Z3232 u59 59) u64 64),Z596⟩,⟨Z951,(R u57 Z2081 57),Z3510,Z951⟩,⟨Z1270,Z2360,Z3789,Z1270⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1555 u27 27) u32 32),(R (R Z2855 u115 115) u117 117),Z4109⟩,⟨(R u6 Z651 6),Z1850,(R u96 Z3303 96),(R u6 Z651 6)⟩,⟨(R u6 Z1065 6),(R (R Z2191 u44 44) u59 59),Z3589,(R u6 Z1065 6)⟩,⟨(R (R u91 Z1373 91) u123 123),(R u48 Z2392 48),Z3862,(R (R u91 Z1373 91) u123 123)⟩⟩,⟨⟨(R u73 Z457 73),(R u96 Z1623 96),(R u57 Z2928 57),Z4131⟩,⟨(R u71 Z717 71),(R u70 Z1951 70),Z3341,(R u71 Z717 71)⟩,⟨Z1110,Z2264,Z3653,Z1110⟩,⟨(R u91 Z1410 91),(R u48 Z2450 48),Z3884,(R u91 Z1410 91)⟩⟩,⟨⟨Z527,Z1694,(R u57 Z3118 57),Z527⟩,⟨(R u1 Z804 1),(R u71 Z2003 71),Z3415,(R u1 Z804 1)⟩,⟨(R u71 Z1155 71),Z2329,Z3719,(R u71 Z1155 71)⟩,⟨Z1454,(R (R (R u51 Z2619 51) u52 52) u59 59),Z4034,Z1454⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z1516,(R u114 Z2796 114),Z4079⟩,⟨(R u73 Z613 73),(R (R (R Z1798 u67 67) u97 97) u115 115),(R (R Z3258 u123 123) u125 125),(R u73 Z613 73)⟩,⟨Z972,Z2124,Z3521,Z972⟩,⟨Z1286,Z2365,Z3826,Z1286⟩⟩,⟨⟨(R (R (R u73 Z417 73) u89 89) u105 105),(R u96 (R u91 Z1565 91) 96),(R (R Z2881 u52 52) u64 64),Z4113⟩,⟨(R u70 Z673 70),Z1905,Z3317,(R u70 Z673 70)⟩,⟨(R u6 Z1077 6),Z2203,Z3596,(R u6 Z1077 6)⟩,⟨Z1390,Z2401,Z3868,Z1390⟩⟩,⟨⟨Z474,(R u96 Z1634 96),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4138⟩,⟨(R u71 Z726 71),(R u7 Z1968 7),Z3375,(R u71 Z726 71)⟩,⟨(R u7 Z1124 7),(R Z2272 u112 112),Z3663,(R u7 Z1124 7)⟩,⟨(R u96 Z1414 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z4016,(R u96 Z1414 96)⟩⟩,⟨⟨(R Z549 u44 44),(R (R Z1716 u2 2) u50 50),(R (R Z3180 u58 58) u64 64),(R Z549 u44 44)⟩,⟨Z856,(R u48 Z2019 48),Z3425,Z856⟩,⟨Z1176,(R u48 Z2333 48),Z3735,Z1176⟩,⟨(R Z1478 u125 125),(R u114 Z2686 114),Z4039,(R Z1478 u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u96 Z1522 96),(R u51 Z2811 51),Z4086⟩,⟨(R u6 Z635 6),(R Z1821 u44 44),(R (R Z3263 u123 123) u125 125),(R u6 Z635 6)⟩,⟨Z990,(R (R Z2143 u44 44) u58 58),Z3550,Z990⟩,⟨(R Z1294 u58 58),(R Z2381 u112 112),Z3833,(R Z1294 u58 58)⟩⟩,⟨⟨Z437,(R u96 Z1570 96),Z2890,Z4120⟩,⟨(R u7 Z688 7),(R u6 Z1921 6),Z3321,(R u7 Z688 7)⟩,⟨(R u70 Z1093 70),(R (R Z2222 u105 105) u123 123),Z3620,(R u70 Z1093 70)⟩,⟨(R u96 (R u91 Z1402 91) 96),Z2422,Z3876,(R u96 (R u91 Z1402 91) 96)⟩⟩,⟨⟨(R u91 (R u73 Z503 73) 91),(R u96 Z1638 96),(R (R Z3099 u122 122) u123 123),(R (R Z4160 u53 53) u117 117)⟩,⟨Z739,(R u7 Z1978 7),Z3382,Z739⟩,⟨(R u7 Z1130 7),Z2283,Z3707,(R u7 Z1130 7)⟩,⟨(R u96 Z1419 96),(R u114 (R u113 Z2571 113) 114),Z4022,(R u96 Z1419 96)⟩⟩,⟨⟨Z566,(R u114 Z1736 114),(R (R Z3205 u122 122) u125 125),Z566⟩,⟨(R u114 Z889 114),Z2049,Z3443,(R u114 Z889 114)⟩,⟨(R u96 Z1194 96),(R u48 Z2340 48),Z3758,(R u96 Z1194 96)⟩,⟨Z1486,Z2690,Z4046,Z1486⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1499,Z2768,Z4053⟩,⟨Z579,(R u51 Z1752 51),Z3211,Z579⟩,⟨(R u51 Z911 51),(R u57 Z2072 57),Z3491,(R u51 Z911 51)⟩,⟨(R Z1212 u72 72),Z2346,Z3784,(R Z1212 u72 72)⟩⟩,⟨⟨(R u71 Z311 71),Z1534,(R u51 Z2824 51),Z4103⟩,⟨(R u6 Z647 6),Z1836,(R u96 Z3297 96),(R u6 Z647 6)⟩,⟨(R (R (R Z1056 u69 69) u81 81) u117 117),(R Z2169 u122 122),Z3569,(R (R (R Z1056 u69 69) u81 81) u117 117)⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u48 Z2388 48),Z3859,(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u73 Z451 73),(R u91 Z1578 91),Z2910,Z4128⟩,⟨(R u7 Z700 7),(R u70 Z1940 70),Z3335,(R u7 Z700 7)⟩,⟨(R u70 Z1102 70),Z2258,Z3645,(R u70 Z1102 70)⟩,⟨(R u96 (R u91 Z1407 91) 96),(R Z2433 u112 112),Z3881,(R u96 (R u91 Z1407 91) 96)⟩⟩,⟨⟨(R u91 (R u73 Z512 73) 91),(R u1 Z1653 1),(R u57 Z3111 57),Z4165⟩,⟨(R (R Z787 u72 72) u112 112),(R u71 Z1999 71),Z3390,(R (R Z787 u72 72) u112 112)⟩,⟨(R u71 Z1148 71),(R (R Z2325 u105 105) u125 125),Z3715,(R u71 Z1148 71)⟩,⟨Z1450,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z4030,Z1450⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u96 Z1509 96),(R u114 Z2792 114),Z4061⟩,⟨(R (R Z601 u5 5) u9 9),(R Z1768 u3 3),(R (R Z3233 u59 59) u64 64),(R (R Z601 u5 5) u9 9)⟩,⟨Z953,(R Z2086 u9 9),Z3512,Z953⟩,⟨Z1272,Z2361,Z3791,Z1272⟩⟩,⟨⟨(R u73 (R u65 Z396 65) 73),(R u96 (R u91 Z1561 91) 96),Z2859,Z4110⟩,⟨(R u70 Z661 70),Z1851,(R u96 Z3305 96),(R u70 Z661 70)⟩,⟨(R u6 Z1067 6),(R (R Z2193 u44 44) u59 59),Z3591,(R u6 Z1067 6)⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2394,Z3863,(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩⟩,⟨⟨Z460,(R u96 Z1624 96),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),(R (R Z4135 u53 53) u117 117)⟩,⟨(R u71 Z720 71),(R u7 Z1962 7),Z3351,(R u71 Z720 71)⟩,⟨(R u7 Z1116 7),Z2265,Z3654,(R u7 Z1116 7)⟩,⟨(R u91 Z1411 91),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3885,(R u91 Z1411 91)⟩⟩,⟨⟨Z528,Z1695,(R u57 Z3124 57),Z528⟩,⟨(R u1 Z806 1),(R u71 Z2004 71),Z3417,(R u1 Z806 1)⟩,⟨(R u71 Z1156 71),(R u48 Z2330 48),Z3721,(R u71 Z1156 71)⟩,⟨Z1462,(R (R u51 (R Z2620 u49 49) 51) u59 59),Z4036,Z1462⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u96 Z1518 96),(R u114 Z2797 114),Z4080⟩,⟨Z616,Z1799,(R (R Z3259 u123 123) u125 125),Z616⟩,⟨(R Z973 u52 52),(R (R Z2138 u44 44) u58 58),Z3522,(R Z973 u52 52)⟩,⟨(R Z1291 u58 58),Z2372,Z3828,(R Z1291 u58 58)⟩⟩,⟨⟨Z421,(R u96 (R u91 Z1566 91) 96),(R Z2883 u64 64),Z4114⟩,⟨(R u70 Z674 70),(R u6 Z1909 6),Z3318,(R u70 Z674 70)⟩,⟨(R u70 Z1086 70),(R (R Z2217 u105 105) u123 123),Z3602,(R u70 Z1086 70)⟩,⟨Z1391,Z2419,Z3873,Z1391⟩⟩,⟨⟨Z481,(R u96 Z1635 96),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4139⟩,⟨(R u71 Z727 71),(R u7 Z1971 7),Z3376,(R u71 Z727 71)⟩,⟨(R u7 Z1126 7),(R Z2274 u112 112),Z3665,(R u7 Z1126 7)⟩,⟨Z1416,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z4018,Z1416⟩⟩,⟨⟨(R Z551 u44 44),(R (R Z1718 u2 2) u50 50),(R (R Z3181 u58 58) u64 64),(R Z551 u44 44)⟩,⟨(R (R Z868 u2 2) u50 50),(R u48 Z2022 48),Z3434,(R (R Z868 u2 2) u50 50)⟩,⟨(R (R Z1184 u8 8) u32 32),Z2335,Z3737,(R (R Z1184 u8 8) u32 32)⟩,⟨(R (R Z1479 u89 89) u125 125),(R u114 Z2687 114),(R (R Z4043 u53 53) u117 117),(R (R Z1479 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u96 Z1523 96),(R u51 Z2813 51),Z4087⟩,⟨(R u6 Z638 6),(R (R Z1823 u44 44) u52 52),Z3291,(R u6 Z638 6)⟩,⟨Z1003,(R (R Z2164 u105 105) u122 122),Z3563,Z1003⟩,⟨(R (R Z1317 u89 89) u122 122),Z2382,Z3835,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z440,(R u91 Z1571 91),Z2906,Z4121⟩,⟨(R u7 Z691 7),(R u6 Z1923 6),Z3323,(R u7 Z691 7)⟩,⟨(R u70 Z1095 70),Z2251,Z3632,(R u70 Z1095 70)⟩,⟨(R u91 Z1403 91),Z2424,Z3877,(R u91 Z1403 91)⟩⟩,⟨⟨(R u73 Z504 73),(R u96 Z1639 96),(R (R Z3100 u122 122) u123 123),(R (R Z4161 u53 53) u117 117)⟩,⟨(R u48 Z746 48),(R u71 Z1991 71),Z3384,(R u48 Z746 48)⟩,⟨(R u71 Z1139 71),Z2297,Z3708,(R u71 Z1139 71)⟩,⟨(R u96 Z1420 96),(R u114 (R u113 Z2577 113) 114),Z4023,(R u96 Z1420 96)⟩⟩,⟨⟨Z569,Z1746,(R (R Z3206 u122 122) u125 125),Z569⟩,⟨(R (R Z892 u66 66) u81 81),(R (R Z2059 u72 72) u112 112),Z3446,(R (R Z892 u66 66) u81 81)⟩,⟨(R u96 Z1198 96),(R u48 Z2341 48),Z3759,(R u96 Z1198 96)⟩,⟨Z1487,Z2691,Z4047,Z1487⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438883 ok2438883)
