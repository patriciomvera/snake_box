import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2477756 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9298240007368016167116) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 3211601) (lf 11476983971) (lf 11476983971)) (node (lf 136901614280857) (lf 128657491050586) (lf 136901614280857) (lf 136901614280857)) (lf 6107586579)) (node (node (lf 9961593105864873607174) (lf 16175145169) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10920724719606218145828) (lf 3375485) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 4228341791) (lf 139103053766861)) (node (node (lf 84023517546408279781031942) (lf 3187075) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228259887) (lf 13422878792) (lf 4228259887) (lf 4228259887)) (lf 15369609413) (lf 1876069)) (node (node (lf 2214830107) (lf 3424553) (lf 2214830107) (lf 2214830107)) (node (lf 11363464596172608667668) (lf 100066832859176) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314768067) (lf 9150666052579048063144))) (node (node (node (lf 172037) (lf 69826438324327) (lf 172037) (lf 172037)) (node (lf 88255274378863047984037892) (lf 3318163) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 94905178124557991190806554) (lf 131957099724906) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 47834326425623)) (node (node (lf 1187977) (lf 16712007864) (lf 1187977) (lf 1187977)) (node (lf 8560118005452542083208) (lf 139269) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551866543) (lf 69825364418591)) (node (node (lf 1253401) (lf 3211529) (lf 1253401) (lf 1253401)) (node (lf 16040452263) (lf 16912539772) (lf 16040452263) (lf 16040452263)) (lf 127008023060679) (lf 1062977070778040484)) (node (node (lf 12684861589) (lf 3277107) (lf 12684861589) (lf 12684861589)) (node (lf 34638307581975) (lf 119858847760436) (lf 34638307581975) (lf 34638307581975)) (lf 13758980293) (lf 131407546245347))) (node (node (node (lf 40134926082057) (lf 132507192058031) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113757855876) (lf 3391851) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1548349) (lf 52233044189267)) (node (node (lf 12013707411) (lf 1711436586065559612) (lf 12013707411) (lf 12013707411)) (node (lf 102816082649251) (lf 14362001413) (lf 102816082649251) (lf 102816082649251)) (lf 1441185969645944864) (lf 140202699579599)) (node (node (lf 101715631349909) (lf 3424531) (lf 101715631349909) (lf 101715631349909)) (node (lf 1080961229026328720) (lf 14362484822) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 12101424440460528091144) (lf 128108608413863)) (node (node (lf 10805829787) (lf 3440955) (lf 10805829787) (lf 10805829787)) (node (lf 855785096552431766) (lf 136351656640566) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449731147) (lf 62129722712141))) (node (node (node (lf 9887797121271134814212) (lf 62129856946225) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059377319) (lf 3539313) (lf 100617059377319) (lf 100617059377319)) (lf 95509714816837451367415836) (lf 999920078253801626)) (node (node (lf 10537345173) (lf 17114718399) (lf 10537345173) (lf 10537345173)) (node (lf 7315365933) (lf 17046683653) (lf 7315365933) (lf 7315365933)) (lf 15235375299) (lf 6778806307)) (node (node (lf 87421711769747) (lf 3522847) (lf 87421711769747) (lf 87421711769747)) (node (lf 12148170899) (lf 17046839422) (lf 12148170899) (lf 12148170899)) (lf 50032947060803) (lf 132506789404873)) (node (node (lf 10805829785) (lf 3195205) (lf 10805829785) (lf 10805829785)) (node (lf 31339638497305) (lf 126457259802696) (lf 31339638497305) (lf 31339638497305)) (lf 62127843434573) (lf 110016824868412175078228012)))) (node (node (node (node (lf 548883) (lf 9298226494919463764140) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 3408215) (lf 15235113123) (lf 15235113123)) (node (lf 1116994424628740248) (lf 139652607492186) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 14765555860)) (node (node (lf 1302663) (lf 1007715) (lf 1302663) (lf 1302663)) (node (lf 10920724719606218129416) (lf 3473789) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 8523341879) (lf 1810589)) (node (node (lf 100615985504407) (lf 3252619) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449468971) (lf 14630838362) (lf 7449468971) (lf 7449468971)) (lf 56629748359235) (lf 1603336999258325028)) (node (node (lf 4093911069) (lf 3162411) (lf 4093911069) (lf 4093911069)) (node (lf 103916265447573) (lf 119858042454056) (lf 103916265447573) (lf 103916265447573)) (lf 1053962173263995074) (lf 9150666052578913616040))) (node (node (node (lf 1220741) (lf 69826438324271) (lf 1220741) (lf 1220741)) (node (lf 125905424130211) (lf 3391845) (lf 125905424130211) (lf 125905424130211)) (node (lf 103916399648923) (lf 136355548954736) (lf 103916399648923) (lf 103916399648923)) (lf 14899929286)) (node (node (lf 1204243) (lf 8389615675) (lf 1204243) (lf 1204243)) (node (lf 58827831877675) (lf 10200743941) (lf 58827831877675) (lf 58827831877675)) (lf 860289795624386718) (lf 17114587355)) (node (node (lf 2214797335) (lf 3195149) (lf 2214797335) (lf 2214797335)) (node (lf 3288719401) (lf 10201735192) (lf 3288719401) (lf 3288719401)) (lf 127008023109831) (lf 1892455)) (node (node (lf 1302559) (lf 3424565) (lf 1302559) (lf 1302559)) (node (lf 11437233557518980268054) (lf 131953475846196) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906513101) (lf 131407411962059))) (node (node (node (lf 6198790635083801870468) (lf 131407411994799) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 30239724216359) (lf 3309933) (lf 30239724216359) (lf 30239724216359)) (lf 33539064504365) (lf 51133398278171)) (node (node (lf 801725406134829203) (lf 16980484317) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 837765199746654370) (lf 15301640197) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 1827037)) (node (node (lf 828746454143238280) (lf 3227925) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3959857203) (lf 15302008932) (lf 3959857203) (lf 3959857203)) (lf 128107132035271) (lf 131407143297191)) (node (node (lf 12819095707) (lf 3162431) (lf 12819095707) (lf 12819095707)) (node (lf 31339772813353) (lf 117660227125306) (lf 31339772813353) (lf 31339772813353)) (lf 14027448523) (lf 59930565189677))) (node (node (node (lf 1417373) (lf 13577312605488510795824) (lf 1417373) (lf 1417373)) (node (lf 127005338427555) (lf 3473779) (lf 127005338427555) (lf 127005338427555)) (lf 139100906021037) (lf 1810525)) (node (node (lf 1237015) (lf 17114833145) (lf 1237015) (lf 1237015)) (node (lf 12684992683) (lf 1187975) (lf 12684992683) (lf 12684992683)) (lf 55530505150531) (lf 7181459523)) (node (node (lf 120407060603027) (lf 3277089) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550824099) (lf 102264782405656) (lf 12550824099) (lf 12550824099)) (lf 58829979607107) (lf 128108608430249)) (node (node (lf 2617548835) (lf 3162439) (lf 2617548835) (lf 2617548835)) (node (lf 8120639529) (lf 138551887888456) (lf 8120639529) (lf 8120639529)) (lf 114912858317001) (lf 139104127639781)))) (node (node (node (node (lf 1335431) (lf 69826572574827) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 3178841) (lf 55528088969251) (lf 55528088969251)) (node (lf 34638710399019) (lf 136354743648356) (lf 34638710399019) (lf 34638710399019)) (lf 14765555860)) (node (node (lf 1695903) (lf 811059) (lf 1695903) (lf 1695903)) (node (lf 97318121824393) (lf 3408255) (lf 97318121824393) (lf 97318121824393)) (lf 69823216705583) (lf 16980353181)) (node (node (lf 118208171532435) (lf 3350935) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702699) (lf 15436144742) (lf 11879702699) (lf 11879702699)) (lf 56630687883331) (lf 128108474425541)) (node (node (lf 6241624093) (lf 3309867) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163571348) (lf 131952670539816) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315497035) (lf 61030076801099))) (node (node (node (lf 73735) (lf 110621361578709332567638062) (lf 73735) (lf 73735)) (node (lf 99517413531813) (lf 3539301) (lf 99517413531813) (lf 99517413531813)) (node (lf 105015911211163) (lf 139654620758136) (lf 105015911211163) (lf 105015911211163)) (lf 122060220711062)) (node (node (lf 5570207763) (lf 8255266907) (lf 5570207763) (lf 5570207763)) (node (lf 10994736874783114616866) (lf 12080021509) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1144019320927797406) (lf 14967038111)) (node (node (lf 3825410069) (lf 3326221) (lf 3825410069) (lf 3825410069)) (node (lf 7583703085) (lf 12080783412) (lf 7583703085) (lf 7583703085)) (lf 1646665) (lf 1612349146651181094)) (node (node (lf 6375612447) (lf 3359031) (lf 6375612447) (lf 6375612447)) (node (lf 105015777091735) (lf 102266795671606) (lf 105015777091735) (lf 105015777091735)) (lf 8707854109071898132676) (lf 1071986469458690250))) (node (node (node (lf 368657) (lf 140203773452463) (lf 368657) (lf 368657)) (node (lf 56628540137507) (lf 3285391) (lf 56628540137507) (lf 56628540137507)) (lf 68723570860061) (lf 104576584825608357357961242)) (node (node (lf 29139004497941) (lf 2089087) (lf 29139004497941) (lf 29139004497941)) (node (lf 3020251173) (lf 15704342533) (lf 3020251173) (lf 3020251173)) (lf 5033746499) (lf 1810641)) (node (node (lf 32437673631771) (lf 3424537) (lf 32437673631771) (lf 32437673631771)) (node (lf 3691405347) (lf 15704662122) (lf 3691405347) (lf 3691405347)) (lf 114912455598217) (lf 1044962122311188646)) (node (node (lf 14966841503) (lf 3440961) (lf 14966841503) (lf 14966841503)) (node (lf 3825655833) (lf 128655343566906) (lf 3825655833) (lf 3825655833)) (lf 13893198023) (lf 62129722662989))) (node (node (node (lf 253969) (lf 16175194349) (lf 253969) (lf 253969)) (node (lf 8486285992611741450374) (lf 3408249) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 851282596235411612) (lf 1567320846287601692)) (node (node (lf 47830836387863) (lf 2089209) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906250925) (lf 11275395112) (lf 15906250925) (lf 15906250925)) (lf 13490495683) (lf 15369789635)) (node (node (lf 120409073901723) (lf 3309861) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538930286643) (lf 125354526933016) (lf 33538930286643) (lf 33538930286643)) (lf 120410416455883) (lf 136904835899593)) (node (node (lf 2886000675) (lf 3424585) (lf 2886000675) (lf 2886000675)) (node (lf 101717107974313) (lf 126458199326806) (lf 101717107974313) (lf 101717107974313)) (lf 14027432137) (lf 139104127639725)))) (node (node (node (node (lf 1597603) (lf 62129856897103) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 3195229) (lf 55528357437477) (lf 55528357437477)) (node (lf 94905178124558541550665770) (lf 131956831289446) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6376054807)) (node (node (lf 139273) (lf 1851570) (lf 139273) (lf 139273)) (node (lf 128104447385737) (lf 3539327) (lf 128104447385737) (lf 128104447385737)) (lf 96114251522628260181950494) (lf 52232909938719)) (node (node (lf 7895918115861830975622) (lf 3514795) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11745452199) (lf 16107233392) (lf 11745452199) (lf 11745452199)) (lf 118210990497987) (lf 130307766132933)) (node (node (lf 14832345243) (lf 3244337) (lf 14832345243) (lf 14832345243)) (node (lf 1499191) (lf 100067638165556) (lf 1499191) (lf 1499191)) (lf 6241755205) (lf 109411845445267746617638954))) (node (node (node (lf 1122439) (lf 132507192090831) (lf 1122439) (lf 1122439)) (node (lf 6641602578041397330052) (lf 3457383) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 855787295844221082) (lf 8120885273)) (node (node (lf 5570256915) (lf 68727731888189) (lf 5570256915) (lf 5570256915)) (node (lf 129204361732267) (lf 12482723845) (lf 129204361732267) (lf 129204361732267)) (lf 4094042145) (lf 140202699612375)) (node (node (lf 101715094462613) (lf 3260687) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849709) (lf 12483436602) (lf 132503030849709) (lf 132503030849709)) (lf 5436416071) (lf 128108608643271)) (node (node (lf 4228112407) (lf 3522871) (lf 4228112407) (lf 4228112407)) (node (lf 105015642742935) (lf 125356540198966) (lf 105015642742935) (lf 105015642742935)) (lf 6376005711) (lf 1071985919098699946))) (node (node (node (lf 630789) (lf 9372026984762365821102) (lf 630789) (lf 630789)) (node (lf 88859811120685952352403462) (lf 3408241) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8389107757) (lf 122610379350171)) (node (node (lf 10268876947) (lf 1720444884831944766) (lf 10268876947) (lf 10268876947)) (node (lf 4094042157) (lf 16643981317) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 1859683)) (node (node (lf 50031738740763) (lf 3244315) (lf 50031738740763) (lf 50031738740763)) (node (lf 92484965266054652776169490) (lf 16644186232) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1044945627757707400) (lf 136904835916005)) (node (node (lf 2214846489) (lf 3391811) (lf 2214846489) (lf 2214846489)) (node (lf 66524279136281) (lf 139650460008506) (lf 66524279136281) (lf 66524279136281)) (lf 16040714439) (lf 68726792429645))) (node (node (node (lf 385031) (lf 16175194289) (lf 385031) (lf 385031)) (node (lf 1384489) (lf 3506553) (lf 1384489) (lf 1384489)) (lf 1135011022027194524) (lf 14832853149)) (node (node (lf 47832446984211) (lf 2072817) (lf 47832446984211) (lf 47832446984211)) (node (lf 8707709976289488486564) (lf 12214919222) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15369543875) (lf 15504007331)) (node (node (lf 981886983952629915) (lf 3309863) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464596172608782372) (lf 136349643374616) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129207314784459) (lf 136905372803241)) (node (node (lf 11208532131) (lf 3195211) (lf 11208532131) (lf 11208532131)) (node (lf 136901614297257) (lf 138552827412566) (lf 136901614297257) (lf 136901614297257)) (lf 6107619411) (lf 139104396091597))))) (node (node (node (node (node (lf 286725) (lf 9298240007368016167084) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 3342673) (lf 12013854883) (lf 12013854883)) (node (lf 136901614182553) (lf 131956025983066) (lf 136901614182553) (lf 136901614182553)) (lf 12470404365078690807826)) (node (node (lf 1302673) (lf 16175145137) (lf 1302673) (lf 1302673)) (node (lf 10920688686960707141640) (lf 3391869) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8523341883) (lf 139103053766813)) (node (node (lf 87421443301523) (lf 3195139) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449485359) (lf 14362001415) (lf 7449485359) (lf 7449485359)) (lf 8412634141899923931268) (lf 59930162520101)) (node (node (lf 1946378261) (lf 3457321) (lf 1946378261) (lf 1946378261)) (node (lf 101716973740181) (lf 102265856147496) (lf 101716973740181) (lf 101716973740181)) (lf 981897982156300482) (lf 8855486620552901755048))) (node (node (node (lf 303109) (lf 61030076833871) (lf 303109) (lf 303109)) (node (lf 88255274414894044026257412) (lf 3342687) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105016045559979) (lf 136355146301546) (lf 105016045559979) (lf 105016045559979)) (lf 52232641372183)) (node (node (lf 1319057) (lf 8523849851) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034123400) (lf 1187845) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551866527) (lf 12913148743045081579550)) (node (node (lf 18143619768341) (lf 3227913) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040583343) (lf 17046683655) (lf 16040583343) (lf 16040583343)) (lf 118211393151171) (lf 1044961022799544484)) (node (node (lf 14832345237) (lf 3309875) (lf 14832345237) (lf 14832345237)) (node (lf 93694038668630720082395158) (lf 125356405981236) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14832738507) (lf 131407546245323))) (node (node (node (lf 79790579942186610048679940) (lf 140203907735759) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 3441003) (lf 1368103) (lf 1368103)) (lf 4094124085) (lf 52233044189259)) (node (node (lf 10403111059) (lf 14020088513050138345532) (lf 10403111059) (lf 10403111059)) (node (lf 129204361715875) (lf 14362386518) (lf 129204361715875) (lf 129204361715875)) (lf 1441185969377509408) (lf 140202699579551)) (node (node (lf 101715094446217) (lf 3490067) (lf 101715094446217) (lf 101715094446217)) (node (lf 1080961229026295952) (lf 14630469649) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 114912455614661) (lf 131407143526599)) (node (node (lf 10805829783) (lf 3506491) (lf 10805829783) (lf 10805829783)) (node (lf 855784546461073558) (lf 138550679928886) (lf 855784546461073558) (lf 855784546461073558)) (lf 6375989319) (lf 62129722712109))) (node (node (node (lf 1286289) (lf 62129856716849) (lf 1286289) (lf 1286289)) (node (lf 127005338443943) (lf 3359091) (lf 127005338443943) (lf 127005338443943)) (lf 103916399665325) (lf 122060556427418)) (node (node (lf 12147957909) (lf 17114587327) (lf 12147957909) (lf 12147957909)) (node (lf 90673421238059478307651620) (lf 17046741118) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1017924579749298371) (lf 7181492323)) (node (node (lf 102815008792731) (lf 3178785) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550856883) (lf 92369177608216) (lf 12550856883) (lf 12550856883)) (lf 58829979623499) (lf 132506789404841)) (node (node (lf 10805813401) (lf 3227973) (lf 10805813401) (lf 10805813401)) (node (lf 66524279119913) (lf 128656283091016) (lf 66524279119913) (lf 66524279119913)) (lf 62127843434569) (lf 132507057873125)))) (node (node (node (node (lf 548899) (lf 9298240007367613317292) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 3424599) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1116994424628641944) (lf 126459138850916) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 1802388)) (node (node (lf 1433735) (lf 1007699) (lf 1433735) (lf 1433735)) (node (lf 101716168335525) (lf 3539325) (lf 101716168335525) (lf 101716168335525)) (lf 8523341871) (lf 16980353229)) (node (node (lf 118208171548823) (lf 3260675) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243495) (lf 15301640199) (lf 4228243495) (lf 4228243495)) (lf 56630151028807) (lf 13134568224772871192612)) (node (node (lf 6241394717) (lf 3195179) (lf 6241394717) (lf 6241394717)) (node (lf 101716973625493) (lf 125355600674856) (lf 101716973625493) (lf 101716973625493)) (lf 1679437) (lf 1925227))) (node (node (node (lf 1351813) (lf 69826438291535) (lf 1351813) (lf 1351813)) (node (lf 99517413499043) (lf 3424613) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399583387) (lf 138554572243056) (lf 103916399583387) (lf 103916399583387)) (lf 122060220711062)) (node (node (lf 1543675923) (lf 8523833451) (lf 1543675923) (lf 1543675923)) (node (lf 58827831894059) (lf 10201636888) (lf 58827831894059) (lf 58827831894059)) (lf 1144019321196298414) (lf 14967070879)) (node (node (lf 3825410071) (lf 3244301) (lf 3825410071) (lf 3825410071)) (node (lf 7583703087) (lf 11274616849) (lf 7583703087) (lf 7583703087)) (lf 7896134315035445444742) (lf 61029808365607)) (node (node (lf 2214846491) (lf 3473717) (lf 2214846491) (lf 2214846491)) (node (lf 11437260579666835849238) (lf 136351522422836) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832738501) (lf 131407411962027))) (node (node (node (lf 7379382255801213173892) (lf 140203773485263) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628003282983) (lf 3342701) (lf 56628003282983) (lf 56628003282983)) (lf 33539064504349) (lf 52232909905995)) (node (node (lf 1220629) (lf 16980484285) (lf 1220629) (lf 1220629)) (node (lf 1053937981860438178) (lf 15301910628) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033730115) (lf 14967087265)) (node (node (lf 828750302635278472) (lf 3277077) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3557187619) (lf 15435874321) (lf 3557187619) (lf 3557187619)) (lf 114912455614601) (lf 1071984270166999238)) (node (node (lf 14966579355) (lf 3350935) (lf 14966579355) (lf 14966579355)) (node (lf 31339772813337) (lf 119859250413626) (lf 31339772813337) (lf 31339772813337)) (lf 14027448519) (lf 68726792478797))) (node (node (node (lf 1679517) (lf 13577312605488510795824) (lf 1679517) (lf 1679517)) (node (lf 127005875298467) (lf 3539315) (lf 127005875298467) (lf 127005875298467)) (lf 139100906021021) (lf 68725718605901)) (node (node (lf 30238247673875) (lf 17114833137) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906218155) (lf 10200743943) (lf 15906218155) (lf 15906218155)) (lf 55530505183301) (lf 7181459491)) (node (node (lf 120409073885339) (lf 3178789) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824083) (lf 109961363914776) (lf 12550824083) (lf 12550824083)) (lf 12175256455500821782594) (lf 136905372803301)) (node (node (lf 2885984291) (lf 3211591) (lf 2885984291) (lf 2885984291)) (node (lf 8120639513) (lf 139651399532616) (lf 8120639513) (lf 8120639513)) (lf 14027448521) (lf 130307900350669)))) (node (node (node (node (lf 1597575) (lf 62129856929871) (lf 1597575) (lf 1597575)) (node (lf 55528357404707) (lf 3359067) (lf 55528357404707) (lf 55528357404707)) (node (lf 34638576115739) (lf 138553766936676) (lf 34638576115739) (lf 34638576115739)) (lf 1761367)) (node (node (lf 1695919) (lf 679987) (lf 1695919) (lf 1695919)) (node (lf 101716168335497) (lf 3441023) (lf 101716168335497) (lf 101716168335497)) (lf 69823216705567) (lf 1826911)) (node (node (lf 118209782145171) (lf 3416479) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702695) (lf 15704342535) (lf 11879702695) (lf 11879702695)) (lf 56630687948871) (lf 128108474425509)) (node (node (lf 10805813403) (lf 3522861) (lf 10805813403) (lf 10805813403)) (node (lf 828761849185206420) (lf 136350717116456) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436448837) (lf 61030076801067))) (node (node (node (lf 188423) (lf 110621361574202983892762670) (lf 188423) (lf 188423)) (node (lf 125905692598437) (lf 3359079) (lf 125905692598437) (lf 125905692598437)) (node (lf 102816351084699) (lf 139654889193596) (lf 102816351084699) (lf 102816351084699)) (lf 122060220711062)) (node (node (lf 1812127763) (lf 8255266875) (lf 1812127763) (lf 1812127763)) (node (lf 10994736881380318601250) (lf 12080685108) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 4228358193) (lf 17114587343)) (node (node (lf 84626873552489231146975240) (lf 3162383) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 7583703081) (lf 12214255633) (lf 7583703081) (lf 7583703081)) (lf 44535120453701) (lf 1612345298024710182)) (node (node (lf 2080595991) (lf 3408183) (lf 2080595991) (lf 2080595991)) (node (lf 101717107859607) (lf 109963377180726) (lf 101717107859607) (lf 101717107859607)) (lf 1695823) (lf 1071986469458690218))) (node (node (node (lf 630801) (lf 9372026984762366017742) (lf 630801) (lf 630801)) (node (lf 56628540203047) (lf 3309935) (lf 56628540203047) (lf 56628540203047)) (lf 4094074925) (lf 104576584816600607743361050)) (node (node (lf 10182728842672787832836) (lf 69826438225983) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094009387) (lf 15704563818) (lf 4094009387) (lf 4094009387)) (lf 5570617411) (lf 1810593)) (node (node (lf 50029725442067) (lf 3490073) (lf 50029725442067) (lf 50029725442067)) (node (lf 3691405331) (lf 16107044881) (lf 3691405331) (lf 3691405331)) (lf 128106595131529) (lf 1071984270166769830)) (node (node (lf 8191210140627843104918) (lf 3473729) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8120639543) (lf 131953878499386) (lf 8120639543) (lf 8120639543)) (lf 14966972619) (lf 62129722662957))) (node (node (node (lf 385041) (lf 16175194345) (lf 385041) (lf 385041)) (node (lf 8486322021408760414342) (lf 3424633) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1135011022429913260) (lf 1810651)) (node (node (lf 47832447000599) (lf 2089201) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992677) (lf 12080021511) (lf 12684992677) (lf 12684992677)) (lf 125907571876035) (lf 15369789603)) (node (node (lf 120409073868947) (lf 3162407) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661834789) (lf 126454038577176) (lf 33538661834789) (lf 33538661834789)) (lf 129206509478091) (lf 136904835899561)) (node (node (lf 3422871587) (lf 3457353) (lf 3422871587) (lf 3422871587)) (node (lf 101717107974297) (lf 128657222615126) (lf 101717107974297) (lf 101717107974297)) (lf 16174948557) (lf 139104396091621)))) (node (node (node (node (lf 873787397950718084) (lf 62129856897071) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 3277149) (lf 55528894308389) (lf 55528894308389)) (node (lf 94905178124558541550665754) (lf 136354877866086) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 5839052823)) (node (node (lf 270353) (lf 2039929) (lf 270353) (lf 270353)) (node (lf 6789194545579406164104) (lf 57349) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015911309487) (lf 69825364451407)) (node (node (lf 7896026202252887867526) (lf 3547567) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819226795) (lf 16643981319) (lf 12819226795) (lf 12819226795)) (lf 127007083520195) (lf 128108474179749)) (node (node (lf 10805813397) (lf 3309873) (lf 10805813397) (lf 10805813397)) (node (lf 34638441930791) (lf 102266661453876) (lf 34638441930791) (lf 34638441930791)) (lf 7315497029) (lf 109412288176133265261412394))) (node (node (node (lf 1237127) (lf 132507192090799) (lf 1237127) (lf 1237127)) (node (lf 8412490009117514285188) (lf 3506535) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 855787295844155546) (lf 8120770585)) (node (node (lf 82814444134824463330082835) (lf 68726792364093) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102815948431523) (lf 12483338298) (lf 102815948431523) (lf 102815948431523)) (lf 3825606689) (lf 122610245099679)) (node (node (lf 101715631349911) (lf 3293455) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030849705) (lf 13422362641) (lf 132503030849705) (lf 132503030849705)) (lf 5436416069) (lf 128108608643239)) (node (node (lf 6375596055) (lf 3178809) (lf 6375596055) (lf 6375596055)) (node (lf 855785096552530086) (lf 126456051843126) (lf 855785096552530086) (lf 855785096552530086)) (lf 7449747535) (lf 1941613))) (node (node (node (lf 368669) (lf 9372026984762097385646) (lf 368669) (lf 368669)) (node (lf 96218610196643) (lf 3441009) (lf 96218610196643) (lf 96218610196643)) (lf 8389107741) (lf 121510733373595)) (node (node (lf 10537312403) (lf 1720444884026638398) (lf 10537312403) (lf 10537312403)) (node (lf 7315267629) (lf 16644087928) (lf 7315267629) (lf 7315267629)) (lf 15235326147) (lf 6913040483)) (node (node (lf 50031738707987) (lf 3277083) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282405043) (lf 16912449553) (lf 12282405043) (lf 12282405043)) (lf 1044949476249747592) (lf 128108608659657)) (node (node (lf 2214830105) (lf 3424579) (lf 2214830105) (lf 2214830105)) (node (lf 3825639465) (lf 117661166649416) (lf 3825639465) (lf 3825639465)) (lf 16040845519) (lf 68726792429613))) (node (node (node (lf 385055) (lf 16175177961) (lf 385055) (lf 385055)) (node (lf 26940786663461) (lf 3539321) (lf 26940786663461) (lf 26940786663461)) (lf 1564735) (lf 14832853197)) (node (node (lf 47832447049751) (lf 2040049) (lf 47832447049751) (lf 47832447049751)) (node (lf 1433647) (lf 12482723847) (lf 1433647) (lf 1433647)) (lf 13758963909) (lf 15772442819)) (node (node (lf 981886983818403986) (lf 3326247) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363464596172608782356) (lf 138548666662936) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410416439491) (lf 132506789159081)) (node (node (lf 11476967587) (lf 3293515) (lf 11476967587) (lf 11476967587)) (node (lf 136901614297241) (lf 139652339056726) (lf 136901614297241) (lf 136901614297241)) (lf 5839151171) (lf 139104396091565))))) (node (node (node (node (node (lf 548869) (lf 8855504637150434525356) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 3277139) (lf 15235080355) (lf 15235080355)) (node (lf 833265998702641304) (lf 136354072559706) (lf 833265998702641304) (lf 833265998702641304)) (lf 14832672917)) (node (node (lf 1433745) (lf 16174948529) (lf 1433745) (lf 1433745)) (node (lf 10920724715757726105608) (lf 3416479) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 4228309039) (lf 1810637)) (node (node (lf 100615582834835) (lf 3219847) (lf 100615582834835) (lf 100615582834835)) (node (lf 3154468903) (lf 14362402902) (lf 3154468903) (lf 3154468903)) (lf 1630279) (lf 1603340847750594628)) (node (node (lf 6241361947) (lf 3506473) (lf 6241361947) (lf 6241361947)) (node (lf 103915996995733) (lf 109962437656616) (lf 103915996995733) (lf 103915996995733)) (lf 1053955576194228418) (lf 9150634525732254580904))) (node (node (node (lf 565253) (lf 61030076833839) (lf 565253) (lf 565253)) (node (lf 95119098552483) (lf 3514795) (lf 95119098552483) (lf 95119098552483)) (node (lf 105016045559963) (lf 138554169589866) (lf 105016045559963) (lf 105016045559963)) (lf 12617996332616565440534)) (node (node (lf 1450129) (lf 8389615723) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034107016) (lf 1089553) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551833775) (lf 14967070935)) (node (node (lf 1677910037) (lf 3293449) (lf 1677910037) (lf 1677910037)) (node (lf 8781505959783715651750) (lf 17046757502) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486173379) (lf 1062975421309026468)) (node (node (lf 14832607389) (lf 3375413) (lf 14832607389) (lf 14832607389)) (node (lf 11437260579666835947558) (lf 126455917625396) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906480331) (lf 131407546245291))) (node (node (node (lf 79791760533807327459983364) (lf 140203773485287) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239321546787) (lf 3457387) (lf 30239321546787) (lf 30239321546787)) (lf 4094124061) (lf 52233044189211)) (node (node (lf 12013723795) (lf 14020088513050138345532) (lf 12013723795) (lf 12013723795)) (node (lf 129205167055019) (lf 14630469637) (lf 129205167055019) (lf 129205167055019)) (lf 1441184869865881632) (lf 9371950412022486253726)) (node (node (lf 720660063086346376) (lf 3522835) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1466419) (lf 14630920282) (lf 1466419) (lf 1466419)) (lf 128106595147973) (lf 131407143526567)) (node (node (lf 12819112095) (lf 3522875) (lf 12819112095) (lf 12819112095)) (node (lf 1515577) (lf 139650191573046) (lf 1515577) (lf 1515577)) (lf 7449731143) (lf 68726792478821))) (node (node (node (lf 1417361) (lf 1657386792662171728) (lf 1417361) (lf 1417361)) (node (lf 127005875314855) (lf 3391859) (lf 127005875314855) (lf 127005875314855)) (lf 103916399665309) (lf 120960977551514)) (node (node (lf 12147990677) (lf 140203773386943) (lf 12147990677) (lf 12147990677)) (node (lf 11879686315) (lf 1187847) (lf 11879686315) (lf 11879686315)) (lf 1613893) (lf 6913024067)) (node (node (lf 120407194837147) (lf 3211553) (lf 120407194837147) (lf 120407194837147)) (node (lf 12282388643) (lf 98966247473176) (lf 12282388643) (lf 12282388643)) (lf 50033081278531) (lf 136904835915977)) (node (node (lf 725166411895472272) (lf 3293509) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 66524279119897) (lf 131954818023496) (lf 66524279119897) (lf 66524279119897)) (lf 62127843418185) (lf 132507057873101)))) (node (node (node (node (lf 9518817198302440767492) (lf 1957999) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 3473751) (lf 1351717) (lf 1351717)) (node (lf 1116994424494424216) (lf 128658162139236) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1605780)) (node (node (lf 1695879) (lf 1007667) (lf 1695879) (lf 1695879)) (node (lf 92919941079177) (lf 3359103) (lf 92919941079177) (lf 92919941079177)) (lf 8523341855) (lf 16980353181)) (node (node (lf 118209782161559) (lf 3293443) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449468967) (lf 15301927012) (lf 7449468967) (lf 7449468967)) (lf 56630687899719) (lf 1603340847750348836)) (node (node (lf 4093878293) (lf 3244331) (lf 4093878293) (lf 4093878293)) (node (lf 103915996881045) (lf 126455112319016) (lf 103915996881045) (lf 103915996881045)) (lf 5167996997) (lf 61030211084331))) (node (node (node (lf 1613957) (lf 69826438291503) (lf 1613957) (lf 1613957)) (node (lf 125905692565667) (lf 3457381) (lf 125905692565667) (lf 125905692565667)) (node (lf 105015911276715) (lf 139654083887216) (lf 105015911276715) (lf 105015911276715)) (lf 14899929238)) (node (node (lf 1812111379) (lf 8523833435) (lf 1812111379) (lf 1812111379)) (node (lf 58827831861283) (lf 11274616837) (lf 58827831861283) (lf 58827831861283)) (lf 1144019321196298398) (lf 14967038159)) (node (node (lf 18143619751945) (lf 3260685) (lf 18143619751945) (lf 18143619751945)) (node (lf 3288703017) (lf 11275477032) (lf 3288703017) (lf 3288703017)) (lf 8486430125394151096454) (lf 56631493189671)) (node (node (lf 2214846487) (lf 3506485) (lf 2214846487) (lf 2214846487)) (node (lf 101717107957911) (lf 138550545711156) (lf 101717107957911) (lf 101717107957911)) (lf 15906480325) (lf 131407411765419))) (node (node (node (lf 7379454313395251101828) (lf 140203773485231) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56628540153895) (lf 3162479) (lf 56628540153895) (lf 56628540153895)) (lf 68723570860085) (lf 52232909905947)) (node (node (lf 29138736029715) (lf 16980353213) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 15435874309) (lf 1417261) (lf 1417261)) (lf 5570601027) (lf 1827025)) (node (node (lf 828750302635262088) (lf 3162391) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3557187603) (lf 15436226662) (lf 3557187603) (lf 3557187603)) (lf 128106595147913) (lf 1071984270166999206)) (node (node (lf 12819095703) (lf 3375425) (lf 12819095703) (lf 12819095703)) (node (lf 66524279136309) (lf 125356808634426) (lf 66524279136309) (lf 66524279136309)) (lf 14966989007) (lf 68726792478765))) (node (node (node (lf 1679533) (lf 1657386792661942320) (lf 1679533) (lf 1679533)) (node (lf 127005875364007) (lf 3252619) (lf 127005875364007) (lf 127005875364007)) (lf 139100905971885) (lf 68725718605853)) (node (node (lf 47830433718291) (lf 2089213) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686309) (lf 10201653272) (lf 11879686309) (lf 11879686309)) (lf 11953832472922519257092) (lf 15504023779)) (node (node (lf 102815008776339) (lf 3195173) (lf 102815008776339) (lf 102815008776339)) (node (lf 6863008549520194945170) (lf 117657945423896) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 12175328513094859710530) (lf 132506789388489)) (node (node (lf 3422855203) (lf 3227975) (lf 3422855203) (lf 3422855203)) (node (lf 66524279021593) (lf 119861129461846) (lf 66524279021593) (lf 66524279021593)) (lf 132505178595529) (lf 130307900350637)))) (node (node (node (node (lf 1335443) (lf 62129856929839) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 3391835) (lf 55528894275619) (lf 55528894275619)) (node (lf 32439015923739) (lf 139653278580836) (lf 32439015923739) (lf 32439015923739)) (lf 6376054867)) (node (node (lf 927837191354318982) (lf 1666398938913718322) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521160359) (lf 3473791) (lf 128105521160359) (lf 128105521160359)) (lf 69823216672815) (lf 52232909938767)) (node (node (lf 118209782210711) (lf 3449251) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819243183) (lf 15704580202) (lf 12819243183) (lf 12819243183)) (lf 98530627489893313900199942) (lf 130307497681093)) (node (node (lf 10537361557) (lf 3178801) (lf 10537361557) (lf 10537361557)) (node (lf 846776247694688404) (lf 138549740404776) (lf 846776247694688404) (lf 846776247694688404)) (lf 6241787981) (lf 109412288176133265261609034))) (node (node (node (lf 319495) (lf 132507192090855) (lf 319495) (lf 319495)) (node (lf 125906229469349) (lf 3408231) (lf 125906229469349) (lf 125906229469349)) (lf 7010609527555859234970) (lf 8120885321)) (node (node (lf 5570224147) (lf 8255135803) (lf 5570224147) (lf 5570224147)) (node (lf 96218878664867) (lf 12214255621) (lf 96218878664867) (lf 96218878664867)) (lf 4228325425) (lf 17114587295)) (node (node (lf 88520954929301) (lf 3211535) (lf 88520954929301) (lf 88520954929301)) (node (lf 91882494582086001678942224) (lf 12215001142) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 4899528773) (lf 1612349146650951718)) (node (node (lf 4228112411) (lf 3424567) (lf 4228112411) (lf 4228112411)) (node (lf 105015642841255) (lf 117659958689846) (lf 105015642841255) (lf 105015642841255)) (lf 5436465227) (lf 1071986469458493610))) (node (node (node (lf 237573) (lf 9372026984762366017710) (lf 237573) (lf 237573)) (node (lf 88858040197222780681601030) (lf 3342703) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4094074909) (lf 104576584825607806998102042)) (node (node (lf 86321931657363) (lf 1720444884832075870) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234859) (lf 16107044869) (lf 7315234859) (lf 7315234859)) (lf 97322144410151951708749891) (lf 1712289)) (node (node (lf 50031738724379) (lf 3162395) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840803) (lf 16107315312) (lf 3959840803) (lf 3959840803)) (lf 1044949476249747652) (lf 1071983720075411622)) (node (node (lf 1318945) (lf 3522881) (lf 1318945) (lf 1318945)) (node (lf 31339772715033) (lf 136351925076026) (lf 31339772715033) (lf 31339772715033)) (lf 16040714443) (lf 68727060930637))) (node (node (node (lf 647185) (lf 132507192074417) (lf 647185) (lf 647185)) (node (lf 8486322024707362447494) (lf 3449251) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1135011022429913244) (lf 14832853197)) (node (node (lf 30238650327059) (lf 16980582641) (lf 30238650327059) (lf 30238650327059)) (node (lf 15906218149) (lf 12080701492) (lf 15906218149) (lf 15906218149)) (lf 13758931139) (lf 15772475619)) (node (node (lf 837756402579759250) (lf 3211559) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 29140480991253) (lf 128653061865496) (lf 29140480991253) (lf 29140480991253)) (lf 120410282221763) (lf 128108474212521)) (node (node (lf 3422904355) (lf 3490121) (lf 3422904355) (lf 3422904355)) (node (lf 136901614297269) (lf 131955757547606) (lf 136901614297269) (lf 136901614297269)) (lf 16174948553) (lf 132507057823949)))) (node (node (node (node (lf 1089541) (lf 69826572574799) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 3342685) (lf 55528894341157) (lf 55528894341157)) (node (lf 94905178124558541550600218) (lf 138553901154406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 52232641470535)) (node (node (lf 401425) (lf 25233924152) (lf 401425) (lf 401425)) (node (lf 8560118009301034123428) (lf 1105925) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 105015911309471) (lf 69825364451359)) (node (node (lf 7896026205551489900678) (lf 3383707) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16040452267) (lf 16644104312) (lf 16040452267) (lf 16040452267)) (lf 118211393167559) (lf 130307497435301)) (node (node (lf 12684894365) (lf 3162419) (lf 12684894365) (lf 12684894365)) (node (lf 31339772698647) (lf 109963242962996) (lf 31339772698647) (lf 31339772698647)) (lf 7315628109) (lf 109412288167125515646877738))) (node (node (node (lf 1368199) (lf 140203907735783) (lf 1368199) (lf 1368199)) (node (lf 8412526037914533249156) (lf 3539303) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 846779546229620890) (lf 189124053745688)) (node (node (lf 10134659219) (lf 1711436586065690716) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 13422362629) (lf 129204227498147) (lf 129204227498147)) (lf 1441185969646010416) (lf 140202699612367)) (node (node (lf 101715094462601) (lf 3326223) (lf 101715094462601) (lf 101715094462601)) (node (lf 132503030833321) (lf 13422960712) (lf 132503030833321) (lf 132503030833321)) (lf 44535120437257) (lf 131407277777095)) (node (node (lf 6375858207) (lf 3359035) (lf 6375858207) (lf 6375858207)) (node (lf 855785096552530070) (lf 128655075131446) (lf 855785096552530070) (lf 855785096552530070)) (lf 5302214727) (lf 62129722712165))) (node (node (node (lf 630813) (lf 1974385) (lf 630813) (lf 630813)) (node (lf 100616656707747) (lf 3457393) (lf 100616656707747) (lf 100616656707747)) (lf 68723570810925) (lf 122610245001371)) (node (node (lf 12147925139) (lf 14093884496544365527102) (lf 12147925139) (lf 12147925139)) (node (lf 4094009381) (lf 16912449541) (lf 4094009381) (lf 4094009381)) (lf 13624729795) (lf 7181475939)) (node (node (lf 10404224882845128286226) (lf 3408159) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550840499) (lf 16912621692) (lf 12550840499) (lf 12550840499)) (lf 1044949476249731208) (lf 128108608659625)) (node (node (lf 10625473221738958618640) (lf 3490115) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 3825639449) (lf 119860189937736) (lf 3825639449) (lf 3825639449)) (lf 8781650092566125297862) (lf 110016382146554406048989228))) (node (node (node (lf 647199) (lf 16175177937) (lf 647199) (lf 647199)) (node (lf 31339370061863) (lf 3187075) (lf 31339370061863) (lf 31339370061863)) (lf 4228341815) (lf 16980353243)) (node (node (lf 84023517438318590189256710) (lf 139654890193136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3288719403) (lf 12483354682) (lf 3288719403) (lf 3288719403)) (lf 125907840344261) (lf 15772442787)) (node (node (lf 981886983952621714) (lf 3375401) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11363446580124630417428) (lf 139648178307096) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206509461699) (lf 136904835670185)) (node (node (lf 12013838499) (lf 3342667) (lf 12013838499) (lf 12013838499)) (node (lf 101716973658265) (lf 125358956118106) (lf 101716973658265) (lf 101716973658265)) (lf 5839151123) (lf 139104127590605))))) (node (node (node (node (node (lf 286739) (lf 9298240007368015970476) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 3359063) (lf 12013887651) (lf 12013887651)) (node (lf 1116994424628740264) (lf 138553095848026) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 1802436)) (node (node (lf 1695889) (lf 8892402629997261095088) (lf 1695889) (lf 1695889)) (node (lf 10920724719606218145800) (lf 3441021) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 4228309023) (lf 2072797)) (node (node (lf 118207768879251) (lf 3227907) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243499) (lf 14630469639) (lf 4228243499) (lf 4228243499)) (lf 47833655337027) (lf 1603340847750594596)) (node (node (lf 2214830101) (lf 3522857) (lf 2214830101) (lf 2214830101)) (node (lf 103916265447589) (lf 117659019165736) (lf 103916265447589) (lf 103916265447589)) (lf 1053962173398221003) (lf 9150666052579047833768))) (node (node (node (lf 1122437) (lf 69826438324303) (lf 1122437) (lf 1122437)) (node (lf 99517145063587) (lf 3375461) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399648939) (lf 139653681234026) (lf 103916399648939) (lf 103916399648939)) (lf 122609976533143)) (node (node (lf 1712273) (lf 8389615707) (lf 1712273) (lf 1712273)) (node (lf 1400875) (lf 1187973) (lf 1400875) (lf 1400875)) (lf 140200551833759) (lf 14967070927)) (node (node (lf 18143619768329) (lf 3178765) (lf 18143619768329) (lf 18143619768329)) (node (lf 1450033) (lf 10200743953) (lf 1450033) (lf 1450033)) (lf 127008023044291) (lf 1062977070777794724)) (node (node (lf 8117414157133615939732) (lf 3391797) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11437260579666835947542) (lf 128654940913716) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027432133) (lf 130307900137643))) (node (node (node (lf 110512261243017) (lf 131407411994831) (lf 110512261243017) (lf 110512261243017)) (node (lf 56627600613411) (lf 3195245) (lf 56627600613411) (lf 56627600613411)) (lf 8389107771) (lf 51133398278219)) (node (node (lf 12013756563) (lf 1711436585126035516) (lf 12013756563) (lf 12013756563)) (node (lf 129205167022243) (lf 14630821978) (lf 129205167022243) (lf 129205167022243)) (lf 1597507) (lf 14967087313)) (node (node (lf 828750302635278484) (lf 3195157) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3691421747) (lf 15301640209) (lf 3691421747) (lf 3691421747)) (lf 110514274869385) (lf 127008828350631)) (node (node (lf 10671579287) (lf 3277117) (lf 10671579287) (lf 10671579287)) (node (lf 3825655861) (lf 109963645616186) (lf 3825655861) (lf 3825655861)) (lf 7449862223) (lf 59930565189709))) (node (node (node (lf 1679505) (lf 1657386792662171696) (lf 1679505) (lf 1679505)) (node (lf 100617059360931) (lf 3424627) (lf 100617059360931) (lf 100617059360931)) (lf 139100906021045) (lf 122060489179290)) (node (node (lf 6641530511650192507012) (lf 140203706269886) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11611234469) (lf 1105937) (lf 11611234469) (lf 11611234469)) (lf 55530236715075) (lf 6913024035)) (node (node (lf 102814874558611) (lf 3244321) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282388627) (lf 100065759117336) (lf 12282388627) (lf 12282388627)) (lf 58829979639883) (lf 136904835915945)) (node (node (lf 1335331) (lf 3342661) (lf 1335331) (lf 1335331)) (node (lf 3825541145) (lf 136352864600136) (lf 3825541145) (lf 3825541145)) (lf 12396576851988690042896) (lf 132507057873069)))) (node (node (node (node (lf 1204359) (lf 62129856929895) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 3490135) (lf 29139809902627) (lf 29139809902627)) (node (lf 1531963) (lf 131956697071716) (lf 1531963) (lf 1531963)) (lf 14765555860)) (node (node (lf 1433759) (lf 811091) (lf 1433759) (lf 1433759)) (node (lf 128104447402149) (lf 3383707) (lf 128104447402149) (lf 128104447402149)) (lf 69823216705591) (lf 16980353229)) (node (node (lf 100615985488019) (lf 3326211) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449600047) (lf 15435874311) (lf 7449600047) (lf 7449600047)) (lf 56630151012419) (lf 130307766132963)) (node (node (lf 6241361941) (lf 3260715) (lf 6241361941) (lf 6241361941)) (node (lf 846777897163571364) (lf 128654135607336) (lf 846777897163571364) (lf 846777897163571364)) (lf 6241755211) (lf 59930565173291))) (node (node (node (lf 1105927) (lf 110620845065368920025317422) (lf 1105927) (lf 1105927)) (node (lf 125906229436579) (lf 3506533) (lf 125906229436579) (lf 125906229436579)) (node (lf 105015911276699) (lf 138555109113976) (lf 105015911276699) (lf 105015911276699)) (lf 14430027926)) (node (node (lf 3422724115) (lf 8523833403) (lf 3422724115) (lf 3422724115)) (node (lf 10994520702001000833058) (lf 11275378728) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1144019321196232862) (lf 17114587351)) (node (node (lf 2214797333) (lf 3293453) (lf 2214797333) (lf 2214797333)) (node (lf 62125695672361) (lf 12080021521) (lf 62125695672361) (lf 62125695672361)) (lf 8486466157489704943750) (lf 1612349146651181126)) (node (node (lf 4228128799) (lf 3522869) (lf 4228128799) (lf 4228128799)) (node (lf 105015777091751) (lf 139650057355316) (lf 105015777091751) (lf 105015777091751)) (lf 15906611405) (lf 129207851638955))) (node (node (node (lf 237585) (lf 140203773452495) (lf 237585) (lf 237585)) (node (lf 56628003266595) (lf 3211631) (lf 56628003266595) (lf 56628003266595)) (lf 68723570860077) (lf 104576584825608357357961290)) (node (node (lf 29139004465171) (lf 139104060407996) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288703019) (lf 15436128358) (lf 3288703019) (lf 3288703019)) (lf 6644342851) (lf 1826977)) (node (node (lf 1269787) (lf 3227927) (lf 1269787) (lf 1269787)) (node (lf 3959873587) (lf 15704342545) (lf 3959873587) (lf 3959873587)) (lf 128107132035269) (lf 8781695141208057757862)) (node (node (lf 14966579351) (lf 3408193) (lf 14966579351) (lf 14966579351)) (node (lf 3825655849) (lf 126456320278586) (lf 3825655849) (lf 3825655849)) (lf 16040730831) (lf 68727060930661))) (node (node (node (lf 918828892453732484) (lf 1657386792527724592) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6715398561535624495238) (lf 3375481) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139100905971869) (lf 1567303803656044572)) (node (node (lf 30238650343447) (lf 17114800369) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685025453) (lf 11274616839) (lf 12685025453) (lf 12685025453)) (lf 112713432342723) (lf 15772459235)) (node (node (lf 120407194820755) (lf 3227941) (lf 120407194820755) (lf 120407194820755)) (node (lf 1482805) (lf 119856968712216) (lf 1482805) (lf 1482805)) (lf 113813212455107) (lf 132506789388457)) (node (node (lf 6644080675) (lf 3342663) (lf 6644080675) (lf 6644080675)) (node (lf 94300641405253634983526424) (lf 125358687682646) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 16174948559) (lf 139104127639757)))) (node (node (node (node (lf 1597587) (lf 69826572574823) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 3490139) (lf 29140078370853) (lf 29140078370853)) (node (lf 94902964506261946789871642) (lf 128658296356966) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 6376054855)) (node (node (lf 1187857) (lf 1859763) (lf 1187857) (lf 1187857)) (node (lf 128105521160357) (lf 3506559) (lf 128105521160357) (lf 128105521160357)) (lf 69823216672799) (lf 69825364451415)) (node (node (lf 6715326495144419672198) (lf 3482023) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040468655) (lf 16107044871) (lf 16040468655) (lf 16040468655)) (lf 98531217785703672605851654) (lf 125909316706469)) (node (node (lf 12684861595) (lf 3211569) (lf 12684861595) (lf 12684861595)) (node (lf 846777897163456660) (lf 139649252048936) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315529805) (lf 109412288176133265261609002))) (node (node (node (lf 581639) (lf 140203907735787) (lf 581639) (lf 581639)) (node (lf 125906229502117) (lf 3424615) (lf 125906229502117) (lf 125906229502117)) (lf 855787295844221098) (lf 5839069209)) (node (node (lf 3422773267) (lf 2072701) (lf 3422773267) (lf 3422773267)) (node (lf 102816082665643) (lf 12214902838) (lf 102816082665643) (lf 102816082665643)) (lf 4094107697) (lf 122610245099727)) (node (node (lf 84122774184073) (lf 3244303) (lf 84122774184073) (lf 84122774184073)) (node (lf 97318524526761) (lf 12482723857) (lf 97318524526761) (lf 97318524526761)) (lf 40136939708425) (lf 13208364209366475784230)) (node (node (lf 6375596059) (lf 3473719) (lf 6375596059) (lf 6375596059)) (node (lf 105015642841239) (lf 119858981978166) (lf 105015642841239) (lf 105015642841239)) (lf 5436465223) (lf 1062978719843958954))) (node (node (node (lf 368645) (lf 8855513644349823500462) (lf 368645) (lf 368645)) (node (lf 88859811084653856798556166) (lf 3375473) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8389107765) (lf 122610379350219)) (node (node (lf 99516071190675) (lf 1720444884832075838) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703013) (lf 16107217008) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 122060556337312)) (node (node (lf 50029859659795) (lf 3195163) (lf 50029859659795) (lf 50029859659795)) (node (lf 3959840787) (lf 16643981329) (lf 3959840787) (lf 3959840787)) (lf 936859236700815496) (lf 132506789404901)) (node (node (lf 2214846493) (lf 3547567) (lf 2214846493) (lf 2214846493)) (node (lf 66524279136297) (lf 138550948364346) (lf 66524279136297) (lf 66524279136297)) (lf 14966972615) (lf 68727060930605))) (node (node (node (lf 253959) (lf 16175194321) (lf 253959) (lf 253959)) (node (lf 8486322024707295297670) (lf 3473785) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1135011022429847708) (lf 16980353243)) (node (node (lf 47830836371475) (lf 2072825) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906349229) (lf 12214255623) (lf 15906349229) (lf 15906349229)) (lf 125907840311491) (lf 15504007363)) (node (node (lf 981871590655615122) (lf 3227943) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538930286629) (lf 131951596797976) (lf 33538930286629) (lf 33538930286629)) (lf 129206375243971) (lf 136905372803273)) (node (node (lf 6644129827) (lf 3162443) (lf 6644129827) (lf 6644129827)) (node (lf 101717107875993) (lf 136353804124246) (lf 101717107875993) (lf 101717107875993)) (lf 8855378520966094717072) (lf 132507057823917)))) (node (node (node (node (lf 73733) (lf 69826572574767) (lf 73733) (lf 73733)) (node (lf 88253503491431971867082756) (lf 3277151) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 94905178115550791936065562) (lf 139653412798566) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 52232641470487)) (node (node (lf 663569) (lf 16712016057) (lf 663569) (lf 663569)) (node (lf 8560081976655523119240) (lf 1089543) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866551) (lf 69825364418639)) (node (node (lf 7896026205551422750854) (lf 3178761) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226791) (lf 16912449543) (lf 12819226791) (lf 12819226791)) (lf 127007486189767) (lf 1062977070778040516)) (node (node (lf 14832378013) (lf 3227955) (lf 14832378013) (lf 14832378013)) (node (lf 30239992635415) (lf 117659824472116) (lf 30239992635415) (lf 30239992635415)) (lf 14027432139) (lf 109412288176132714901618730))) (node (node (node (lf 1630343) (lf 132507192058063) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 3359083) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 855786745484361882) (lf 1794139)) (node (node (lf 10403094675) (lf 1711436586065690684) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 13422862408) (lf 129205167038635) (lf 129205167038635)) (lf 1441185969646010400) (lf 140202699612319)) (node (node (lf 88520954912905) (lf 3391763) (lf 88520954912905) (lf 88520954912905)) (node (lf 797232803100295312) (lf 14362001425) (lf 797232803100295312) (lf 797232803100295312)) (lf 5436416009) (lf 131407277777063)) (node (node (lf 86441664369572614550798358) (lf 3391803) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 828762948696850582) (lf 131953610063926) (lf 828762948696850582) (lf 828762948696850582)) (lf 6375989323) (lf 68727060930667))) (node (node (node (lf 630829) (lf 62129856946257) (lf 630829) (lf 630829)) (node (lf 127004935774371) (lf 3482023) (lf 127004935774371) (lf 127004935774371)) (lf 68723570810909) (lf 122060556427466)) (node (node (lf 99516339658901) (lf 17114718431) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315234853) (lf 16912523388) (lf 7315234853) (lf 7315234853)) (lf 15235342531) (lf 6778806339)) (node (node (lf 10404368998033204142098) (lf 3490079) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12148170915) (lf 17046683665) (lf 12148170915) (lf 12148170915)) (lf 1663051) (lf 136905372803303)) (node (node (lf 10805829789) (lf 3178821) (lf 10805829789) (lf 10805829789)) (node (lf 8120639541) (lf 125357748158536) (lf 8120639541) (lf 8120639541)) (lf 1712209) (lf 110016824881924623630434348))) (node (node (node (lf 647215) (lf 16175177905) (lf 647215) (lf 647215)) (node (lf 89462576903014139050622984) (lf 3219847) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4228341807) (lf 14832853149)) (node (node (lf 84023517546404981246148614) (lf 3162371) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3288719399) (lf 13422362631) (lf 3288719399) (lf 3288719399)) (lf 15369576645) (lf 8634112179769926238370)) (node (node (lf 1286173) (lf 3408169) (lf 1286173) (lf 1286173)) (node (lf 11363464594523139899412) (lf 98967321215016) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314800843) (lf 9150666052579048063176)) (node (node (lf 15235063971) (lf 3178833) (lf 15235063971) (lf 15235063971)) (node (lf 136901614280873) (lf 126458467762266) (lf 136901614280873) (lf 136901614280873)) (lf 6107586627) (lf 139104127590573))))))
set_option maxRecDepth 524288 in
private def p2477756 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d645148d869b2b225c3d94d6389ae14b26acc82b11a934c61a3837c9a2f0fd44504101825204046ca8d58820304840748aa3003a2b040808d1515c234c445788a3115a22ac55c8add158a2b4433e817302d6182c0738c671953119c46749099afe364a095c7f500dd040668b8ad901d22b0468a8ae10c762af40958d63158203a45518a9d1542008c00f8001153611ec0dc84890916120c0808ab51572253c1b189090c5e18b41e189370bae148434986b10486020456680951056098446a8ca91559261e48d89869ac72b6468a8ae10c76358c55e4d9994ea26026cbccfd144d345e6cc8ab5158204ac07480011536365c0dc8101129e242449b8d9d08f634dc5588aa11536122c2418081157216cc1b18ce5077a090c1fc8aad1b4224745468d1711aa207447d8ad49b43008c010801f12fa269413f84b30701365e6cb8d9b9a2a2b826cbcd9b19b6090c011801f1b2e2ab4142897d123a2a3468b88d89b3304ac0948d99091236726cfcd8f118136666cc8d9d91e22b826cccd991b372ac447b88fb15ba34fc56a4d998046007c6cb8aad11f62b5419984c313a224544c082889b2f00940118d070ef21dcc3b38ad515922b3440b86db11ae2a3448e8a270e11365631c8cef99de2b626c9c025004633ca6c8c4ff0e3d1fee3fc87fa9b1f313c4d44d8d902e362e36d872e9b131b6c3994d8795921f3c3864d858db6205c3984d8384ca1d326c0c363093e10e26acc0f3156a03a401180210c7218dc30c812b15b22af447b88fb11e2356456e8ad515c211ec2418d3715722ac41b18457077a0e041fc89a7155a244c19989cf098935fe6b6897e9ab323dc47d88f115ba2b5457088d9151a24744e684bf0986115c1998d59156135f6290874a9af70c7c04a4d798d36209c46e4d779ae6273a6bac5bb11a935ce54289a69ae3357446a4d6f8d4a18b26b6ca8514511fee3fd806e92a728944a94d01913a205c6804d6b9a3e236456686930c6314843184d6990421cda6b3c6851acb13ec30349b193622a3c4e64d63804a008c317862d0a421a4c3648acd11b2181c54684ff123a2b245138cf29ac322746afc91514e5357667f889c92ab29f44aa4d5b8ebe1de4566824d155935665568d578efa341a6aac1d10961354e46c85c711ad255e53f89569aa3008c00f824d05122b34199875f15a9353e3e78cd29a9b33fc46c4d4b903a23526a4c91d151a23626a3c467087135161b183bc9a7f008c0108457070226944d38d3f1351350e4c184bd122e274a6a0c8f115c209943b9877d159a2b2455e8d1f0a1a1b6c54a8c9b0e6534fe48e8913122a2a344e78a8711ae12f443088be9a7b29dc69dcc9b0e6134e6280806e9a6f0d6c1fa83bc9a6b111c4604d33922e260a698c8a3115a2b7456286770d4a198a697c7ff00dd34b64d2891d151a2352695c5270c6534a64608d2794e234965428a829a4733f44d24d218046007c68f8ca9850a32a45464d1f91f6235c40b8ad49a3b1ac43164d1b804600841a3837d074a31b44d24d1994521cc44898a349a2f1a4c3164d158d5e18b2678ccf11305344e46c8ae09a2320343a64d0f8b02199a686c6730cc526be48d89ae9a170d6c1f883be9a1314143174d0787fe2282682cc8f1355340e31686af0d4a2b844568ac49a03235c67fca6f19fb2a3c5464cfb8f9e2b2267cccd514dd33de5398a7514b533d6285872e99e71b6c3844cf194be29da677c8f111ee33b657088a315b933ae47b8adc99d30d9c1b2801a92ef29b44bb4ce7883226f648e89bc99cb0d8c1e18aa3153a127424d809499c70d24670c02300420df24fac5210c5d261627f855c9233261448c89f499bf14843a849ed94da27b266ec5050e5d328665089a699b70d6c1fa83be99b3144c37188230e5d263e4ad8a51131d335e1a4844d06f133565478a3299a71b6c3834cd181ba182a667c347151a2a4c48e8915134a27344da837b097e048c1d34ccd85fa0aba665c9f714fa277a664c7230e4216b43fb806e996b176465a4cc790a2176404a4cc5858e1ee2661c6dd0f7a1e5a660c8350f7132fe1068394997b1b743e2879499771b743e28c5b0f2a32e65408cb7951e28fa65ac323012932ce37c801a99631b743cf4caf8b4a0bac0374cad850232ae5198ca9951e25f2653c4290cc532963798898994728a4650ca8514e1327e07d80f918ad32761d28731136e326e52f8a3899330de464bc20d0e49325625186c311cd324e21c81d10cc532460b98662991f245c5164c8d81e60e9a645c24d0749322637a8898990f1c9438f877304711a06340806e990b11ac6334c8386d20dac00d4c818f661ee417b85a500dd31fe272860c98fb032c3064935863e082a494c935120b0184482892898f7203c3984c7991fe003263bc6fb0b021eda63ac6fb0dfa006a639c00d00c223fc53e892698e30e94637ca6f18db2a3c4d84c6b89ea181a634c4d90c0d319e3f887ef00dd31962bf8c638d7a197a630c8971891317e24788d698bb1f3c62dc457117d3166290862898af09441298c55801a02044818a7f1269314e49a808098a322f4627c915150d313626d84d90f61312e086862e989309943a84c4781ba1832622c4f90c19310e11383929883038c3064c3f846a1c8a61ec3e9170130ee07280e300de2ca461cc3d1166930de5d98635176930d61e983df1731) (ReplayFast.packedGroup 6 0x1c1a6edc26b0ea9376613587509baf23ac5b04dd58dfe22624eaca99097e246e48d89d49ba720843974dd1869e0e9a627cc4f1455373e1fa835b071d373641087309b9713ac3824dc981e6371e23e83a69b8b13943074dc3914a1f1445f4dc189120eaa6dfc6dd1b7b1ef43824dbb801a25d4481ca7f120524a649480809b730d1c1d34db78f3e1e5c2c8856a9b6b22ac4108d3e9b6703441bd4db1888612fa6d7c3df0692110c1bc4dad8ed21d2a6d5c92700c136a65b0881116a931466288a729b430a8c1328b349b3b23cc5aa4c7988f610da480c90118f1366e22b88c09a270204417893b1442294a4fbcd050e0d11d653e89f688e711d4034847299c7031408b4a3f84ca0a8a2d4c5a90b4e1c7a516c84104d21d3248bc529122d28a600c85270e961d44420826e8d071bb439146818d061a024f9c8c51502247451f8a630f2a192c44a49a78a3e1d2a4c1c25d077d18f652f89f2820318f400081011552269c5608635157a260c02383e91559260e1e2800102022aa407489830291269e074862d0c7a0f14000810115521b3c0a3898381c60f7c558463d8c7a00045168ab1004600844468cec922f20fc3a5463d945a2ac40008101155203a45518a9d003a28a456086350c362af448b80471b36052c0a4819b03c21b5406c863d159a1da42ae855b09ae13ec28f801b00de025412f8337054518f600080e90046008444e8a6f14e224744898a33134e0df41a28891068e18f248bca29158218645168ab1155a000407480230042007c44e8a6f14e229dc48e8913122e2a344d3898306fa338c1428345068e2ae41218ab5078611ec24f8d129b3700040808aa9004600841fb8ab5068e33b61be8ceb934e244c672ca71113928a60008a2d1562040455480e915462a740128023003e0074317862d0a0a1a4c2eb8ce5155a33ac68a86cf0d921ac457081470296025406c8047157a33b4566852704c6006c37c8d030e9a1d8c3ae889d15aa2b245378a7114ee24744898917151a28a44f988d50e1a217c2a04d03901a35c2676ca9d0e5214b426b860699d703a43168693145a2ac40808aa9004600841fb8ab5068e0df44d2891d151a35446cd4ce5800203a40118021003e22745388a771226245c4d3898306fa338c14283471572090c6728ab4945b28b40008101155203a46818ac10c6a2af40718ced15aa36740a4804719d53676000810115520ff4675cceb155933b647c88f319d9340e51680e91a05356e364860a9a8b13fc3084d4195a21f145644a2d945a040455480e901c6051c369860a9a7f122446b4d1b8db2090c3a64a2d8002040455483fd155a0fcc55a8ceb15aa28b4560861911e62b846ae8d5099df13fc3064ceb8046007c199889d19e20a22516c101155203a407189bb8c161b24316400199de00024a6c6f50e9518f655a873300ab090c1df400180aa2b64000839d07b62ab43b987670ef22b245668ad51b2628ac48a8a8718ba33aa1f7c0ff11790e761e288a081ff33f454040019562015456c8001078a22840808aa901d22a8c54e8023003e007407f8ab51a6e336c23d824311f62b541ce8aad06660a0c4bf8913145218f402683a181c605221cec2431a8103fe1ce83cf155a1dcc3b38d5715922b3455e86db0a1a364c4c0873280032b0456c8055078a2ac44508101155203a45518a9d0046007c00e800115360e8455a80ff19b62534121890113760fbc13c88fb15aa0ccc141897f122628a431e804d1423052c367862c8c7b1dc43b28d6a87430f3c556877915aa28b46ce405595b2015455880e90c7a0e8447b88fb11e22b7456a8ae11a7e11ec2448483156a351455c4909950a25fa1d0c05515620404554802300420fec201889f156a2ab41a3837d134a269c48e891314c62a344bf89cf07422b846a884890c3e346c46b88950486093440686d90e9a2b321d0c023003e23bc56a833304fe0e844748da1097918f656c81011582356c4508001153618f44788a1115c22404484894d01fd369e68283809ab7040455480551562008c01083fb08062ad4556834706fa269c48989cf11ee23ec4788add15aa2b8422b8333091212f26a8c48911b13486011801f049a0a12505ca751415281e5478a0680ab367402a80e91aa2348455a4d5180aa1864011801f09122364546891d12fa289c6ad8da715aa28b45568d510509356e0808aa91a3f10044504d198046007c550c333051128b63b98767145a2b2456683a10db6205c68c8d92930333545134055958204045548401114203a40008a9b1ab62ad407f8d3719b6253423d82431202258c6ce810100aa2a84011801f1a3e2ab4142897f1302244c48a8a2913a2369c56a8333098606b40ee4da78ebe1dac6b5cda71599356e0808aa9080222844848d9c945b1dcc3b38ac9159a364c40b8a2d11ae245c54a49098912040455480e915462a74011801f003a347c556890915aa0ccc144897d1302247448a8a8d13a235ac261804d03aa052a484c023003e356c3af876b050a2b344848ac89a3f1dcc3b38ac9159a364c6cb8d1e9b4f364c5644da58a1a1cba6d1c6ef1131368622b8adc9aeb08d43b786ef0fc61c82511c5b91ae924f651189118102244449e4d87889a106a690c8f115c223ec56a88f715ba0094011801f1a6e336c1fa88a108f6090c6a08aad050a34844bf8acd1226)) (q (ReplayFast.packedGroup 6 0x19403388fb11e22d544058b610f9e1a5c45e8a81151e284c546864f11aa378c2af880d102e37fa3c8c6c900ce2d145ae88a70f562d245538ae90cd21e445ac88fb11e218b45aa8b610c521f3c28288bd150e2a045418a75151e2a1451b8a8d139e36345a68e170a4e24742818b390c1a120c22380bd11ae12f4659801b101a0ccc5968767136b097c3a64927902e1cba48ecaa715d2019c70b85270a06320c30680bd196622623c8c6c90f562d245ae8669168a229c5728097154622746288a7114e62d545428a7511e62a0c5498b611b3622f44608d3516621f6c3ec87c50882116c59c806116a20d744938a7d0f2224cc46b88d90b8e1a74040882d1c611eae334868716ba24744da8b6111e21eac5ac8b391bf6381671a8d34936b1a1c5a28b5d114e247436486691c9e2d644da8b311c0a397273dca851506366a4dac6690d9226d45ac88d115d2021c31488fd1cf614b43b689849cf7135c28c860d167a038c73d49b596b223445ae86290c5a149c4da8b311d021d5c47e49b58c52148459e862d01d2366c5438a75136a381431d8b29021a2cd42448db89c0b38fc7028b349d031bb45ae8b59014e02940428065154e2ba47408dfb113a29c45398a8514ea2a0c5498d35117a230459c87bb08820d746d188870e42203411788d700360b2c23d80c308693a0646888fc9cf718ec5944e4f91f618b431485051c9d399623d83ba9c9f2d544538e4f167239940748b55114e2a045478a8d1d02122473d88d7078a205c450875916993a065aa8b3506c639fc5a68e811b462d42740c817150e29d451b8e2a9cff0d8c73ec6ed113139ee5408a8f151a2a1c53a89b509120eac46b8243101a204440b8b51169a1bbc73cc7590e99393e07484831a6a2a1c5408a75151e26d454688d7101a204440b8b51169a1bbc3ac874d1142090c1e283b307562cd248ec68716ba19a448e8b6111e21eac5ac8b391a6a2a1c53a8a73113a0f7c6f7491d968a1a1c334891d1c9d38ce3b88984923b11045a0869711a217e45ae88a700ca018c4608a81151e284c546865111aa053c73c8b3d0c6a2d6447d8b5508ee24741b18e329cf326143ad876d169a205c5aa4e4f96822d1434b88d10bf21a1c5ae88a70cd239e45498a9114ea2a145398a83142a19440a7891d1a6a2ce41b18d9b166239ec5ac88fd1c9e261431a8b3c9cf70fd4450838f0e26226270fc47b0912120c70f4e79968a2d7445380850106019403188d91aa211ec2418b3516720d8c21b843902ee00546d182ca88271a5c2fc8a7114e629bc5428a75151e285454984128f2311ec3c84e1d8a4e18a23c8c08300c612242418b3516720d8c21c8177018618b2209c8ad0f22194446c8345029e11ec2098e1c9cef2a544368a5d94be297273ac53d051137be6f78b309ce71bb411a875d0e4539c624188d69cdf1ef4736c6dd0e0d39ae3ae871e9cd322441d24c9f874e327c1d24937926e0202733c7570e3d368670683a692270fb46d08b2c8f571eac24f8b350cd22d743398b45114e23c44798b5916aa0f4c6288b49113a29c44898a831ccb397c6cd8b511662398e3778e6186ba226272fc8a50f7e22f272cc9cf097d32e62ab8b3c8f5723c447987aa922b32e43cb47ab922a1b24042808300ca018c4738e5f086e10e472c8177002a1eac44c4e5982e6396444c4e5f96b219a41b1835d166a2cc41e688ed16ba19cc5a288a71cbb38d46cd4e5b81d20e9a48ac06500c6233448a835d08f12456466806500c611e4466844111e61b244738b5d0cd219cc5a288a711822a1c48a8a2b16aa021c04288991cb2037430684e51cb62d4442b8dbf0dda2d2272dc6d916aa1bbc5a487cf0e093966043808515d22a9c6598c7510ad1eae3d582ca9caf028c05084011c7939561068706921324245414e538f761c826fbc8a9089a23026f7c3d307d637dc59a8b29020a038c6f74d35915234d24c2c0a701422612727c89d0c6a0fa47274e51911a0e92727cb3d0ef62cb2726c7610eda2d3436d8b4898a322743e78c509c9733545404e49951626bc1bc4e47951a39165478a569c87216c3d8491d966a2d844518085010612c46a88a8d123a2a04460844108ae111c5988b391c830d7421c4e3f814602841e283cd07b22cc45948e3d81c6053271dc0ff118138e607f88d49c6f314444e4e359ac22a1a719cde3102e2d44718cc89169938be05180a1021a0fec0a54e2d901e38ae371872e9a1303a46844e29868e0de26f3c5051bcd389e0658c7e9bf7028c05083c507a60fac6fd8b349c4b101c071840a9c47086c6694e218f5610fa70fcb39166a0d8c21c4e1d88722ce270dc27b10cd378e4558de29c331eec3824e17814e028470ac5210eca156a709c24d0e6138462448d511c1f0e94706ca931c1729d44da4e099526381e53a8a369c0b028c05083c507ca37ea3c8c8ad1426298c546864f112a23542af86d90f222034701c7b116a1380640b88111bff2d345a88dfd8dea1ec26fdcb29021a052a6fcc015002e1bfa659cae9154e1bdc6594df7814602841e283eb02962ca26fac21b070137ce1268df186660a1a6f7c0a30142020c5748119023e0fcc0a64ded8ab62cf26f5c33310cd37a640688869bcf20343974de5814a02841fc8a3e9bc7204446a4de18cfa197a6efc3f9077d368605280a1078a0f646d04ddd9946) (ReplayFast.packedGroup 6 0x25ba4a7ca6d129d25265368948924729b44914a0594fe291a4fcca7f1431277653f89f8931729fc4c5496d94fe25b24a3ca7f128d257653e895c939329f44e4498994fa26224b9ca7d12e5267e53a899e92c329d44b0493b94ea24ea4edca8514c9135654284d481772a1405d49d9950a28524dfca85137d2676547899c93af2a3c50942e393ae0b8a0dfc9d7037d24e64eb8938938b275c4e2495f944a257a4a0ca25128124c651289309347289450b49a1944a283a44aca6b1129267e5338894933b298c44a499394d22252301ca050c0513564ec84d492c3276c26a495f93ba13521acc9a106b125764ce8358928b267c1ac494393460d62171c99305c506fe4b081be9283257c0df493f92ba06fa05dc93f017524ee4a080ba9273251405d4931928602ea040c93b010124b649c808080c324c4030492b92560182487c92d00c10036487800c921b2434006490b92160032483c9070019331637e8cc493e722944f94c578796333a4c0c6db130128a60098a28987700d462b4029805230ea65dc8a5197523fe01188fe9d8f1b6c7634edb8dde3c8a6b4c6e31ad13b3601f8ecc9a8f0d9476d4cc786ba351a516c6f91459330601f8cc681fb00cc07e4c5f8dea330219ac09d0669077604d81dc81a7008406945e7915e317a111c0230445087e011821e8443008c1104257806a095a12ac03504a9096601a82588a2b00dc28a4517806e145a276c02509d9011604f85e6803f007c0224043803e010a7a1c8a318b53d0645188d6997b229465e4f3d8ee22282781c2e71e0537960528f3c9ac700fc6b14ce38ece3792666c03b19c514be01f852e8a5700fc295452d807e14b2026c039009917de05385f681cf00a4073433f814a0cfa1a1c0a50685079605181e4809300e4024404b8072012a65ac2cf1999140e01f8cb4822f00ec08b41198076046208ec03b0239046e01d811a84eb00f413a426f807a09ba08fc03b023d0d060528340848300ac1204273807a09ca13bc03d04ed09c601e8270805b00b4281423f805608fa11dc02b047508f6015823c847300ac11c4eb38b423aca47fc6db0dca1b9c006822111fe29f44b54f3f91220d4410f87069e7b0b941a04f3b86c63b7a79cc06d08f13cde29487549e6b391c46b4f338a662192798c57f0dea211c3d84f2f808e156a52fc7731141291652f8a449e5b1a4c36b4f2b808e0532794c379135329d44d44a41950a2902793c2b706493c9627984e29e471fac3d885a10e3d3c860e584389e3f1f943f3806e9e3b0afc21b49339266020278dc5730f613c6617582ca9c5714347154f1788be230278ac30f061a0e92789c0d108be0dea788c18f06f524be0308a21125d3c3e4528f0d8f7e22fa774cee910c93c2e6f180ff1cbd3c2645188be9207240c00649e5944227926cacd95086d278e53689e29e0f0b1421b4f0581960dea4f0ca7f13c13c0e0fd823e9e03080c10084369dff011c2ae4a83950a2a0c45f4efd85ce10da77dc80d11cd3be612886e70e613bde2f886d69deb208446a4ef3858e10da778c4e50e113bbe28c86289ddb1ae44734e458bbe155a519ce4514653bae4338ee9917e3b9e6928a589dcb10fc21b81971901200e3dd886e82571fdc0954801900201b44014ee3914a330a4f4ca7d13d13b86383870d0dbe13b276fc265077528de53a8a370e613b761a7848f08353b6e13583c29db301ac03488049daf0734256c1d10c5912ae256808f09553b5624b8ed38d4223626ecc6f91bb13b4644688911d2e235a728c735147328dc51c8a7514be2a4c4db8e5111ad3b3e199848309793b3624e8cb48d1b32841bc468b8d161a340374ecb80d601b42384ec983a212ba763c89d19f21cca762c44717a13b0e1e78ec1869e3afe23e83a494cb299444a4c9d8dc6327275ec2290e4135ee01e8d7a9d7700a4016860c9d730d241a38bb09a0b086c6828e229d6f07343194eb58db61b7460b493394fa24ca682cd0506f13ace26c858493031cbc4c08704949b29f45264eb186920de2757c34719193ab645287c511793aae45188bc9d530ccc4374cb9814e0284282850d19713a9e1b183c29d4b0d8c44c4a2b94ea28aa4a8ca7512a13a5e74b8a949d47122474e4ea1880a228274fc7af0ccd3a761a38d9b078e3a624f8ca7513e131d60428065154e2ba463a4e9b8dc620847094e99950e382c1d349b993ae26e274bcc9b0e5d3a5628286289d27043459a4e919156235a747c7af087d3a3640b8811169a1bd45a84c75841231d41654e8b818e05d2674caa715d233a2744c08300c60d8c1b381749d0f1bb4742c35b11313a0e33984129d0319dc20949278db232cc4938b4c9cbb0e9c44688d688271a1c2094e4f8c0a0512718c21b06f9380605380a115d2021c2ad855d09e214ba6ffcd5d11b137be52e89d299072cb43be855a951b363470488d8923b203470047ab9c122352209c7ab16922d14364866916ba229c20983c514e62d543e788bd150e29d451b8a8d16b223c448e8b61168218a445085051b1a2d343b38b2d07ce0f6c5948e5716612a362098a8d1bf62d02546c0a308260f1405086391652053407183df166129ce47d8b590f230f7c6fd8dee88272d145ae88a70f562d243348791168224745ac889d18a229c45aa8a8511e62a0c5b088bd11821eec2208412923b17e45ae88a71692))) (q (q (ReplayFast.packedGroup 6 0x2fc0735057832a183a82ac9bf139d414e126889d18de3dba826c349209941461268c18a09f1fa4467504d88963c42825c59d12094126629904793160ac2822c7e90e4936ce1a4844b1b65410e53b8c9b0e69410622788bf05aa106281fc7db14d93e6e1a78f9aa07b106420e835702bd40ee598800f002600445104ab7956e226281cc6ed1b2140de334860aa06b0d247ec503392ae057a673c349089a37dc45f859d19ce40b40c2818f083640c61bd902f93522702816c66f121e286a815c011142540a60088a6299cf0d246734f879f0e034a813cc4f117d40964108c1aa04704341de862f07820d941b3860709ae00f2810c78f0561407e27f8726a03b1bd43a6501b89fe181a80cc20f18e5405e27c86068c07001c005860299cf112416a8ce713491e4e3c982b0a02b326c4c950138dba2e9a808cba9102e2e92807cba710222ea2806c7611af9402e37086df120540263778720a00f0804164500593662a441d38fc711b1400e23e8bc4a003267451387069fff323c3834ffd86ca0d9c5284ffb821a27d27fcc26b0a523f927fbc099013a0a227fac303061a0a02267c4cf13b53fce0a7841a929f357c4e040fd874e3c544a780fc9fe313943924e2f966a2ca47178b40931f057c4c782b09fdf303c4088c0c9fdb1b745f94feb8dd2267a7f4c6fd1fcf0af43d94fe58026003c01e4fdf8dda1f8c7ef4fe38dde1fb43924fe18dda3f7e3ab872099d7086c6758eb09fbb35b47edc21b0e193f661bd8fd78196182a7eac5d31d653f4e17982389fa320d43a54fcf9022179a7e6c9c515313f2e1f18449869211227e4c8170bcd3f1e34980e90c593f167db89db1f8718044834fc189060fa46ff4fbf8fbe01845254fbd96962c3c4944fbb8436389e6b68d730e12389c1be4fb9821a18b27dbc6e91f6b17fc4ed4fb38496091c62a4fb188860dea7d7c8211ae13eb6391871f05ea08e27d5cb931f3a30a27d4c33309793e9e08683bc889311247d2c21706f13e8e144828703d209627d0c6010bfe056462a4f9f92362a627cec33307b612f27cdc48f074d3e661e3837a9f2f1b8c41089db152223527cac5d90a553e4e37687590e953e4627c84e29f1f1bb438f4f8d892612444944f8b912e0ef27c4c15b18e53e1e4a4892a9f0b02cc32a4b45968a004c007801113953e0e1998a7e9f031b6c36e8bff108a30027bccf7902b93dfe45788b51811253e4a789369efb090c14349ef9642145e4ed8a90801b00dc2de8517001a27ba7bdc6db13b5348e69188d89ef3255c6294f7787d20f7c5bf4f759eea0f5c1f18b989eeb2dfc1e68b80954b110c5524f73915e22b45e54f71915e37927b7c34f07493db615c87b49ed71b0436180129ed317342eb855a9ecf11f422384bc9ecb0b1c7724f639ec62e041f68b669ec70f641eb8b629ec32ef43e28bb89ebf04ac03785010e493d7618e832104153d6e13487549eb30b1c78f87b29eaf3c7c3d84f558ec21d2a7a9c8a9114a2f427a8c5d70ba6138a7a7c03f007618ba08ec1cf02393d362eb852e9e97229c4528c009b9b1b8c6e64de59bca3d2624188d89e7f3cfc7a3cc270f8a30527a2c80f0f293cfe6138b2518293c8e75a8f038f8a1c126f2cd511761333e5238a15164b1b743824af995f230843e28c0e9643123c46c4b1d8dfa2c661af8898962b22a44518bd896231bec44c4b0d89e2155a584c6f70e952c161af889903fe0e3a026c0a100992c0657e8b8107a22d8a57ec3e7079e2d9a57cc7bf0f9e303257acbb915662e62578cb6f01e62eda576c019040e160c3dc4ae98df61bf400d4ae78c1a068c3034ae386c2226256fc11307792b6e45388a917952b5e26c84f515852b4e3e78ba2959f113445487cf1566363c45f4acb807e00f43aa4ac78db609344ed87330c420ea2561c7b1151e202a55fc725150b07ec5424abb96ca0fec5cc4ab78dde1ecc390820715092ace10d8cd6955f2ee41fd8b7095570e4c1c882f30475195e2c085790cae00b43034aa78eca2282552c34907b6086c1bc4a9f88fa0f3c25e4a9d8b02138a547c7b105d61ee2542c2e7047129fe1a7847d079e09341d28a7d936212f253acc4d0dde14042c187b094db08646694a6b868e3cfa514c6f71451006e56b801a94d32b0c53a4a67956e29b2532cadf14d5298e56d8a6894a32b8c5334a4795a62992512cabf14c528865598a5094332aac5234a17959e289250acacb1441284e5578a18941f2aec50b49cb958e2852188caa7142500e65528a0e804f009c01c402f953e00ba00ec01d139500ae0158f02812b0c446f2404d804e0132024c0270091012e013804a803f026400f40438132010a00fc031003d010e01880428027004c04a401180220252007c00f0129006e58c801a94eb2c1400d4a6d95f2006a535cb21003529a658e801a94cf2c9400d4a65962a006a531cb010035294657a801a948f2bb400d4a259622006a510cb0d00352866578801a942f2bf400d4a159612006a509cae90035283e573801a8117022c00d40898112006a01fc03f003500f601e801a807300e400d402f805e006a4e5ca9d00350236046801a807700ec00d406193960182006c9cb001925ee4e5897a81032884040490d944224324fdca2113f524965108924925b2944496490f94a2243a485ca51121525165368944920f29b4483496f94da) (ReplayFast.packedGroup 6 0x1b6c40b8e1b11ae185c3978a351c0e349452d88bf0966219a30bc8171146386c46a86db0f9e3ccc2e1910b14b629645158d250e0a22f4264911713d6185c28a51178b322784276511187ea0eea885c8a3102e386c46a85c31e6600dc46b910b037a1b6c3e790cb10ca24cc4ff91110e0a323c54488bd222b165402251118b86443e2c980449c37205c36d88a30f9e2a4c5488a951456381c6928a5d19a61c146c98d851c3622f445f90cb05ba07a42cc8191125e25c47a1821e9e67205c36d88a30f9e443c46a8a93152a28ac52e8f330e09443e40b88a3221e205c3e79111222714e44325111806e205c36d88a30f9e296c52c8a571456349467e8cd30e0a364c45e88bf11ae0b74275819122162414881510f8db61f3c8658a5b14b228ac886cd250e0a22f427286690c0d442e40b87cf06160c046c291099466219a883c1c7022d441637b86f9148d440e2e19101837a314a87fc3a706160ea287ec26507f20a8287dc0cd069a0dea69cc60b0c1a069469c4c7b8dc631ea87cc011002600ea87bc69b1ab133ae1f18ceaa1eb20d43a650f38c5e43c62eb8d62a17f18ec31b8bf6a17b139430350b98a02399a823c69b11a940c634b8bee9ca702f40734ca191f2301a4a7c6870ce6301a0fbc94f15662e4424181f6956f3fac20c49c599420dea0fbcaef155a2cac22688af0692394c5c981f7138a2a4486488d71aa620344088817171e2e3455b8a87150226a44de8419083606dc4968081129626447f58cd706fe02b40c183dd01a53fae0f582d105612ade37a844d115e22fc3dd87cf17161d6455b41f7955a2cac22688af069223645498a91135234944df8df7117e42a420c841b030a1f543e7902d121e24bc324894b12e2267c0fb822119ae0dfc09890469ca72bbc5568b2b115e394c46c89c514e23eae7bb889c9ca711341a48a93152226a469289bf1bee22fc854841908361f543e78185121e24bc816894b12e219244cf81f704420de41bf83e5208d339e3528fb8959f07bc1104ab3929e3eac5598feb09060f6c56749c5889a22bc1a48d25137e37dc45f90a9138a106c3ea818520592b3e7298acf19cd394e1a48ce11ae6273c85e4acf959e11344578b4720622d2c3ac90bd13a2273c37689a91a4a335c45f820d1ca540c640b8f352195339e67390bf15153fae559848307b62d4c56a8b17089a22bc1a49031150e2a044d489bd19fa335c1bd84490832106c46b8d53041e032c05681b7061224dc040890721b6264460182b10c9a3faa818cb5315aa339e22688af1bee40c46734ab3a1722aca877c7cf10dd43b6372899e956711344578349162e2b545a9848311b22a4c5488d25137e37dc45f90410832106c1ed81850b3a24bc524892b13520d245598cd70fba083c3c78fc52059271634e869b089a22bc1a48df721521914335866d083624144e28c5315324322875c37b0196436a874c7cf10c9439e335866d1f19439654089d70c9d438e4e28a8aa1c322746788286a08f056c0aa80d2923324642a0494f929e411c47b8b94a1b30cac25e5047929e22bc1a490d911ee2c7c5ad8c2b0906110c1ed9046a1bf151486ec4d70059436e339860a927b24f435150d9929e23dc85c8c2aa1af13742e8852aa1730f6c85c4e6f843639ba824c8d51bc6205c60b494f915e0d247d58b9516562bbc5c98b911eee120c2218d5d11b2432446b8d53101a204440b8b8f171a1bd48248b8b0fd21ecc1538419129e2272824c443069222745388d73137e36bc20c841b042a08740db9048a1ab27fc02250d38d621ab47f250d19b7e42ce6cb8de2a08f411c85950cf991e264a866c031006a2c2c10d8284a197027c04e886ca19322bc24890c7903e235a697c7fd1a5d43167fb821b168d430e5158706a1831a1c305491f923e007a85dc6e313b542d6022806114053eae457834907b642d485d90c116362d5c2418faaa183227453d90bf923642f624190b2a1770f6c457834918522c5c56a8b530906110c44e8a7114de35cc4df8cfd089236bc1bd841b0832354c46b820f036e02b40c18309010224b462989031322256c1588fb702bd42d61ed90b5217322bc24190b3216f3e7c46c50b5915e3f046144fab9f56110c823c9d1139e27344d489bf19fa1124758841b208e1062859c4431f5142c6343901aa15f31645fc50ad8ce6406a7d5c4431f5542ae3af88a0a0b70d9482d50a9889e429e3eb88be9c3736143e78e1b19a54296181830d050d428e1ab841aa1431d64390509f849a3dba84ec6e7048e1cc284dc6072133136484bc5a1005942564f0890504323b8281cc75b20713fc61068ff0a127032c307509186020a1a847c67d0c154236070860aa0bf417c0ee502183ee4082818c3490cd21914305841b019640c2845c9a906f5411e6a988d7041e06dc1848c531022411a844c5a10cc9421e69289b29b1f363c6fb50859b1e0dea74bc82b0a163a5c6ac50839a4a4012840c32f0fae219a83fc0cb206d41f63b28d7ca0f7120c7cec4431f3941e628284e2a0ef11041bd50758c16416433150738ba21612830d0610cbd41c63f1871ea0df1b64398506d93120ac2835c7570dda1fcc390506998461b746084e31819638c2833c36520cb1bf444c50638ca2163c32a50618396199282fc92d12d141761368754a0b7099c1dd494d981625346065059832a)) (q (ReplayFast.packedGroup 6 0x26a488d8708a4b31d8c92bc2630e9949563ec8dcaa4a72cd4008800f0026299a928c8d71aa606c41818c529d7f2f5c75f8bc2a49f0094011870ca49b1d343a5851b04d600fa925c06114961f72924c7032235491e44e8ca31b7d491606e80e502ed45968b28662a4872ca40088013001e2862920c347078e0e9291ec1a101cd48d64078ba6a13f427c1d283a7049a03cc5b9509f97e2427c5e45155866224a275dcebb22a9434e75d90d2a1f33aec87c4d2f9d7634ba8b0cebb22c134e675d8d38a0473aec8114ff99d763fe27f2cebb1fc93d7e75d8f5e9eb33aec7ac4f659d763d92045cebb01153d5e75d8f5681133aec044403b9d7600ea046cebb011900f675d803c9e9f3aec7a7403f9d7600fa565cebb159504ae75d812a8d173aec3454ee59d763b9278fcebb1e3d1fee75d87fa8d033aec3404caf9d7632ba664cebb1991321e75d8c8680df3aec0374c819d763202633cebb18cd321675d8c84a45f06940cc843aa28b0f248a24e458b5a00b23fecebb0ffa28549178311246a1fec63388f71c8a298a91acebb246a3d3c534860b01c2286431c88f714c51ff675d9235245e023418887f31a5e1ff480d85f70c1648f491fc19b0dad48f675d808d245e1fa43fe8585062234bc91a80891e9e182c0ca866511da1b1291dc635144948e6456869711a9391672288ed14a148de31c8a18a46b2324917c68711ee233c9178a62a46716842c1519185d24642918c2ef068148be3058385245e28846b983df19c948be220834501960e1451083df06f548b60cb8174a4530b9c16451019d7648a2346c3cd068e1a3444e4fc58b724402722c01b148e204445587bb005e00e400e86dd1c8a378c46b81bd245a22748a08a7114ee288c6b68a4114ba1c1c38287951986219c0f5859309960c1c488808118a624dc4fe8991120615ac65a83571f8948b675d8a471156204446b847b007a00ec1e283c10912299a722cebb007e009c5498a9514562974382886509ca14ec722522b8dea1d52914c80d102e2b2c50b522787220e541ff823aa44b1a8424688daa447115c463474f8dea20d43a7522184963fd4398521f84320844639521d842a0d2c1be4d8f9b1e335a90dc1250c49486637a88492311485e45a86971f81485645f88890e0d484e0e38118a4231a5c6f1520f8ec6360a906c453043a0e02905c6bb0c5948263348d9aa40f056424081bea40b0cb410c8280a407110c1a48d04a403116c33688c0a3ff1a7446c51fd822a0f0a8fdc69f1ab147e630b801aa37f09c419091bea3ef208474851f5864e221a8f9c4e70dbe1c2202ac0e900a947c6456869711b139167228a24a1fb1d9c87e51ef84ca3b7c8f5829aa3db197c2ed87b0836306bc0d888d8a3d70c541a051e990e6239a8f3c31f04e14796519886ca3c70ccc22b8eeaa3c312f48efc8bf23bb34944e751db84860f0a8ecc80f10cd475e4ba8254a3a70c2c8e951d583e607a41bc51d385fe12f2822c6ef208947460558c72a39f119c1ca51cd81e60eaa85dc8a521753e962298fa4a397114c1bc91c985ae12f28e3c8a71b354716162843ea38725bc11051c18b861cba73dce7b139d46fe18c87b2a37b25dc12b51bb864612c28dcc2c5094210fa8dbc45709120d1c1e38a93153226a4705891b06f20e948dac27b2367115c25e51b1868e0f1c24380fb074d406610b90189b630f1c23e8db0a35f204474851ad8ece22828d5c8d91aa624f28d4c7cf118d469e84288be9dc7204477151a5904e24ca24bc497074e06ec46c51a38fb23f6c2cc88bca34302b40ae50a788ba429a8cfc49701de0e9a4e3c90f138d46763348608a337132c2b551998d7e197a8cbc89d133a29ba69ec24d07ae34f444e453990ca14e43975195878a0a6a8c9c81d0d3e236a0c4c4c3031212f28c8c4270591463e1958f1510cd463610e845306f1462e24a8f1511ad462616287b2a30f12241d24e71915e39c28c2c8a31b35460e2fa855ca303086c6eecddd113945fe0e8917d839610ea8bdc6df0dc224028bcc24d050145de45188171dd545d60ea86d6a2e70ccc54f51718a1a38b28b7c21b0666447c4e884bca2db22b4708516b8f9e006a8b4c77d1141459e4ce8a80a2cb174c33251638fb611644634e6d843a39b28b0c7ed0fd601ba8afc24d0dca0ea407c8906a2bb10048adc0e30721456603580691011455e288851318a94556236846f00dd452e179914aa2a705ac33251518bea156a8a7c4d70a5d45362fc899ea297065c23c514985d610f28a3c43905d210fa8a2c34708ae34128a1c4471f054506432913f99ee227289ec1c10dad44ee18281f1055d44e6720843d06363c6289bc2350e4144d6199886ca267115c1ed821b223d44c636c912fa17a1c1274cc489068e3a647a151238f9e0ccc5488a951a4a2974891886ea25b1b744088705225737ac894cd6d14b1425602290951401449e22d81db098944961d390ff090e24ca891c7cf117e116422d8447117a44842ca807d0b6a16dc2dd85b9205a36ac6f585f912aa296c52c8a0b13b219540ae80b30c49448645f88bd08b611642ca90b4a23f28ac4d4911d8e0e446e44883788caf436c33990590cc6195c3325119893e10da88bc58d09d9433e8678704a2171b841a5899e9fa3090c7324f338dea3f4270dc45d0fb622fa4f5c6e10696276a30bc8a30f9e) (q (ReplayFast.packedGroup 6 0x22745388d6d1ae61c1438487bb0436233c596844106f60d241a38b39166a32cc2ad862f1682104c5b0849f1baf0f0c14a83bc99674a8c5a48087010a020c0318b5d1d02182c6f684db12261bf418880dd20761b644938b590dea2d3427280d916520f9444e8a711ada1c2410d8b2d00ca08fc0339293014a028428285451d8e090c14f491396a2019c9518ded252613945a480a70142244c5a08cb30ab614142908b4d1bae2d5440787bd1301375e951892716b2019c6f69293014e02842ad8521169a14146eb8c9b14ee37ec44e4dd780c62d7436c8dd69967244c5a08b5100c62d749518e810c16019c6f6929309b613942a2862f017a32cc18881ff040a380403188f916b9244e5a88ded09b613944938b592546018c5ae841316c2244c6fc86ff03fe08144758e01a5462d244938b59014a02845aa8781232a491a6fcc91325462d244938b5900ce37b494984e525121d845388b551ada36fa489c92716b2104c5b0861300ce4a8c6f6929309b613945a4806316ba38044758913248e2d526f6c06316ba3a043034dd79ba6375a6d3c1d9097d018e74180629b3b05cc21e4063814e028c03186d692171f1438340639b3a2d54031890b16c2228c3498da714de33f446a880d0c0e029c052806725261c4438a88869b4f249c5ac8a73113936760318b3d124e2d644858b6108262d0434980a301423a345498d5f113a18ec1e28b29029638fc749406380c62d444938b5912162d843498607203613945a487c521a22d54539889d1907328c898406392162d8437a86ef0dfa1bec5a68b490622185c5aa890b16c2228c4938b590d2622dc03280630c1629cc05f80dd113a11e45378e1f1a91242e30386af12152b963e792950e09242e5728b491b3a249c5ac8b4109b6139444b86d90f9e1c146478a77113a18e41e2860b1652242c06c831111c608141dd4ae5924e2d645a084db014e028437687111e9a18d46f649279d06029c05280a1010a020c032808700ce181c30584db019623ec5aa92a3169200b449386f50df232cc3b28aa716a203742ad83c5207608fc3a3928f053e2cb4737821b1b4d249e0338e830c0e136c951802d169223ec5aa860b0196139436c80a7014202140418087169a249c37e831101b20374594903b1bf22d845728e8d152628ac4d48e0707ba3a246c6821b190537e64748b5d07ba1f3c22b87051462323c4d78a8906f6223462e4927a5462d2447d8b55169a019c741860709b600b42728b511bf21ef4407892716c223a45ae88a51e46323c6b68a8914b231746f58b311aae2cb2493c8fb16aa203c9518b490f7a019c741860709b600b405380a115ca378c5498a951c0e29744938deb1907141464152a39d06181c26d860b010e1bb4379901b0a5a0c4459e80d9017a2ca4317863716814a868ee84bea53f23dc4788b5d0c2e2d82746ce8d1bc623545a888af16721bf437d8311112e0214041808711aa236c456847b168a05cc7478664a53b05cc332529b94b24a666928e5ea52f382446b5295991e2a2445e529389b600b2948c4db1c894a3e03286f90dda0dbc11f86f5010a0b2c7418b491966225c36c8441014a02840418067251e2d7446787bb100a23d4475887b16b20f7c221918116722cb421b829f04ca12c2947c8970882113459c843d017e182a28bc5f90a2e47c263ac0c51131242e05180a101064a32209c413169a18d459e890b16923a0c63a498588ae469a485c75b13090d664858358a51b05340a580bd023d2b9605380a31e59244e05280a3014202140418087078a244c594814b029a02f408f80e3062209ac81d82a307c62cb2209c8d10c26029c0518083010e18d459e8ae5169242b436284130dad31d630992890c7218d45948b3d18ea2cc4912c0e30c1531d646880870106028c05386d70d8a29c46b98d6d014a02841ef8c7516ba423c30380cb01b2139427883111d12083410d8b2d0ed2097c14f4e898e1222441be4ae5a5123a0c44d8ae51d122cc28a7c55b229e1572744c60b01c618e45944cb989ba1ec2572ca6f19fa29dc64d8a711ada1b6c30980a70146028463a8b5d1d0223e436b8b550d26205c6c688db0a0a143465c8489167a13942ad8709042a2b9263ac36f14de33f45388d2511a2029c051808300ca018c04388b71146115c7a191851b8611e43dd866916a21b5c34986c51aa2235446c8b35101a11ec2418e1f16723a2432e843702e631d43d84ae594de33f453b8c9b0e521c0457280a70146025c74088f90dae2d543c08693102e36146c6827911b64894289848b251702044bc8254a513028c05080850106021c44e83c50c722ca40a680e3250f0f7c81d52858fd613dc3d885d909c54a0e1ae835b2503111c5d8527f88ce0d7421b527d8f7a1e5284bcc4d212d29fe1998a7f177a2f1440784831d2249ee54c9279923612f28f3c3bf23ce0ef282ac47d069e2a7c82a8418a4ef0b1c3db526f87260e3c0d0926ea4eb0d741c7927388c61194037527186be1bcc1c9838f0e421c8c0d085ad24df0bdc037526d9222295249ac6fd0f460bd449a8ee4a4d7128442688e6a18f0c0486352698ece341a933c8bd11821f542288daaa4cb0ffc2008048a4c7268c54b52618666227467b8866a4bf1bbc37a8bb90c2e2eea92ec5af034a01ba7e1c5ff1f853de632a864f036a06147bc525b9456) (ReplayFast.packedGroup 6 0x395e1b1849f077539361ad810d07e60efa71fc01501cd38ce454844d234d38be22391729c2f038c701c3fd0725380622688be9bf712249204df985ba0b641404dd186c6368a6ddc20304dd34461218d1099d31d644504ce3888e4a3c8ee9172938f07ec11d4461938e118266eccdd0aad30e616387b296c322243824b5d81c60e525acc457043644cc543921516ab323c5a8ca7711392d3612e83ba969311f46e84b4187fa038c7954b3d897e1314180833496730d1c1d44b358dc207a43834b31a4da20ca596cdbb04a92ca64168f410616029a551cd6d0e0928e600b80e6923b38ec46b47919ae60e02188c2db05c21312094c2d90669029e36d873081470d6c88840a18f8a1b746e18707088208341c7409783f208ea043c3e9113902163e98daa81070f3c24486db049a28e4398406790223cd46f54065849a28da031c4dd0a5900a605380a3012e2a8c7008b5d1d0600a459e86d70d2601945ac88f111f638cc5b08b551692228c30b8b4d1c2e2d040318b351aa22a448918d25165a31746ab8b3080c7029c0148b3d00ca2d644788e0116ba38cc5a48b6111f62d5430b8b4d01421d942ae84f100c633a444c406581463a0c05386d70106021c0428b611c7e1b146fd8029167a3a0c05180a70dae0214043808316c238fc362901b169238045ae88a30d26019428286270a422d34763889d048629bc67e8d511e92236459a8b3908f63a9a032c06516aa00a459e8e83014e02140438b611c7e406c5a48e0116ba018c05080670aae2c342ad84e50b06393443d8873113a29c46b687050f8a380a032c029167a3a0c05180a70dae0214043808316c238fc362901b169238045ae88a30d260284032806710ba185c44e880b169a29bc2908cfd161a23542c1891c810b38045ae80a31d06029c36b869300c602840428083010e23cc95786a916aa2d143c888a70bf20c442828129113a29c45378d251ae6281c312863901d22ca40a280cb01c640ec22b8c5d18b60e045a484138f76325a094c79111e62d540518e83014e00a459e86d70d52237c7008063010e019c27284ff09e204a2188c79111e62d540518e83014e00a459e86d70d52237c70080630142021c0338557161a139427f81298b062d24561924716a102960c584be805338045ae802916b20c4459c88a91d06029c05186d70d2602945498f49257a2d82052c02916b21e446b040299c022d741888b39088e22a474180a7014623c436b8b610d26120c209860b014a2cd4590834f15262a644d48e0b123600a496183a7025212fa014cb35010a020c032808700ce00a41e3903a814b104c1888b3911e22d8424180a31d06029c36b869311f62d547008b5d088e22a41cc8c391c5e2cb40528333216e12f2209c311167223c45b0848301463a0c05386d70d2623ec5aa8e0116ba111c45488d91532246c2098c39165a0ccc7ce84bd1662029472b8b28987323ec5aa8ce307f22d3452f929e88270c4459c88f116c2120c0518e83014e1b5c3498e0116ba22a446c8a931c1626a404380830c261b1486d80cb088e021459a834f08263e6481d4413966a01940338e57005246545944311a57e38045ae80850106021c2098b5911f62d5418883c5014a2ca472b903b11420f1c1ed92a5166902960528c388623028c74180a70dae1a4c7008b5d11460c440428083010e182c06588d5152626a46fc8b352582018c73052a5965a338c3b992a4a53f4a7c5a452c3810e02140418b291cae40ec7418e2f0c160d1c78244139c022d7445183111d06029c0518413168237ec36b86931ae14b0681d8da988ae29d61a3837a94e738d47a1431186222d445398b5911e223ec6d44a7386222d4474180a701461b5c349863516824abc6fd8b61113a38045ae88a500c629bc67e8d511d4a2cd2188c31114e60c4447d8b591c022d744798b6100c622745388d2514ea1eec7a18e61166129d64068a750a62018c3d890971d06181a53ac31111f62d644798b61101a3a0c04387e31c7e29d4303431186224afe5b088f116b24af631a92aea52b063c8164311901a3a0c7008063014e028c041808711a21b5c18886c521b6181c44c80c115ae4a52188c0a31d06029c36b80630d4a0c4444c4aed8cda19ac48243119d063804031808700ce2bb41b5860706222b5e27c8ad6a577216c3d952b99236131295bd1b71aa14ad61fd88a0a5670f4c1d5515586564552958c7d70662219a957c0a701462d0474192ad8d5e1b5a052c0a501420f141f383dd165a2cc46718b4d0c2e2d2411a877305494aae40f84951e814aa61178394a54f12340df52a596924a7c5a64aa180820f9c55052a39146235294ac36906214a3e4548447117d3cb622c84bc9d0316e42e388649c03029c0518e8111ee23b45ac8f2d1c014a264088e70a32b12246464f4d8b02197a624c75d18913a4e19984c49d1b33fc7484e3f814e028c71f86d69c0338045b04e3f8d4a104c5a04e1f99fa31b446c888d1919380674080a70146021404180870dae104c5a086a5168a22b46fd889d14de33f46a888d9166a120c59c8df986c6018c44c4ded89be14b2659c4df0a5d249e16d84bc92271eec43088cf088212f2031c92716b24a8c5a4806316ba3a0444b86d9014e02840428083010e019c6f684e509b64a4c30580cb12261bf418880bd01b20374594903b07ca))))) (q (q (q (ReplayFast.packedGroup 6 0x314c5769266a0db11f483653bf858600429dec1d5097d4eee3719196a77309ac12e87869103220436b53b7887a07240bb53b58bde1b5a9d9c1e50dad4ec623593af88d201ba9d6c56312514eae1c78e2507294ea636e8dc30f8a2452689c50d0d2e2f72493c8d71aa6344a170c2e1124d472616e91c8a74f0f3c1a88245230d4e960bb806f039211a49d1c2bb086d4e8641c883b001d4e7e9cf86fb0dfa284a9cfc7b10f6e0c7441c902a926b03643054029805224d292ec02924b949960149264a4df00a49375275805249d2938c02924e13aee0148ebaa1a700a486950f9805243e2697c0291a5d458601491609a7300a469c4ff980523fe27afc0291ebd3d660148f589ecb00a47b24f5780523d5a008c0290021003e014800e802700a40094f6b80523daa095c02902553b360148ecc8d1700a43454ee580523b9278fc0291e3d1fee01487fa8d0300a43404cc180523302657c029195d33260148cc8809300a4024404b8052012a281c0290a0501be014806e990300a46404c678052319a642c02919094e761268c7198e222729cdc761107e4e6628f8752a72f301c8f88c328cff00a47f2800f0026004401f87528cf700a433f867b00dd067e071819f0c154e561ef889ca7270d241ef9196a6f30fcc0719378a72324ac0a8893692171b74485538f85e608fa9b3c3631a2a1abc089811511ce18a42ec92d326ce0c7421f819702ed4e361fb8fa6a7170f7487d538985ea0e52814c029002640a29c2c029270a1b0c360800ea70f240c482834b1f494e1601486c30d8200447b58a62a70700a43458806a70316b42d7860ea6ff00a411a91370e4616b4937537d891230b208ec62702394dee66a8c6d269622441d4506d87a641b444e5273805249ca9bcd15b07264dde17981a508ed4dd617b82f5072d4dce8ee928e928f251c4b2537188fa41b29b7c02918ce1eca815c029002640aa961c029077e1d44961874ca6db3b9c432536b8c5a4da605e8116a6cf128421b831d11cd3c860e88f2094630f2412686db04361c245138a3118da261c4d783a5050212cc1bc5365912e1d445849363864209ba9b0c0290d0a1a24037535f9c12029a9aec67b0cc94d6e24488daa6b34d5c61988a718114d5e45188ad180d4d5661588a318594d4e3db87b1063a0b229a8c0290022003c0098a0ea69f1ec49a787b4993f0f4c64f534f8dfa0c6c164534d805213fc80d871f0e462b9c2d782f500dd4d2e1268732a693174426e8582a68f00642be82caa68b00a42bc806f0cf205943314cdf8ed2337a9a1c11307854d061148f5ca67f0dac1b48a20a67b023c049933b8a564ce600b8118a66f214447352d5838e4b5299ac87d0dad4cce10682f8a663066c0f2532f8f7e2e9a996c7570e994cae3ad874ca6530afc3d95327862a221a992c6ad1f714c8e31c863b173e2e74990c6ad263f1474314531d90422e9a98dc3d917314c662fa86d6a62f33f48f8531592e625aa989d30b17394c461268251043d4c3e22c83310979231e53d891b14e2349422d80a5118d4c366d5892b126625bc535918ea61718d45cf506d94f6246c5378c6d14e226fc69288a9088e0d3c69a928f21523dbc20d84190b3a06143df8dab23a607c483651a18ca6193c0db91a0822304440445309839a0322081c10301114c1e52e8866a60b228c71c8eaaa607185c5d4530185ca0cfa97fce7101fe4a3a97ec25f05414bee136874ca5f3276c54888dca5ef229471c8eaca5eb0bcc21b41f583ea0ac2979c82113014bc601485810af205ac0b9806f126a022a977c8f1175d4bb694792eb81fe3d22974c26904153c0e36e8f02a5cf14344c052e597360d3c5cc52e38b4616126e3c3c71b8d4b868b388bca5bf2f4c5e68b83179e4a445d852dd979a086c5c14af595ea2e0296dc3c707b62e0296cc1cd09514b5e5e987cf17994b560618174a5a700a400790f8a5a31b6c3825235975248d45d252cf858210da966c10b0c594b2e13083baa593068423c52c780520044009800f14c94b163dd87b115f14b0e0e68502a5830c847f2c0291fc94afe01486c31ed600440079253007a00ec1e152918f9e4512559c279156544b63de912c8adf1bec2b7519587a24652791c78b1e453abe1e58eae9cdb1f247364adf86ce2b7a42ac029032a01ba429c8530126215284ac09f212945be1ed916ea50b1f3c775521f8046487a8abc03722ad07de1b781f6a08322a48204f9791563e5a7d9c0351f6515be2b792849d330f1c74c518187c6460256bc4db15ad3ef65668fbc9ee3103c7b8527d8dba49f27a4c8af1e91480e1ed92029f4b0f6c7d250b98fea42e2854c8a921510036268800c9f6f22c47db4dd38dc6374a700c8a91c01496642092589f8b027c7e250f7915a43da881c03722053d6e37c8f5a964322bc5904edd915e3b7293bc6fd24ed4466422922aa22f132c88b502186c6446216ac2d520413e463788f90a00f0c6480340638ba2018a38ac715252146461039190a45307ec91451078186441a882c6f522094af62ac85cb0ab94abe0148011001e004c50b49a7934e4a92909c0c324254a96014800f00260044565529f9726099460d4d7b805235ea7f2c0111fc949b61fd8f3ca42b123c7b7511188ae38a61e38e28a16f122412692409f331dbc89b4f3586d22262753c0cd06f93a0e02083e70511) (ReplayFast.packedGroup 6 0x365c79154f18e12365c8fb5025a04a308aa77cc0d1042302aa76d4b711ad53ae6198c31172e30547a39181175d04961b48ca502494f1612693c4a9d30ffc93354e787fe0e3a979caf9185a30646108c0f17ea537c9794a31982630745ca8bc3175a0d1c51854e5972e305460f8baf25222f12a6ed4dd17f5538e5f48bf929c318dc5bd54df983214345f254dd97d6536e31b8b7ca9b309d410554d791564f12a6aceb5181a1b8c60554b7914622946134125824a00648b294cb0ae21974a5b802ca9a730845c88c0f18522ea436e9180a9a31be444c54cf91b253366cb8704a9971a9c32f54c9985630cc61290d11825531e45188d8a98b2fbc5fa8dbf17e504961b48ca50d7a53140928369002a4594218842502d6197c44c857103fe4a4c3be93e4a98b197c2b894c3a762233a092c369194a0492a60c635173952f61a383a4a9730f7c1a3939c824b04942129164990752f45d541258d7a197c35e849f06d2024423d84e50ae215fc2e4916521b610c444c86d72662215407186f903fe075417c8327297252f40928c2b184a304c1ef9246824b2be409288a5181a320c9ca41258db252fc6479131177204941ef84c2a97f2a2462d54bd97322ea45d38ba329770f4c92354b99756306c6118c11185230bc22b880f114a4a12a5bc57106d200543318431084a05ac46788fd0ee21df444c81ff27c9440688088171022441450b54b5878a0f341df9252a967022c044808d205200fc01d862f296318d453454af9146219c43288bf1d5617940c882d9205952b62ca902ca95705ac0d0843ca95330ec1d251f9a3f22852a53c5af0f61529603785791ead528e0e681c7087d52860e380c3023d527e0a68a5f0099527610d83db0509526e053949999f22272a4bc76d1b2152565208a34a9271bb4a48c62f0c5a175c6f6548f849620964128730a91b1ac4356943d802250f28e7c35d239d522e8b28eb30cc94fa69f48394a1d730c41e68441113a29c46b990eaa913089c97e54878b4e17daa42c3df1c6a3172a41c84511cd520644c835f06c200faa21c6ed04be510aa3fc6ed0e961d543ae826ea8fb0d841af944ca8f73104071860b0b561a2c75d947984620e5aa3bc6290c5a14a4a3ac10b25a551ce3aa87530dda1e22a38c6ed0eba1d327c4c1551f1151be1f48fa8a8031484a004179832e05e2a36c105081951ae1b383650ff951a625386b511cd519e3df91e2a8a71bb43ad934ca89339bc3de912aa847072c1b1843f1e420ba416552bfa8461b0c36088e311be50dc95f8897254950de36186c1286e09b4a24889706ca51343aa544984da0f0ca2486271eb550de1b3800f04da4d0aa11d423002a50dca2984a5094e5092a29d43706ce239c3a49342a847508c473944b1a8e51343195423894a129c4709423284a519c04686f728a60ee43aa5467a1f2506aa32d0e30835518e1b28088a8c3136c303545f84c20f0aa2ec60d15ce039aa2dc261078151663b4851b18c151461fb9450a8af1b243035455a6c2182ca0480e6a8a7004c2918f6aa733213c9cc5451894e513e08483c0a89b149c01f544b822a4fdaa24d1fd07864d0c9fb9405288200ea8fec4a723f9511e22b84bea88b0fdc0268144a87f50eca1f4c498dda3122a21c75d0ea151062938754a87f07442ed8323287b003c0098a50a877176c0e88323002150e68e4832d051150de0898632a86b212442392d2a86720fc42092d2a86325bc495542f9a660a1aa16c6c3022a1d243195279a4f22a2aa15c35b07e23b7aa14c1d91251509e1998eeaa84b149c294800f007d508e13586f90022213c79b5421833a0792a0fc013001e0044534541d86b60fc49f3541b8cfe4a9439c8632a83329dc983c7bf260d505e1368ff90c6550563dd9008a82701242ad541185460a841768340a81f0d6c1f892caa81b01bca05c5010c0d5026035819b280f17dc36b54058df21bdc01d54038e9a09b44d354018ed21d4a9ffc5cb0a554ff69b0860aa7f708bc1c953f984da12941dd53f7909e214496953f594ba21ba9f9c23724de1c927b5cf6b0c654fc628e862aa7df127c47353458d564d129f6c83b0676221a98ac1e9060a0b4498a53eb840607f414f53e986c20d7c52851a5905246929f3c265077d4f96049809100de05dc2bf93e30686200417c53e3910621ec17c53e18c16181c0d085ad00dd4f7e331865f02d615e40374125868e115c1e389d113520dec1bc89cf1a4a382c48d8b0b15922d1c62d8d9b05be16740c7892b00c2252450e88950162034c092866f075247547e1531584ae4c5411051d19146122439586e523a1412e22b88a313a22a1c54991b3097e3d0c6cd82db24a2062c82553dd8f722a3c80353db897a4f666bb8378a7af0fec1fc80489e3b11a478e53d58efa4f4e1fc88a0a7a30fc41ad926ea79f0fac1e98b66a79b0fac5ba53cb916622c45e551d188ae0f1c1a388d715262a4454c89a91c16349448d83a5074e366c62d91cb06f647540c7859d23a14f260f084a70212074a9e3c2290e454f1641087ab1b994f0e15387b2a783349469a5267844e0e3a7cac74d1f2a1d42873c8b5088e120c69a928f097e12f4335866d05c224149284aed916a29c45378d2519fa432457690e7103a411a873c493215222d4873893324cd2bb65378cfd219229c469290a9116a23646a9869d1266)) (q (ReplayFast.packedGroup 6 0x46dc5d455a7a9ca30b2a63c8fd0ef628c4a638c3117562e4c5e092b791464adaa63d51914de33f4a6395a597f6568e31c8b7ca46f54bc84b80c7024a3d3464893df0cc6197c0458a15011a00ec01f82bf084a426446792c70c5629a4ad18a512b4a1ecc37a92af0c2e006c3bb877b20524f8c11e9225246d5696045808d2b4221cc47e55a3824a031c84b8c911e9a022c046952f0cc6109446792c7007e4f7c15f803d09ca127c88c9253255e1b6cad195a5191e29dc6a688f114c5569689887090f9e08349f1801aab4723843d955a18eee1d9442d55818f6a10c433254cf864631340455097a12e54bc06387112a16533aaa0c00f2b29425e84b952f299f12bca9788e3269f55043315097824a031ca97832306360c54a85934f189a425c44b8579011624d4305950301ba198c34988e3299e1df411e88f72b01533e30580bd01ba032c18f847b299e233c22084ab077e0f14acd959f97aa30c45d58f49069256768458a92ab37565c44e8a7114de35cc67e88d9111a22bcaccc37b1735565e5ec8baf113a0d244e254cfa99e12aaa66cc11186230bca668c1aa99f02f406e831506360c7c1df9581052e10329a7c3231eda4d3a063d4cf018e1c44a45842f113156560468a630c6a1a94a0f55939c1247da884c333101e1efc884556b992255ac32f5591801e174c94e523ba47629a2a96cbd5184630bc614952d1755563e6189561113956363c68418ab1730945e18c1d1d362e52ac4c8592549561e534923b14c555f6abe8bd6a01f403c5d75583979e205c5e95569a5a6358c319550797aa30c40fb8baa818f541c06384af01263accac195690cc956165ea8bab0692106aac1d507018e12bc09283150636533c38d84f90a02022c305958181ba036c23982f900dd55fe5eb8c332afb07dc5d6557b979207dc5cf55799862308c5f38bf7183647dc2868e091ba555de5e887bf17a555d661387bf1859031ea678711024a238c0635573979255c631c8b68aa0f02447599506aadb0d24221841aaa87024c25440c79132198c32f80c72ad5533eaa18125291605ccab5865f084a233c217952f299e55b4258808b2adf136c44c556d8d52197aa67c69308f6139424d849f29e21a9ca1e8013258e291ca678a14aad73acc26c808caad3540c847556789ea01baab2cbfb17d618d4618556386b60e4a96ed2dd17354c7698e8ba4aac32f141e68baea99f1b743e294ceaabf1adcaaec013001e3d3aaadc62d2ab318a496981130a4600faaabc5452a9d5556a459553aa06436aaa8d5410cc1553e26b852aaa9b030c08c554b984a208460e554997de18dc5b8516f88ae45baaa3cbd1179a2f549238bd2aa8b0ff41c85543a9160724aa0d5030c1554fe007801aaa7b1a9c009553b849a31eaa84c3df078e2f028a2cc27185a45145fd8c1f17d6289c66a91709e0753c4a84914511b22a4c6af889d1e0554de0cb92d4aa4f549c45788ab17a1549e5ec88b3184d36fe60a8c271b7e30b2a81c0bf2a05548e7a98bd7116630926decc13184a36f4615552195f222faa66c6171851451679f8c329b2f2f5c5d68aa517293526035806d08ed0496092952f0022549c6cb95231a91365e379871b2a413526a9381252a5e0044250948b084a233c759865f0d260da424d847b09ca3524a688d9729aa53c48a287792a6e304c6198c25185623643de94ccaa6f2be4a7688d915262a445158d250e0a22fca88c457174553b660a8baf185a3cfc6278c5ca28b53c4518914511b254545498a2b29f5451660a8baf178a2e5c60f8f4722894cce11582f89b2f227c5824d49aa4e522c21288cf024a3acc32f869302d654bc008849b09420c5418d847b09ca54dc6cb8d49244a4ccca88877f09f601bc11282f8a66754ec27284fb0ef601bc99994ecaa7713946cb94f10d261a94a9588d9152630dca9ccd5f1a9b0f4c44e4d49a9e235246a68c329a934f3ca8c950914de352479f5537aa4e54d61b494d09a9b3534a8c5527824a54bca938010aa672f9c5fb863716f154c65f4863517f154be0e881c90cc5549ea91808f002a549aa96c7bf1c0154ae5f595298c6a2feaa93c60b2a06522aa8dcaf92a36304aa92ca2b1215548e37e950aaa430da418f951f8582082aa8ec4a109460042a88d4f129aa5444a8a88d9152628ac3828af92a3730943de8c2aaa334f3c44e5517986252ee60a8c27185a52ec5e255159716302c6068bb923ee544e7048e9aaa232e5c6198c1f184e30b45e28f3f049a289c66a8c7aa9e352dca78550f810e2e5aa86cb15115e2f5aa85c32306361ecaa78d4f11865365e6cb8c30aa13289c6478cfd14ee236444e8c30aa0f07440e48660aa0706540ba4125824a540ca82c091012612baa81c1250122005435e865f22ca17240ba81930dad361e1a48d86aa032e945cf8ba722e22e72a7fc6e30e6153f631b8b68a7cb1514314412586d23294092801927ca1ddc01685a1299553eea6a94f4a9f330345f78c0b17be53de2868dd2a9eb1c247918ba704362e3a9f2c6a727c953ce7ba889c9e07308c6088f03185d53c645188ab18494f960929165084a233c479816b0862006400a847b09ca197c2b8857f005a01bc3b0877b27ca083411594eda9aa53ac6cb8f7729da304c61294f1183953b6a6a889d14e229bc6b68cfd0e1253bca764d979846304460d8c2f23ee) (ReplayFast.packedGroup 6 0x2efaaccc3331715565e1a78bc09f83597c33e8fc120c242642a786ab227a198a4e2c9c511393f06b2f867d1f82031cb329653119e4d3c22086930d4e436c0659613034215e484c806f1d76154c17782f305d258ec3c0959f2c2e4dbcb3388971bae4b94acb8bd518622eac7b895092b39565e972966b126a4f3cacc959b2b2e120cac1559f901a4b0414d83c52b3e5666acb889d1ae229c444688af1ae65662b1dd65f0cfa233cb32934f21b6584c2bc8ebb0d4e1104b1d9659001e00449a8903b205240ac6758a14acd7299c5109669a72a0f4c4e25667817a00eab32d65f0cfa5776b0095dcacc7102c555566197722ef48688bbeacbf3f04b2988fcacbb18e45b25619acb615e4b0b87b305725862b2dc7b1063a1edab2cc6f51092585c3d982b92c32182ab2bc3cd07ca2d9ab2acbcd0bce2ee2b29c6730d52579c331854f0dae07049a75651aca2205c5df8b2117a559465e78b21177547e600792c7255e00448fc943cac9f0ae4045964d84b6082ab25cbbf17520f341bd5647801e591ab24d6170115591e96392af0022285400d87cf25a15916112820aac87023c42d946cac1b197c2bf860b269e5834b20c08f10b558fe42682b90f65518e1b39462ac7b1f3c700563b8ed23cc437a9099005a579c3d8935d00d621240e595deac73520c37a8f310d7e237c88c87b306324a9287cd54d21f158de6278e00aa9b09841dd83c307ee5532b1ac85104c61d52b19c6a92c63239cb13865eac5f08c41c7562d8d4a18a2b15cbb90c2e2efab14d509190557eeafd95dcac4f1754759562585d20e52b11c6a700213f0647c8fc0ac4312245d8561f889a107ab0dc62f017a3d3ab0bc6fd2c174efc3d94fc18ce63f04ae785a12c13584c30555eda0c215e4a3695b58d56198aa36c16502de582c037539d87860eeca36803a9f8357b4b0885531f824e74b0490610f52182c71286ab0cc6065405f92d50382052cada80e6ac134e74af6961109f65824305539d9f8257b4b088761273a203441d93a11072004481592af2052494c50a83e92c1f0934a4d539dabda58443b088f31f82414c06384fb0c164d3cb0986930afe585cb0d86fd0f5e4e74b07827300de0ce41924fc1abda584427d860b1f8221ccb04561d9c1239c2b04c6ab2c1958166518cf29f8357b4b0888f32c12031c30596130afe13ec9a786931f82585cb0d84730dfa1ebcb02823d27c601ba7e0c83b274250f481593511f8240a2b0dc7b32c2e4efcb0c82b92c1e4b1ab0cc06f0592036c045561781ca03740378fe914a2284c5078a631f8354347e056158c5e226408986fd0075584e32f95ff0cc9584684c8785106a37f2b07c00f20564d44814903b142a111c675560d8cc64d3c42a80bf2c173fa4044539d8c16038407280db16024b9450b8a13141e298c533847d273958261ad836506ce28845328a13142a283c2238ceb14c5581630580e101ca036c2069604ac0f11f45e152e59d724b92b02c3bd077600ec13392d2ac07086c5c05601a916423caffc1cb2a0557b6af686732bf557f65b6863516d557ee3538eb30d56554c33255f984da0f0a87cc00f21f23f941e155f787a654245cc55f597ae123c5e155f38c3e276aaf8cbd7183a30945e188210bcd57be5dc8bbd1ec22c92af6c6732bb957ae33086d703825542af4c4831799579e84c802d0b56197aaf2c48317ad578e2418bd0abc3086c5d655df801e05d2829cbd7185e2e545e183d708fa414aaeec65f269e024475955dba11223047568ec4abb3576440b8811182d576660c88211841575ea6a8a87151228ac5228705181a303c60588a51e89571e1ae95c6abab1dac3bb802caba70c6c18a82f8aba30afc3db55cf8ede1dec01655cd98b227d435b92d2ab9722641b583691e9d3fb67f68beeab93441c31555c786d208f2ae2cbf9175a2f0c7578b7aab871ae4314523786ba48daae0c1cd25a556fe5de87bf177d56f640791e2aaf755ec5fd50979152111c84b8df6ab772f546fb8baaab731c44798875d19122114aab8dbb0ea956de1eb939cab6b226458e83610111049600b8581024956ce1af83611e9d56c65d48e5f174d56be6bd8754ab5b20343aa558187e2558aaafc3a7179203cc5b45501aa022ea2a67cc2517d22fe460e91711855531e105808aa87f2e4c614946717554a1e1f99562a1c707340e4808906ce032284bd0e30831414e5eb8bc3183a30bc8298b94a11334d45e640c78ce6031a472c2650ea904963338199039205d2063c125018e425c84487112a1613e4a9784ff11ca4a1cac8808d144a55043b5875910b650fa472d28711ca50fe3d9842d11314a1e331842f1b4548de9398394a113425c91b88cf08d211ac212908900dd48dea67952f212e48dca639591018e049423d943f09e228540468a5114ca557c53492870eee1d9400d8617255d4a1e5288a6511460234349902911b22a4c6af889d0c7228649129286a87f54bcac8869308f64264ac08665101a176ca1f843100264b1c45187b7144a1b6437a92af11ba2a4c7038da52b573d3ca0f54cf91c648daa63d2370d2654bc84b80c7024a11ec272832309420c6c24d950b2432533cac0889702e615e484c843d0a8a24d422092730c164da406d862f00de11a4a6387770efa28c4ad388a311b22a4469288bf2b521f3c92f8ba3236e2e2aad4cbbf1722))) (q (q (ReplayFast.packedGroup 6 0x13ec3bb927300de4e8cb354faf8a0248da534d3a300dd286630580dd244a0ae465480c72d5e3ebc50c876121323dc4b5495fd14c5286606382b919523ebc30596af01ba286484c87892bce41843538a69296752cc5124a6986ba1be4113825f2a3d28667d7860b01ba0394912835d09f649cc03784371c820adc15d81712b9a298c50c863914d13ebe30596af01ba4894b588faf21321e1402595e720c23dc4353958706ba089c00882c104b60cec21b838905353ebe30596b101ba0394912835d09f61dec479927300de10dc15f82bb29e2298c523956b1432285c5098a510d260fb47d756b1ad5e0374072835d0efe13ec939806f086e0afc15d966b0d5255aab57c35d2d5b1c4444c56ab841a1c32b54c35d29a13c8e7918c4f1b855a5e6088b8b29de5a5ab53c01104ce547ab2fc1712cbd533e5498e07299d5a966139575101e509aa8fd51f00215a8e4518d70ad432f8431a8bf0ad2f0fa46b8568f906e5292b39c7b12cb6216a82dcc3717810ae615c88f720b559ae045808d011247e2b32cc1d182630ac5ca8bc32c1b205c04153b38c2e2f328a1d1431865416e15c93b30ce6436c82d8765240555560fb8ba2a5bf09b41dd505b857223ec86d93b30ce6416c901d0992c25416e86d86732d3659cc9d982b90efa5a5c901950d09f6436c33980c72c1a59aca65869323f2416c6f2968f1526382caaa92dea0b7227cb32905b112e5a7eb3391e6a40730545ec8c33183e30b45cb9203175d5a5e86d80dd276619cc27d96732d3659aca658b1d011647e29d9d3b311ee0ae29d9c67327655a3e9728bd7183a30ac5ca8bad178657d412688170bce0f24707564383ee2ea45d28b7f16ca2e64126881707aa123c70785e6abe32dfc7098b98a7674ecc28082b90ee21dcc3ac876b0e361c44b3996432a465a5cb4795f118655a3e8a1968f03ee111c5d4969d974a2dfc7c18b98ad37584ca458eb32d330244a815697857259cc388876b0ee64eccb32568f97062f3c5ec8bd317362f4440b9466ac8747b4296962d2cca4b948f684730c16590c3318693113203041b682070f66216c18b82f900de0384b478c1d172a30cc5e1824d15fa5434708568f962a55ec8a18de51526382caaa94fd178d55560fb8ba516fe3b0c5cc53b385721d643b587112ce64ecc7219554aaa317dc04885cd2aa1555683095549c87596c8f68e42a7670ae4388876b0eb23a143b9968f1d6602442e985c90c16489407293b2a2872f6460f8c2d172e450c5e2568f95c62c74b4752dfa5be2e6ab4acc4f0e09338e3e78ce2ad27421c69a569186b60fd4ab1889903fe2aaab47ca13141e006c5338a1722862992901c7cf24055a361999284ace723c415c52eba5d634d2b27c6290a0a374aaeecb15118154de69a80ff1ce1466640b8e70a1d72c54460844717b246145cd4ec3849a3b0a82ac44708ae2e6a15cc67305713ff608492d29f83230445e8ec50f7e34d45e942c99f3e39c215cc2b92bba0b227b8c6a50cbd0ae67e0919905921c4415c87570eba3dc45c98c2918622f5445788cf08820ccca35905517813dc615c8fc10eba1d5c8cc82c90e22233c22085011d763ff4a358f70a0ab45cc82a89cd054e33f4b4787b29ee33ddcb3d889d14f6246c8758f71170551aea358898a1d707dc5bf848328dd3ff65ec8baf069243ac5e28ffd11313dc65d8848928dd0ae67e091990592233c27f84410e361c44063968d04f21dbc28091ed1d7614b4a9b82b916362f545f38c1b186230a45d58bf7115e205c1a484830a1a39c45498a911352282c70389bf1b4a561420c888f029e198c3498625211e02cc065837f05a223fa15cc8cf23da14b4a9b952b05723a2e5e3863517910ae6467966b23da14b4a9b8ebb057257dc44e889914de3a2c67e86630d263dc215cd1ed05722274afe83c5211e038406c968700de59ccb2742b9a3da29bc67e8f490d26198c0cb95df00de0ae49b7968f901a39c2b46c8cf09fe1c6c388878710e61ecc1748f5f0342423aaf8d58b1c1257c2b28c0f31f350b26b2882c92aa95a2e1dd8139078557f6afe90bf0c722f6ab44c18b098948ee007923aad0b2364b4295e2ad0f3f9496983c0ad0b2084b0c56838bae14b2b40c7bf10cd59feaec8d70acfb599c305567b97a607dc5d45679818600ea997d32f175159461649650acbf1aac3305003a0062f62b28c0911d664182b0cc483179d55065ec8c332aea4a3a9d0d65111a90b267e087112332597c3b7876d0e3659e48f693a10f66585c16486630c165864007954114490b261648f5f0572577a9d0c80d10764e849a8943d205640a473883e91ab959e67e085012cbe1aac331887328d959de07093fca3db15fc8f65675a77e531ab39c365011559c61ef8baeac87590ca81566f86b60fc41c7566da09a40b2745c1971d1554de35286632a6e18aab32d665113159aea6586ab2c86198ab32cffd06ca0d9c50781f71441532e2bf94caa98f1ecc96094c710b5597e8cc88fc836b10640da815eacb3012c204829a85b721b416d8864a5730ccc95c8a7aaca73a4c5c6563f883e106c18382b0ac3f22a4b0f5199ac7e1afc33191990b423f04b2981c1012213fca0356538d7e02448cc86630b423acc41b946cac7f1aa49a74169801e05a4b1f806eac77338455842c980d205a404582c8ab3f50c410f559b88fa) (ReplayFast.packedGroup 6 0x4a745318a21007a00ec5098a150786086c3468a669a07225c32e8e8e90eb1394ab485a1276221d4ab4865d0d26340c21f82c50f5a53acaf69590a2030d0c34994b5057228640638ef32322573c035806d0b424a7483088cf14c6288401e803b011629940469101113a29bc67e92a3112e0f0c533939f0d5229429cfc8a31aa14a8eb4794a5287a20349514ef386d23bca8c8c5451eea1e14a5a82b9018e464444b843708720afc0b596d0a32315147ba8343296a0ae450c80c7119e13948c8887590ea53aa8c8c69309ca464432e843906d653aa7bac343296a151450c82b9018e1c4438d91ed1eea1dbc9cf926baad216849d886a92ad2197477e91ed0d264aec21f82bf058a01bc0d094c724d65642a63ca631442285c00d8a5114ca440440b96a2a5770dac213808b25754e7e8279587267f1aa434996730cba10e41b5933f14c6006c5288a6522025afa7bac71b0e220d0ca5a82b91432031c7ba904f298e1db49cf958786d20b1c780820aa73f1aa434991910cba10e421d836b058a0224aca8a24a3234a7483087b1273e298c5108a5114ca2034b1c4f758e220d0ca5a82b91432031ca6391912ad2168432e8efd27621a4cac38d0386d60d8c2138a6314a229947ba87b31146340aac3d5690cba10fc15f806f0342182aab4c66508561eda8c8c71123da0ae441b86bf10ea1eccb0b808b2322368aa63c54509fe1e1a77ec3691df949ae0e780c890eb1afc1b58173237256421a1d4b50a8a0ae450c80c709ca324432f866327be3f742d0857f02e20afc1a188752b9e49ac21b8369267e298c04591012ad149ae15f81711922329c179926b298e1bf4b35526b82e249ac814903b07be55a65aa964690eb0d0c50c94b505724f7c15f866302e2197c2bf8545018e13943c09569086e3654ae3887505f155a66488ca705e653ac37e8f651eba0042a75ca631442285450b8a131f56086cb024343a96a0ae49ef82bf0cc605c432f857f1922151406387110e360d0c3ba94eb086e0be41b483372ad2561aa75cca711310d0e15c94b527be0afc38887b30e3653ac17c8875062e0d0aa75d4b50572329c6d154b5a96a23e4b6054b585725b247ea9061296a0da406396232d8253acae7806d14320ae4b648fd50cca05ac23c5633982a309c7918c32a9d758ccb628a1905725b247ea90610a8a52d41b480c729d610dc7808a8504125adaa75d4d529d653c434984e508825a5ca7a8c231e4630bab64d6c10a8a58cc15c94b506d25b14a6a8a19018e1394af386632c22153c3bd817102d60aec21b844108d253ac36b81e52da65b22a7acfab14e235b4a6a969729ea578438454fb983a53ec60556d39132182cb67c2052d155b268a28a311e465b22b60c5452d8a58cc15c94b5018e5b047ea90612d9e233c15c80c70a8a5b14a5a96332d823f54332816b0efe4184b6784692da313ec03756cf8d260da427294f129925b3ca9084412c4710dc1609622ad9f2a1c5408a2b19fa3cfcb66d5d911a95b061b496c12c2158ce0639632ad97308c6178f2318215b1e5f9863517c55b1615c87111e6a52d2b5bc6a72a3d584632f86630b4205ac037558989122ef2a5ac54505722864063956b0d263f5494e8a631442285c52391010d52294441094b3915635c2880c03b007a0f141e683c114cd151615c80c72b123cc490c94b3220215141b482c7002205c421f51018ec21d8cb084545ab121bd415c85452d8a1ff444c4fdd85725adc9ef4545ab121514a5982b924321bd47988a191fba1da484c802d2bce4d7494e90610f621edc3498a63144200f401d8a5114ca203421994b52d453f76ac4854529660ae437a8a1909ca3f7434991012d8b0dac44c510194c6288400d8a5114262994880963991460f8c6b84fdd9922298c510801b1426285453283e31fba22722a2cf31018e58e442285451dda14aaa59d589057252cc1b48da2a967562415c94b3209e11a423595b98a0201baa59d5890572486437a8ea52b721d743ab8a1929661a4cb6252b78d26564481d943d24a64b1c95b902aad8b368c1b58a63003629445328f752d7f4404b5154b385721d6c64894b2ab73031c4228eed2b715626ac482b92d8a1d84af3909920c228643b1929d2d8e00b403682412d7d5b266118c0d174e2e3c5de821b0d195b1e2728a63144228545238a130dba086c1f18b550e115b16ac482b9018e522c0b996332a6a5ae2b61c5d70bb61d52b60c2bb086e11a447e56b989ca55ac34996b8ad7f1a9cb5ec3692d771be4a8f826900215ae650a801b148e434452855898572031c3888757291605ccb19958911315ade23488cead6b0aec105558986d25622b59c8111ae13c36a6d8bfa922b22943df89151e195ac61478324abc357845ca4fdd8f9e3f745385589811602340449588ad5f30ac4088c32ad534df45df55cd89122eeaa8aca410f2d4bce22b8f0c9d2730847498b8e9dfb0b1c21f4a198572031c1ae8a190b56181433d92731dfa48da8a2cbb90912545250cc2b914325abc1ae84e521b623c406e91450ebe1d9c44c94d11426441450a801b225a29428a2ca1921b6037407280c711e2489415c96af19521394ae690992bce41847b886a7228a23ecb355145809632a41ae9277002253c4160843708820e341c488fb11321e0ca71951b040a0a6c9798327228a576477555cd86ba)) (q (ReplayFast.packedGroup 6 0x4bd697a8238a99315fc41c87b0a98f08dc91b54bf818e52e633986068af715ec04654b59c8210f418d82caa95f2d3c5898ad1209630929f1cc1d172a30bc5e194b917594f161798478a75f0bcc21d53a39836374c611539f802605c4333533f88ae2eaa967c48320054aee5c38bf117e62ed412694fe9e4f230422b95b086730ce479352b7984e46145d34f75a46e0d741738f74a5471b6c6d2526bac0e2f5a916c03f007618aa899c2e90f6d42ce18e83190ea9031e33980c69d1f313c48542b9a2662a1a063c2b9002e136426d8e8f018e49aa747c8cf0cca418444c84292459031e06390b305711e162ed8858866f1a9c3558012818f0ae426c90610d4e004c26d8343018e1e14478866502d64a8c349833694434adc5928ba6866f136c26b84e509f213c427a806f25761d9c19b88531442110474752bb856e1e0c44c84292b8e0be418b83130ea94ade5928fdb171d4a8e47d8784a4d7136432f523d8122501a3c2c2b909b21e1432f51918b3a22fa880c47d17991e1615c87852167136426d83432bf53f76b4288d48f0b1e1415c84d90cca05ac472c8cf09ea4eba3c2c6a90f0921d60798b388f0b0ae426c84db06861994830878511ca21d27bad273086d239627c84f10f1213d427286932992546ca7884db09ae3dd42209273117e53b45408cfd11aa30f440688e49eeb05ac27a806f09f213c43c484e50d265324a8d94f1018e3dd4a8b942b29d93dd63498f751846304461490b316493dd634986a70026098c15b8337064a10dc40683631ae20d74b144c3d91b215146f196a890eb1e1415c887509e21dfa43ac2b909b2136c1a1878510a619940b59061018e13cc27b87870d4e01bc0098337144210a4b5647858572136426d834320c219943c284d90cca10a4ab747858f0a1d8c3ab888302d6031c61e88749e0712245e04ca79aa22ee243ac4f5003208f40378ca705f11e160b58785085613e443a84f524e521d62728441110621cc06396332d9653c434994f510ea1a9c0098e7784c20c923c2c0c70f0a30f61ae843709ea329c0374785910621cc06387850d4e004cab38a21856e5ac417c4785987a00643c2823d09de2882653c2b72a7930f638d84f714431a9c0378013056e4f8a50cc3d3187921d6b1996cb29e257dc44e8f031ae229bcae6882119fa15166a88bbc868741848f6965b00250ae61a182b91432031c27285451eea110443a8c910cbe198cab59611194e157c2d08eb30856534423482f32baa024c73b95e72a361df43058a21247a0814b458a312bae58c4a7895209cef1c443b98a2090eb0d0c47b8874999f39dc46a487585723dd42a28fd50cca10ac214816b20c24a7422083431432031c43a94d1199e1af400888ef2d5a2264102910109ca3f743be860b247a5a2c51888a5174e305c6068b8f177a4a44610510191de5354a8d844109ca3f743be84fb0c1601bc91e82ef2d160c94518880d2a422a1c5158e070e0a53ecaf78e1317153f7679c802c999f0ae41a18f750a8a3f5433284291432110443a94d10d26139466796ad1d1f53c4a6a96332bb223545498a9114563494a908dbc999f151415c8a1906863dd47ea866502d63ce4aea4a219d4a536243acfd5253a13945238a2114ca229443a88ef00363f74a9087bf189e333a43acfd5253a291c53288a50d263a3c43a4f758a8a0d0c15c8a19018e233c7ba956b2c220da49d14f7589ca3f5494e90611eea1af48808369259e0042880ca471442299445288ef00361efc7ee8ccf191e52fa7eeca4700361efc45287590ee6285cade8a129eeb3dd443a8369086e0826104889890eb53c47ea929d0d26139431f8a47003a00e4532801b14a220443df88752cd6333c3b28c8f1ada28945448a59295d21d694e8a510e221d643b988749eeb53c47ea90610d263a3c1b496229d1f1d7c3bc876b253a1bfc5238a5110eb285c5098ea5278a299a2a2c3430572031c2a288751922197c33193df1fba329c0b8842b05e63a3c47387a911313a3e2d095d50afe0ae474786fd2d7659d2747c5a12baa15fc04591010f661c449354875868623dc43a8545068623c406382b91d1e3dd48c8929d2ad249ae37a966aa3233dd406382b91d1e0d0c2e98d0321321d9495d88989eeb031c15c8e8f06861c443ac91ed2576368a43ac54506860ae43b5877721323dd22a2c3430572031c7798545119e21d4648865f27be022c04682bf1b2a23c4880c85b2b421d6484c4875868623c443a4e4388661eda43ac545018e0ae4779834310ea390c94e86652cd61bd43db84331131390e32e909908721d941b5966a90eb151406382b91de60d0c50c87110eb21dcc8f68ea51c86197421c843b06d60b1404492b68a8b031c15c8ef30686233c47783430ed60ae43bb9099253a28543bc8a130ebe285c2728a191442086c6798a2719fa2994046808b007600f4af3869320c25754036806b018e4a8c44b83c3256d0d0ea5a85450572286406383431d1e21d4880926b1a064a74332808b011a10ac3da88df10b544062a28875018e0ae4a5a83431d1e1a4c50c91011a06233c94e86a9298d4406a5a91ed0a8a21d406382b906863a3c50c88cf267d21d615c94b5220221d4ae785a11eeb199421588730f6921d688080c7057252d41a18e8f1eea151450c88749d1f49dc32e8efc90eb110443a88971a06) (q (ReplayFast.packedGroup 6 0x21ecab3863f297e1eec6c98b0f18322e945b983e5113a29c453b8a6f1ada290452e8cfd142e5354aec8c170e0a450443388ab24fa378c74885931446431c8cd89dd1f89285eb958d9310f652fcab3877f2746134c33b8c67174a2dcc1f2889d14e235b43dd90db297244c40d0819b01b613c47f98f35142d364eb9593a309a619dc6c990b5a1b652e470cd0592915364e43d95670efe5cac9d184d3297e1eec633817f1c3214c4b819395102e29c453b8d6d14ba326c6c98cd325a2432c4328d8d043a164c85a57038db62ddc1f297029c332ea45b294b90aa63864ba7c3eb113942d62db90b4ae930d1c94556b997360f945b455f7857e367249ac319040209da2dcc2a7198514be0b9808c89a721ec2698c292e92308c3de8c1b2bb2559c3bf8781008e4e8cb95867719ba39c48fb8bd508f6318c67383f706c616e421b93b10be2232c06385b10a5e155a2dcc8ab054e02540158cc30536290c1218e071b99134e43d95670f0209e43bf853127465d24a6a84d32bb218fc49a8ba5182e0f7c45587bd0b7124d649a94be8b73491c44e91411ae229c42c985b9148201143ca89ff08ea466a49ac7bb2ace21ec3bf972b0cee1e0413c853127465d24a6a84d3008e386486d89352972227427d84f12d360f14afb88052d720bd4178974d84ba0a6a269d5d916a62c5c60c8ba918420f7c2694cdd95262a545158e0714ba3372ba5c2f305de0a6aba4d72b297e5d1463357478af24ec27f9cba52c322f3c1ef8443069222bc44e89c514e2032c4df8ff3034d5d1607090da9c33205c5388a771ada297464d8cdd90ca177c36d88171c323372ba1c14b251a4b4c1b1849b2db15cfe63388ceae0b03840d356f187be2e929d1d56710f61e0431f827906de5cfc61495d516f25d049d1972b0cee306c40b86db2de2119c5ea97051ce15bc6ab3887b0f025bc4b3753a398461ef44558c1b102e1b6c5e08c6307a247dc5498a91152a2a645158e071482297448d87050e0e4e8c77c879510ca164c8e485b7043e466c4fd8970ade321ecab3972b119e3b646148c230f7a1dfc3c082992de15d0643d972b2ace1dfcb9dd73b2dcb01a4b7256f198361b6c10682310e0e01bc51385f10b5a3354b788556ae7f5cacab3887b0efe1e04aea90db2972039406384fb2e76232c40294d504623864b378c8f14ee5462297c5710aea14bab9dc67718ce031cb9d88ceae7b0ff406f81e31e555cee33b8ebb11965b162f896c4ae73233caa280df18cd134e45584d31ae12a3e54796e6ae6f4dd433d5725a44a038c62097250cf55cd65b9863917e15cce36b854f29714a2e46b89db061607cc9455731879a36e2b97c2c704155cb637e820aae5721ec47e572987be2d928cccc2b23322f5aad9ceef2b655c9e5fa861717f15c969ba80c6ae4718ec5f557218486526ab5ac3692d695c7e27294b8ae3b0da421e571b863610e2b8cc34913395c5e6b68e18ae2b3c7c41d8f6c9deb22ac77a571381962712b88c44307be12f2b87cbc906922e7ab86c18b16792d361b28b4cae0b5c14549570b9e922e6ab84c6731ee25c1e84c94b8ae0b28acb5f5703ad822272b80cc7d06f55bfe053830b11ad5bce3f396f2adfb0784a8156fb88c608c41ae838e889f1f6c2278f08adf3089415e82f8adef1bec2c08a8eadeb34d45e754d98af249da984c36b29b24c2400756f388c60cf415f823105f15bc628293a29ecb1bf41b48f64addf0daca6c56ed9056144c39756eb84860eeab74c49d093640a2627d03f189e5b5ab73c67b27bd4cce15e933290f721eca5f56e58cf65b8e072860aadc30d7493996d8adbf026c04e84c2a057003c81556dd8b6e1cbab6dcebb119d5b6621c843702d65b42b6bc7db08b23c2254ec6fb15395b56125882d014d5b4e2ce8704ada30afc03740a594f6246c5388d2508b6029446056cb9a4a35b43ec92d10b323aaab64c037006a1cca340c68127bd5b162bc85b09e5b0cb479656c194e235b4b5fd4b91c33139470c80c6938f0b9c4e356bb8a0a03a431556b791f230724f6c5bf2335134e41088ab113a526c5388a7714de326c67e8dd323ee36d42e1848b037a020449b897913da095426981f313b502866b68d250141134e2e1861d09a61452b58c1c103260792b51c21b1215444e4079112ad2f044c28c803ead1f39c41999307a60e2a529f9c06d27e54f469e88d492cdd5a161f483eb16c559d65e7882117a159ae7388b9a83670d3cab68dc7036602cc61d5639948a2a52889ca871512381c52e91131c59509e2239426ac67041401d563186b61c941c986f10de65a7ab14c6e50e5d3a0674085c314b6381c6e944139ae63494700841319ad588e32f86670cf24b52b08c0630c51581e1a795b6ac0b11341a48418a2bf1b9c8af55fb8c762d92af6c63b16d142461259090abaf076c49455d58ce64892ae7c63b16f5571e38c80c6ab4316748165595975a0f345e15591ab0e4d544518c1d1786205c9ad558791b22354b5488172b9955beaec88d6aad329043ca5567a97e1c64a5c4f039a4a316a631cf03186115ee2bd8c62aa7b382c92054fb97d214345fc54f5893a126c0084d9d86d636721f7c3ef11ad53b6331865f02d615d403754eb984a38b461554d982e632448a3867aa75f2a149d78238a053003c814523b8022004c91d518990764622783d50b1e0d) (ReplayFast.packedGroup 6 0x1c4e42e8712a7c349749f0534386ce4d0aa54c3a701f603e4a54530da49e4c3284ad24f2129448604f9120ac8f1224bcf54278026591a61ec8d118794c260b99308a3a300d48e85251813a4942033c8ab00cd3b869278ee094fb0f1c53e50979152509a7e0c349212d3d4e7a98fc0abb73d4caed53a5a74a05ea535d24f14d55da645797b48e1f1bb438752f3914a4bcaa5ac35d29695536047954cac035804a5c51f9802647e2a1bc851286d506e969941aa847023ca11540983465022a4fcf3d293d4bc63d392f0a6f709349bd4029858e00a289cc35d22712ace1b78ab2a2d7004c8b54f7580da3dd2b4dc6052d355a9e1b296a6aa3f0da4a8f548f8dc6523a9d4c8a527515116a228146a6cb00649b25367893e4d9a719c3491c65371e1a38dc6ae2b01a4b8a4cdd909a3372389c7290e25587e1a4961e824b04947a64d879152361aa74c35f29d14f2635a93c8a7c30bdc9f04ddb8df2376a995c6ed26554e0e2d79382a6831bcc9a04ff984da3fe27acc6fd1eb14b3e20792ce93db1bccbb4458d8b1a27b2afec89b2bf95236357948ca7f70d7c9fd534781264d1a8cdc58d233542e637690b8aa1b2344a86523389b248ca92ec2f724b95efe04d809d09895ef63f49008af77206c8e98730af73206462954c98fc65322bdbc0ad2c7d5ed62418e711f9a55b2b4bc62d2d2e18a2bd9cbc31d862e52bd8c2352cdd49c61179270a177208485d8a911d2139a612683cf1cd2384abd7c51117695eb61e383d116c95eae4c38a60af53596c91487b6af4f100479e57a5a45a2a02aa1d54311cd58766198c2b2f1658746c6579f869e0f1cbcf4dc9869e0f446e457a383860792bd0c99f20955e7e8258e0b1b8d422e845904aaf3b0f1c802579b85e601babccc40311415e5e1f08b7caf2b2fbc5cf8b8728922fcabc9cba30f7a2e9ab77cdeb16fd57ae2218c56aaa32e8c0fb8c149b27559c6c9867329725bbc84c80c70b5a5544af5579186664f6a8bac5df22e95e3e1e483e116cd29f653e9240a02b40546d241b388fa06cabc6d5d91c555e2e615881718655e266078817182959060489640acab16bc4054b198de62c62b18d65518291c4eaec880f184d1c3e389870f2c6154fe008953eaf0f1724bc2c59f0bed5e0eb338aaaaf030bb41778394aeff15e433a865ea6db4db445e53b397b24ecc5e9577d87ea2c741ad96911132479c37d96669b2723ec6c9577b841a242abbcca871e115dde00b8116aeeb2fec4108bf2aee74c745d75771a9de3052bb7c6730cbd3b9e2238deb1dce230abb6c0f307aa0ea2a53d4a7158551961a788a9088e4a3c23e9464a51751a494588e6aed70cac40d9284aed31ffc1168724aecf08dc392576597a637ac5c1576398325d865df8ec317215d7e5e78bd3178e2f448b88bc8aebb08d4ac0575b931225aabacc3d31779550e0489542931f12f425f82fd0356263ab69c5992da55d5e5d186db1749215e048808f10ad364eab38d92aeab25940ee57538cf64d1432f575183c61b5ab0bcd3d172905a6b0b816901153d163718f449c97392c05357499a9a494aba1cc8105d211daba0cac9168e303c5e6906d17715cee0e281cd02955cce45e88c1088e4b5aa3ad4750c5945ae007801122d62852a53c579294d5cae40094be9b27364cb77877eae33323cb81ca7727295bbe6868673269e0704b99534f8ce64d3ab62d28f17a55b06a818608a7474e8c60d561189465bbc04454c98dde5322aefc1c10326577ab02c8a92c094de61ad9378abef198c30781c92a054f7e377950b0f6648a43924a8f8afe2a3a9d1cec317814a2e2529028a45b22ccb8c51e9893e47a27f9c7c914d90e7e399839f13393a7eb08865e9b3b4a3c5e64d9391e60c2a66ec4a11eca022a1a1c6fb0b020d0a531c1731d3e367250bc107007527a691681070c5921ee64d8a5d1036029c17f88668a2b0afcafb8c7714a10c2eab3830b182a307c36d887b185a30c45918b5f2e561dfc298878104f2285c61387bd101e27a45d79671272a3774923949b228229dc53782150b26297464d8c6d10ce38b419584c90a2927a66138677185a305461894b9244a13945be83eb248d14562db804513fe25cc4f4893304aa46c428a4a178616559c60a8c1f0db630c4ba08baf2d824e52269c1ad03b90c2eb95956710f61dfc3c084d31822302c607881716162d1c13c863f142e535460688ab19ba2dc45318ba307ca22746b88a7114ee29bc64d8cfd1ba631ec8fb85c3037a0c2c49e861d2e924eea531c67707d622745378cfd23ee11ecaf48cc7195205ac5314cdd9156205c5858b4704f218fcaea8ba3272a0f7c5388a7714de35c464d8cfd1ba631ec8fb8db50b8606f4245928b0c3a24f2531cef523ee1a4c23d95e924fe32bc32f4a17ae762e8c5318b7107ca227453b8a6f14ba33f45b883e50cee302c60788171ce22f3450b87bb18ce1fc4642886702d64f7c34986cf11aa236c0d3888d09665c4a531cc0f18165cec5d18677102e011c9ca8a6f19fa39c45e68a170fde319c3f88c8503c64f7c34986a50d4e1aac9ad974307ee2ee250bc677018e5b14a6144d3942e134c9d1972b0cee42d24eac9d523ed285e50b8c1b10f630a440b93a309a65cacab3877f297e1eec63390db2972416406d855309e234345318cdd0d2639c446d8bd508f63bf250bc4d32746)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b8c33384dd1611550e4279542b1d30d94a6858e7972a304c5eb8bad0666086c221834927b5484e90983c2b1cb129447358e387b62d8abafce072ebd32961b28ca4b1c361145ca584788ae611aadec8a52b796026a889808a26335b469291310cd23ab2297c6bd109615fc54786670df614bac6fcb7317e218dc5f058dd8c6e2f92c6dc6ef2699606ec1592c13035636606c860cae6f489407184012e6e100462080c71141635e5d998d58c6e2ed2c69d0990f6a634684c87150f71633e1ff96fa93630e9c4d89446b19b13e4a2e58cb89f23eb292bc84924ad63262959880b18f09941fc98c5a5863b7a149d87b0a3e17ac14958c397a62e0c5e88bd728ce2e6ac60c8490f7100f601f803d011662343a986f510b162fe2008aa6b17b128499b58bbab3212f2c5cce0b304962de047808906d65fd2516ca2d002138ee4518e3b11a962d62448bc2b167175c2ed874ab16323043e79510afeb5fd421f4313862e0c4c3a658af86320c743a658ad97de2ee47578b70b1572fec5d78bc51d5e2df2a24d44918255e56bca8bf48527156c14988a0b15330b46f58b968e1728ac3858375133d629e15f87e70f65628661998a1178562965f2881117c5628e7f78c14b1431224c3745438a861b5a79cc06b1e7146de8db88d6b13b15fcc4e589f8dba2044c47589d908e3312c4dc5d50ba2376ac4cc2bb0879625e7d48b96b12b62046bd85030e99624e1918858b11f22acc475891902222ac3de86dd311f1e54b1c8e90b11b00f401f8750b11714a43144a7d866629f2c44cba3068e2ee2c43c7510e960c8442c58858a364d92c41c4891c1d62063a892c10e9561fe00c8f4d2ad561f62ea85d10e9561ee3a685d90ea15f2ebd697caa25761ec969912ab0f70fe496558799e3e1ed2c3bd85116f561d630b8083172161ce3718796b0e353c460e8c3318562e545e18c251a7e3824a9d586f9866304c6158b952f3e3092c36c1350dad61ae5158b24b0d3307c6168bc5175e2e5c22b8333049a29f285bcc1d18662f0c5d690b7172a5e2cc138347136e093464d87311112383a711cc1d182630ac5d68e231729619e2f586d6b0cb093440b8e0eb0c7228c46c80ff1e1161862448f60923b228c48e585f867e0b941778436b0bb0bd411f54ed8cf653b2c2dc0191f5961663f186ef2311615e5e68bcf17b22f4c30b8bd6b0ab1bbc15f91610f6d44ae1b183f9225635ec1de5853b0961c7c2d2806ea92b52543ca43ef91460fbab93d72717e161465b98b770c2e2dc2c27c13b0dad61360d884beb0971c8c17a871e9a7f576469f5849978a58ac5dd5847868e0f1c84254e1a9c22fa2c22c40314bd602ec058c2ab013546cc048c0eb08730b43e78c14a6072e945d78bad26062e8ac20c06b00d2202ac1fcad116262d3c494583d95922c2c5a38928b07716bc403583984823d72c1bc10d07f6604c7d35687895e5a1abd9c33b04c20a8a531d7b317ad04761ae889920ca00fc0b98a630d76047400780c907125c6a79ac6f31e695c6eb8d843ca16f30745d68b95216e2f0ac1ac7c5174d60ce08a92d2a0cb0da48325831b062573446c58319dea1512c17c12b0e3d5d8ebb18bd2b05b12241d357dd8ee60ffcbee4d3799b635ec69b582b9fca5042971c66725c6198aa24cc25175a30aca248b94a5970d8c24d92caab27564c6e958298f7a37aac13c3c7079e2dfabc9d793175160961e38db8b0472ee45de87bd177d60862588436b03f0d1c5b25803b0065734c018ef52b11607645b88a31c765642c0dc3170545606624d849d1fca0efac0bc2f708f1260e0868982b02b0bcc78358139af60efac08c03b007a0efa707ce0f11ad421684288c0b01f15fc332580d81422a42c05cc2517862e5440797d4b013302c5c58c13181a0ccc452880f1dd5601e1a98906aff75fec60f5805a28a3052c01d5d911b5298e0b98a630cce15e49394a33901e28cac00c06b00d2201abffc6ef06ba08bcb9757fd80d208dc664529da53a2942bfdcc33185a309c5e28b972aea1c4c519d53b146637aabfcc725018e1c82bfbd3ef177d5fd68a382caafe70d8c1dd56298a2258a2bf8c0f9167141be121906eafdf0fe452f57d1868e0f1cbe897a0afdb0d1c4cf52219236130a895c3631bbd277e40b8e230fa61f4419983db0db628ac6cc8e070e1248846c696ed213a132427689df13ce24cc4808061091a0d3422a93da9c4744ac71156118656219a9cfc4a3273d337666e836b02e646e29cfc1711dfa023c35f939f2c215fae3be9798a73f16049cf4cdd909a0b1466e86fb2fd316043dc57e791b2235423d880d1ec95e86451834709120f1cbd057e58b020b1c0445727ae4e2fbab15d62b17855f8e47d93b2afc323ec60c57df915222bc61949ef915e0d3c4f757dd846a49c4bedc2a505420c4c13b50718dde41c2becc3ff14bd5f5e12180a2afab37ac5198e12a8b70fdca2d57d3982a1fa461357d1a3a2461abe7ca911e915f367118b90944b003c009801114495f2e1ee8b6686db005c00c836caf930d9444c57c7948a264abe2ca911ce13cbe2fa8f2eaf871204ab657c191e630a2bdac7d3043a334a773c8a91dcd5a3e408968e96b30f6c5ac579f8f7a019a9d2c015274949861f492608a2f22b428b470f8e221c3ab00c67d2c0150de2529436a8470744a11402986d200a2a3dc3fd28f5) (ReplayFast.packedGroup 6 0x291ac88d1211d51643e0ee84c2b21b0ccc124905f0985346e4ed8d1b0749642e0748d6eb213111c5cd59078dda520267cc72f19f23532c82d167251d640e26e852aa85b26fcab651fda85a47f2c80c7f7110d63fe37687570e954afe1cc92beaf0b206cbc258fd840209bac7dc24d050d63bea7f8c24b1d7326c70958ad8df22aaac29c2e705955f0619887c310cd5e1612980a6a9630d6ca584cc198920994bbf945119815dfe1329470a9630424a5857538df2097cc3d532d8dda4cb2ba4ccc9046601bab84c96d043d5be640d80a6ad831104a37564b8dea1d9c92b5649926611646d555e788b260f2ae1c44319d54a562fe889307a64a54a5454278ed263ba061c8f301854e7e0238144a73309949cc52e3a5c6199a89ec2cb20413fa61318e77808e0a7a6fbc4a504ce0d941e14c6587ee011cbd9479b965e431459546a987ba38ca0bac33b1ced030e3548d0d018602fc86d40c3ab861aa4339865f0af223c406190ad11da34347a68c650f3652e430584e502ea2c740444ca3aa3229c46b692d12c9105d60ba8fe520520044a81803f2dc2446424f942719465d223cdd5c30d52343406190ad11da19cc6328f4d02ea23c4a5c84e52bce0224a9781c129061b5c2a886a911da570c3398c65273e030c68681c108e61b5c2ef88f1215a3fa40e397530cbe182c83380cb20b24b9461a814b113a101c5388a771ada34946b98a5d227a37dc40687a32df20c9c436879b2c95579e81d8fe52052004401f91192e32509a0bac08f109a05d404586fd2bcd5926ba08c12ac7b011c8a7563799e6304a7f4cc29182230bc3e796369bef1bf47f487bb25a22e8c5e68df71825416e82d8ba2ac6f2eac5ea8c11185e306cb1b92d0a71349749c456259826362c60e487597f22dec5d68bc307ca21d266ec409053905d60478cdd02e957dea848c351755579e03580691586202c2c09648a78f1dd49e355df894a517a98dd65726362d92ae1c0c30ce61aa468690ad11da197c40094b91d66031c04885eb0ba21b5c2ad819303ca04fc86d5553984a30ac7a28c1ca5c7174426e92e2a69f215c0e488e68f3730ac5d4844d17a512a6254879a9997445c665919aa517309436e8c12a27b570c60e51018a36138a82dcbb9220262b2297cba717523c3c5d6416f9a4a3c3a0b4c7690539030e47986a920b65dfc3398c650bee343489e905b0d5205bcbbf867318ca23c406188ed185e34340a78f4d17aa40a4426928b178214bc37781690f765192297c8f10186416c3398c650d5223b49458bc1185e34340a78c2902de2f5460887cf28c905be061905b11e23374297939f2051030e479955320b61aa43398f4d1a1a030caef8d93269e5d4c0b787ed1dda02229a7c6a9269e577e354905b0ce631946868cdd02e24b4c68a923aaaa7416c3398c650d52197c2bc85f71a1a44f4aa955c398322e945e7963d1815554e3548d0d2aa65c2482d867318ca337491d5229a4525892a36cf4d0cbe198c2bc81651e3e51b27f1c2371fc5550e377984a8a5f212c2bf8cc50a5d37de7008df70f7619a43d88f4d0cc615e4a3654b187e60ef2a4ac1a11b39416e35480c30ce6197c03195c30d5219cc32f855f11da030c478905b17ce308c60d8c2f17ee5f0437188a5101e1efca4a9170a0b7416c33990db2d36181a82dc8f320b65754afe5295890e30ea82dd05b2d8d43e684c8608a0b7550c82d8be5173a4e5469392f2a0b723c435486731a1a197c0b890f92a8623b40b58173018618fca5882cd20b543e61b193ef093e1754b1392c1077643e41e1840d0272182282dc8a5186a416c44e8a7114ee29ec6928d731936246ca808c5b1b36115c97983470f965efcb258ad5252952c6a76847900de15c41da94b0aa8723b4a98551d867a08c4152541b87be2e7296ac6bd17593bb6379822d0e413676697806f119e0bcc3904caf885632bc4674a8f87be63ca35cc33d054a0bd444343b586d20044160951d086d0496252945a81870ed40618a8f0d72049433994830dea319433195f70392571cc4a412581860ed435c9483151e0494af386731ade34340e696c0951f211437a86b9317a2a3c64a941a8f3360945e1457b98262eb48c08b9481870ed435c8d6f1a1a58b406181c70a52149c660803f25aa547477644a991121e621dac3b50ce61aa46868c651e9a520c0e4852b1af644621dac57b0d523674aa186ed11320ed433988ed2bbe197a1dac83d11ce63ac3a683b50951577e376987d1d661c7cc009852aa871aa42bd86731a1a197c84c95f7266e239c479884f2bbe5e1436b44a991ce550c25486f7312912a647384a92a860c7c2958752b1d70244c7552a59eee27126cec6731b3a571c3034de1985637ac5ca4d9d8ce61aa4b83865e9b2f546ca918d251482365ca908ec5197a36726cbcc2b184a49f460946bf9ae63494aed8d9718251af6ab68bd68af715ec37a884519ba1af4547948309464a9235ec6bd0d7e4a922bdc8f30d5215ec79a86732ad6181a2bdc6a90af652e406390991bc22002c7cc3690ff963de37684f91e6a63dc44c457b8d5262f447886731a1a197c64881710af62894a0f8635205163de1b5988c8af761f437c857ab1eb308c60887c5185d63ce22b89c4b1e3098ca3852d5ac461614971806b25a963be1318752b1db0d7491b846305ce10f2c75c8e70392)) (q (ReplayFast.packedGroup 6 0x2854507814503aa4304963944718ba1224453943d0186272a507c0cb01c22714c7984410886299450787fd0d0e23b446784b118ce3c6421b4a13a052507c31c92430022004c007923b1c9e1b2c00d803f004e284c1fb83f3205640ec199889d14e229dc6b68d2514ba471c50a821b148e15642ad84e50bbe1c24679886d0db24abc406924c948f40ac008800f0026006c50a8e6f20521e045239105101a51ac930916b258d471e858901b215a4b1c33491c71689291e8158011001e004c00d803f1fca28543c08e6f2456291a509d029283e18e492180110026003c91d8e4f0d96006c01392d31fca052c0a483c103aa078c071847b2076227453d891b097e511c261844114ca0c9c19990b10d0e284c30388cf053613ec63382f51009393e0088013001e009c96983c507be0fac81d83a124851b2e81480110026003c01f92d30d9618bccd046cb9c9e40a418580110026003c01f80270d9632fc7a7923a997f17d42ab46cb8022004c00786cb248618e4ad546cb968a4abcaae84e50022004c007803f004e4b4c33486870c0a1b2c96381490c56229c1e2941f247617e43b68a15113a34a436d8a710882115c6b689db207633cc1a28cbeaabb13940098011001e489481d955d24761db43bd8a1520560f8c10d8b5519e55576008955c9c9f40a40088013001e00fc96999a30c5e48ea365c6cb1c9d668e0088013001e00fc0139150b3430044009800f007e009c91d999f8bea1d842ad4ccf915a1a5c40b8cceb33b01a415f936ea6531fb4994599b8bf61ba44ed5999a86a5fa2ccbc4891cba235c46d80e911121a4c67c99958a0a18aacc9c2ef053d6646cbe860c99a3073c6688118b31f00ac04a829a9def1a1477b598d8b9e156acc5c35b26fd3afe75f8bd7069e2f0acc4c10b020e28b401d59878c4e073cc405963b16662040e7862eb11b0d6c1af8ccd289a658a83ec5211c2a41f42e79886a6e74dcc7b35363a6c61d429a1c9f5201a042ca1953419892149c132875d0dda61ecbbf9343311a0d946a39341306566166d59125090a0d1c1a883ab0492567acc1c56710461e52694cd29113944ce92e81a50df616ac26c913300dd660627c860f24ba1c9294ec343253965fe5a180c316bd4d4e4538bc501862eda58ccae3163239847a784f926a6405acbec5ab0c155de688f9778a2df1f3c8b74acb91b223546f2854508f620341ae86f51eca2c445718acab2f73ccc41a93490f6165e69cd92d2b2ef35445da5281a5022f0ab10c43d086e07248dd52cf901a6562801d003259e5882cbace0b152665627b0cf6117853d1e7a38c32b2e72ff460387c5180165c65788becb2df12245db596d95ce01ba461c447118565ae8798d6301224da2c09c3fb1f72408c0868c4b06ca175c76b9812b2d3093428588190e694b268a392c90871659e93984fb188165966a8848931722a4acb1c1cf0c5165865d78bc51b5230cacafc9cd19fa27447058de51f8e60b2a2ec62f0c52073ca2e40e780d601b40738015047d6576b419368b1f34ec4c7c8438b2b7073c9b459599ce2588446b5957ad522ea4c128bbeb2ab22ac4568c00b1330da4c4c50f3a1e618b2b41c091039e358c314545da6d2045c30580170d1e00b205ec60d28ba02f400b862d2d0618ba6f3ca9d1bce5bda8a6cc0926b24532042c7d10109654e776806eb2a3090c59c594f846e01baca6c1f91f2963e61b598f8b297086c3e7911eb29314242858c5485af334c4338b3505ae09ecacf454d8a9a0132ca3c6ad27e1651648084551b55650e37589daa117115c8455941a2ba038c466993f9d7664f627d8610b27737ac7238e70b273628cb1855d7897a12fc19495d6b26f225c27159359852306c63d8c228617030c1855933ae4e2feac98c22704ba0a8208fc017023d3a9e1f2834d1d4d64be6b6890b042a39b469286dd1d5a370cb69837308be276c4958fc3205964b6072992b80d24ff2c94c0e507ea345cab183910e360694308419f81ca10040cf814cb04318dc5fd4cad879e09346568e12ae0f0d741c8927501ca0bd403750eb9bca03fc87556b391e22f6273dc457066639ec25e51b588ae12248c2904b151626a4705891b06f246d48c3560187ba12248ca95799c16412aa9ccbd51c662eaa9a9c6ef22c21c9411b822f26a6168c0374b6181862d846198c25178630ac4088e8d89123a346a64b6196c219f4331865f2e0e19f406194b9211e3acc2d084f12d36065405f809101264ec4c7c8caf304130d61218752835b06bc0d683a696c354e45b08c350186318c35290ad2af130d65b095390d265804c018a931abe546444e95d51869580635280c3215a54aaa9cc693018654e46198c2f29e22f0ca8b8c3caa732d84376867d28ae5804280948b2b8e05ac6ce4b618d26030c5b08c2d185230845df88ab1aa2545ea9c8a9296c31a4c0618b61186630bca788c2517860f4cb594b618ce61a4c061945709ca545cb308b613252378c8688a932a723042c94cc23324f353467f935a96c3545cb3098a31022122461197591a9a29c45378a7b1ada33f448d8d5112262d82c92c3d116f1648e3779136b24308dc390553f802654fac72c84d31c9647e33493c0b23b1d7489b591ba95212f44309628b2332644157505f8356060482f591794b221bac8ac5df1d51644e3e587cd1255291e009800f0022) (ReplayFast.packedGroup 6 0x1d3484a853d048637c2cf7d27307126642cf6c5ab0c19471624d91c4b3d703840d2860ab3d30ccc14043a188020e82ca9c529316618a2528c607202e14048b0995314a15ed663093e685af5ed43e982d6b3cf2f945f48bdf0c2e2f82cf2c43d086e072425859e3880646b2cf0c8172471677e25184a1001d6166a06860b202e606e06d808899233d346488088a9bf185ca6f8d88afcb23ecbf29811a9e25b32bf2c36316225f949ac88d92fce11ecc08810507795f9658892b52972559c86d80c70b5a00b483396672fd6479ab8ecc1f178a2e5c7618bd8a9930d6c9438391155608ac23b54a5858e5c72984c6ef29921f8cc2c98a70f621ecc00794a52fca32440d19308892320b424888d6ac8b4d243da4fb58dca3ed2a08d411011e606a9e3c4ff278d019611280652c89677604a829eb3b7146c2788554b3b330bc618953717a9675e5bb863917e967560078269277e212419259d38df209a47ae874cb3a31bdc2939963b2c618a2623c02d188e022221ac06d057649cc21a59cf8c5e661c31459cdabfa54cace5d92d00dd670ece18b7928a62f9cc4690bea81b4d84a0659c9801e671e358862d338b070c36b59c3a8a66234afe57a3af461b5a9c1c60b27124e0aadcc7210e3e08dcadc59c18c0a1b5a42ccf5d0f0a21642ec8628b11b1bb473e8ae3311966fe5be881116e966f6007826f2d8566ee17a823ab2f762ccc404f318eba3cc2c46d88d32f50a4637a85a526920a42cdcd24f159166de56d88beb36b097c10559b3908e212400759b1a89a1d5475b8d7ab35f1d34c3d8858b2f70d7ca26862ea8db2efc1ec8b76a6ff3dcc46a4eb783a23ada798c6ed26fd22164088c2890ff16b42d7860690fb4d645388a6f1a4a33f445e939717f10a463d1874a83bf1d8c41a8c310522077c3f285f3110d077e61882910ec61bd492c88850fce4d843b190f505221bd492c825f110a1f9c78f887d106a1d2c0ef89a7284a54aa0efc1df04be1b5c869887f17f505960b28664910b20d444386d10d9a17bc007946d32f521fe31c967716f90a463b186f5110a21fc19e833b1e621b3c148806f03be078c0078b7d122e4d1631c8bfa85230cec3b188350dea43d43a582910f6216842bb987d0aba003c29581c30c593cc619d833d106a3cc40379345001e15ccc155345906a1bd43b1874d01220cf441a86f51e6201bc19d876304be0a443d885a30b4215dc3a586d70aba434c2954f31867a1d8c41a86f500d63cc43d893451e653cc619d800f1e6201ac3b1997b8dea65ea9a2d345269166b6132876321e92106420883f001d66ae8698632b3531a5c60359a797f218e45bd59a58a3e3d52cd1c8a31a4a314c488890514aa1f64b65882f117a66862ca8ea8a1eb1bd487a582b8dea3d5ab73cc2f1c7630c2b43c3f92359337673b8cdcac1f30645df960f172158061f98fa6ab57181c30584fb2abb0394037553fa17a491aa31c669203550f6358800ea85b0d441a989070ad23de2a0fc047007d4ede0fc826ea733385c11893fca58f038c8604f87842a001c90e8379031a3e1a957c3f12df61a2c6545253894a129c9cc800ea49b275c5405243aefe4d041328c490a0607341df852728c548ee061831b2a161ee43f59348a3f303bc24383a68d871b0c360800ea38f00cc01a8b3915ed45b646a830f11b145ae3ba8d90a20b2f1491c8bb4a1231a5c9088acaa0571dc479e84ff24ca1574368901aa0532e3c1fc8bbc9fcb21842624f4f894e003a727c0930961299646d8a6511b129f61fa839094cf1a2c3054a65915a205c6014a478126160a046c6070c1616b442a408b86ba05dcb8d84b11c810226046808b0112003a512c35d08ce4edc93f4a1597be1ef45f149cb857e5b9a2e1cd591056170c39a49ad91220d2c1a689071f6624dc4168730923f203c6f541b994de31b412683d714ee326c398889107520e940dc86e50e6a4274699863501e603e48ab8901123e424249fc75d0dda1d42498c2151f86276a1a0c2f106811d3e1ef904a80cb0b9414f403f8bea1dec2ad403d8ec61d3a01cc24d11ae383c549889100c900be46b8f9f2365009e45a815903b2120434c80f1285a24fa00ec3490bf2056c07680cd21f624c44d64011868e5802007c01b1396003c008801300363d3ca0f803f144a00f431b924311e223dca1e92c7142a494c0098011001e00e4013801d005e4b4c0a480e301961ff481d4a1580260044007981106c65a1a3fec489078e0d1c845403d807e28940098011001e3d3ca0f86372486006c478943d113e0044009885d001e00f495788f7258e4ad4200840324a640ec815824d0912115c53e403f90ba006c0088013001e00fc01387fd113e156447b84ff11e200f48fc47fd80260044007801b1e7a285442e92d31fca29948158a4714ce336cc0883c120761ff423d916f258d29960098011001e009c3be982a948f004c008800f00363cf450a8aa7255e22843be902b148e5834a1e4a4791e2006a509c69722d9283e3bb9150939723eca9f46cb81c2078c0a2401b8022003c0098f4f2052393c008800f00261b2c00d941f247618e49218a0f139640ea507c0130022003c91295d501c619a43438b450c1a4b1c45384ff18a228524e5ca1324a640a4a0f863924860044009800f2476393c365801b004e4b4c1a3889d14e229ec692891b238e))) (q (q (ReplayFast.packedGroup 6 0x2d4c58b8bbf2ec60d3c1e7824d1c1e26cc705882b105a26fc4e8841b20be12fad3bcd93180569d67068c8ab4e711ec67e8a64820b005408291e6b49f0d8c5748898ab5369949bed9e32b5201349be8e3d17514df6cf188f1185a228c9be8bf506de69ccb3d8c0f349e1d6460192b50d2e69d2ad4d9e311e230b49be8bf50eca62fc95a8ba92cf65aa4ad4407b80f601f441755a9ab52693c8f88c02b4e7678c5c883db043623c4616836f2cf64df45fa88a308ae693c601869734e669d65df95a91aa169ce380977915f269c637a8ea4b49f23c46168b53162e2b5486d80cb01b21ff4d278ea5177d69be10d9a68a0030d1c10d9000a6fb5014478937ca80b1d944fa91cf020f041ca02537da6fa49a4d36c04d1c7b100491286d31c79367e6cf8378a6fb51345df8ba9068e30b45a98b1715aa4df41e388f718564d548028d25336169aed278739020e18bad34d04b08ae3ca2ce7d9532b96149cce75a67b362699647b8c2ab363366c83f87fca89b0fec7dc8c4b0a5251340e899b1112e60daa26cadf289966c662585291f720744c1b850306ca0d9ccd85417b12a61ecc5983b9282d5136a2686271a8d698e0e89894b4c323ec3c15a5f8cf6181c305948b09f62152d2ec8fb0c3b23dc40094bf0c39696e77a9a59b4ae374a30ec8f72a3638640619a4511420f141ff83f9260661241a390db297241d406584e53266261430e49818912115cc31461daa3653546198c25182630acaa58c1d21a2260430e90cea0eb19cc35297991a0e41d2d2bc6931d29409e813870c9d1f309c60a8c331d1e370ad2ac8410ea543f63b383f921f95eb6bd68b6707ba2e62be5c489175d386693499e321b652e43398e18a417042c90551cfa39e35f287ed0fd147e0bb411f4e4998b6115cbe58e48b4a714acc43536386be4d8ad28c313053d693e37b86f9011169360358ed92db5310e1ff8c42b497149c5845a4983420bcc1c68470b48b691406188f729e1691e5d388ab175d6916d2188e934573d2cd158c24b487655461388b11811690618f8274b47f23ec5df5a3d91e26122c41c817310500e63948b7f175e40442448038b47723c460f51b5868e0f6c8da5a39868e12249ed594b87b6317422b994b150d49369268650b46f466460e5a35b1ce30aac84c9cf20f55a365d4990916fe5a345d15877b0ee2df2d19c7d708b245dac71da3131c62d92d18c3dd07ce2dfad17d14b087d68b60fb8b68b45722c46035a29909621340075a2784be337a9b1c35b06c251349b153ad8ace4eb2d12c6f506364174c8198c0b4474a8c5ff545d8c5218bca2e81cf26d21832a4ecbfb0bf2302229bc9b7193634cc4d98d6d0db609349a5821b293a14dc6795a2189062f2ad0fd1f1173d53de5c78b8529ee2e1a064c0c90111404e8098ba2986b141461a5a1d833248bc21c82070595043e5ec8349175d00ee087803aa7974f2c5e888b51801686e1ff8390b4332fc434b8bfea06340c45fe51cf8eca148462c85db339d28961ae8467239e10f405f8195144949e62df82af132227ec040869d0b19430e8618a5aa1132f34af49089088e49e2d0bcb8f0f8a2e2ad0ac80d1239651690e920d328a0e02d09cc2d17a6300c5fa9a118d2e3d2291ecec9247a12ba9b1d3630e95683e06b8e02b41b149cc835a0ba4c6193ad04c2ed067d399e3768e66b40f0d7c1b08088afa7037c1f983908d671accbe95a03880233a2ca7d94f071d350e1f38333088e120c6a18aa0afa71ad4007436b86d60222a19c5d727ff073c007416984ca1d8c76f93e7039a4b0ca1994050df21d4c089810502d24ffc02586b9047e0a820b4c2650ec61d4c9cd800f06765ecc0b4854b30ba221aa27c3f7289d5ea600c86f91f295e5e4999495932a2cf2528cbd906921c043c59a03172e29443dd97d322c21fb4619844d1c022a1c4d493fd01960384bcb837a94a3680c377836f0e3e14045288c332f5219f48479495209d29463778721041a680c5cb8bd9340e2df41ed8d8f0cd2182c07080d914a1681e5ec844d0dde1c841069a03172e636c5f5834907c20de44d58d33340b23ec5508c2cb4071bbcd0180db8e3e1c8428084f9046608a4037808901b664aad01cbd90e021e2c3dd97d30fda30cc7008a87135230cc52f8bd9089a0d241e2837b01964ff2bd4c6ef0e3e1c84bd48a85340348cc2ea87b2b19b0dbc60a98cd33f967fe1b799fcb19b0dbc60a984520ca368c1b598cd011167f637790651b463eb41b584f9011167eec7b8facb0b761ec3a88f952a9e616a41dc8391076003acfcc1c503860f0a872d0e511794f4e3b493d2adbb2064b6e8864b3ef1b6c3708256b3eb2174c548b970b763aa2727c0911c9d2bc65788e99176d67ce48184e912093cde1ae843c895b1ecc2ea87b6823b211c79b408b86ba022c64484ac81170d74162971b086e126c191910701160e5408e8390b3771ecc3dc85a50b050476049835d20ca2264317823b33761bec08e806d0b063db2045c35d2e360b1421b849b220e128404780bf032a35bc04544ad86ba12b41c78391138e10dc21e81c933e6003a256c35d07ea67dc4e382c7072a226437d80892cce02fc21c99f5095a003acfac09133ea12c2cfbc437087a67940e49107001e67d6360862cb3e702fc0ca81770d6e5df49b559f18f7e0ccc6f58b251d5a2034409886f0cd6) (ReplayFast.packedGroup 6 0x3e061ad96009bfb21146fe4367a8b203720bdc0c31f0103761b2817a81130374044416782ce02220b0c161011105b60b680888227044c04440d581aa022206cc0d90111035e06b808882e705cc04440c181820222062c0c5011102fe05f808882f70d9c04440a98152022200bc01702f505de00b8176802b00540bd5a89802a05da0bec01502f9045e00a81168233005408c411b802a046ad43c4a71af56a166158b9515422fa2d41c22905360a743ba804ab5032134425801ab4ff4d64619978b316a235a91dc6ef2476239ad3ed78b0d5e3bea06fc3e907d60f4c1ef8b9516f62f0c5d680df2eb969ee3f49199185e4584344860b20360384ae78be89a8b03843448d44b41f315c46b59b786d6368a8ccd1990ee65f7c8b09455336e5e6405e97ef21e61a24cae860ab36f1fb48b09677233251543b997df29561fb48b087e90fc61eec34499eb0c160234bf788f1034252949ac94e3336e4ecac66d8cd276566decdb8b9f176a2fd42448e0cb36f66dc34b8af1174166deac38a911a4a66dc31b8c5b173966de62d8b64aaf718dc5fc54558ee6636a8ccda0f0fc61fa44789a6f33fe1eec3778ea528aa3074bc591991c8e3782a2ac6ef0fc64584a5588f134de3a943f499ff26b25f7c3f687bb2af667acd3d9454aaf755eccdb869730272e840fb8bcaa8ab0054344860b302618a4a2a819b0b961b5ad3dda6f0dde1f8ca5588f11d4a1fa4cff93592fbe1eec34999b7a0aa560c5488d25336d560e46a8f492b0569e60ce8193294969de02a8b76b3ff23c4bef99ff0e322b9c8b059ff975e67fc9d94a518ee267fc5285865971261945ff5a6f8fd223c43dd87e329565f7cd33900308f6458434487ed27c23bccc2c5a67a6b242dcc349a6715aa2c5c5a98c1900aa2ea45c88bbf31c60934abc5a67b0d2699c5cc8b811776205c8f15a67b04e383401c8ba49c1b3d0c74c8457150203a4c318cfd0d26235c3168e0cb16b62d46195a4faf962e62d16c8170912478c5c05a139516032c48d949f03aa1312d07c77131b531d663a811ab3d71a24c2c58d9845e082a571cae316220222bf2c69709122ed2befd92d22c15e36d028b7c9a87300c5c48c0916de2f2c6a18bdc9c1b205cd0c4a63983a298c7069a36adcb495c4d34adf95be2d3404454aba2c23ae4a5590ad2e8a6732ad4d7df162a2f5aa55c7ed0cf61fac352866310aa182aa21c2292c994e86d168b649d731fb433d985922c24e84b728eb8a7431fb43f5885521b53ae63f6867b22c2199433187a30d261a94652974521b6032c3f6867b2996418c06187e90fc61eec80d94b92ace553c7c993b31d722eb49768b9a9d7354349d08eb920065eb454989851c1657129d9ca51175d4d5677e943b1989418e8b0816b0fda19ec33285810f4e0dac21e94ab1a710dae1b4836a934f003c42389a6988f1954831856c8a9b510ca3f4105912e0efc10291e680ab01545df8105175215346018c43818630b45a98b1715aa436c06587fd34c915360828ba900aa2efcad48c1916a62c5c56a88f1185a22b42a68bf50bf21a5cac38a931c1623dcbe88c2a8a9b22b45df848917520f1c1a38b53162e2b548028d2534cd0d86220973e853330ac45393550186300a082c0e30c1a1534d36810501c61004ad484e506c20d7c9128d07011216ac14c8397088223348998c2b18423c8c52f8c0e853308c414c8ae9833e01ba1b0c0e30802385c8ad8c430462022427a99eb00dd041600a801706c26364d079225046a16ac623405580aa04146208ba8820b0154082996717e904164788c2d0a9a2f94ad48c190a1a184c1b7805531b20fec45088f72972300c34b81051526381c6e98c212766693c3b9967a820b23dc61683fb2b525f94d09405591e20fec45080550e365d8c5d48773185a07dc5e988f72b520fec45080552b8e300c2a694df17ea30b434b877318322f941b197e5020a2a4cd278e072f1a308202ac8f711e2303cad4854d29be2fd42728be5183230b402a951b2bb24b9a02ac54d2b520fec4508c2d1856426460794df17ea2ba47528054a9bf0434879405580aa1a4c34b9a7695d32ba494980d932f901565f28c190a1a2f4c24192eb00aa19a4b048c0280ab17e436d91f10a2e2a4c1a28a0b1c0e189402a94dea76756a44788c2d18563064a5c98d918062ba4cb38bf50d2e181c33492eb1d4a4ecacb3d4571f715c9684c8ad71c8a1ec27ddc3470db60f247dd454dafd623c45c895a918325c945df824d079e69945a98b1715aa30b4b54854d2af25e9c5d45579aaf249022a6d7252d5269946168b91177e15345a98b1715aa303cb9d8ba908020d74cb3915aae770f3c1a39a6eae4b15345c89a652b520fec9368363020a5c945d488f1181e086c1ed8457185a5de4d278af898e719443278183099631cab92d5a934ca22dc2a6973b17ea0fec68b9725180649b4607836311e230b434b97e515220284bbe8c20aec7038c943573b86c60fec086960123ce651ca7a454d8a9a53264788c2c8a9b69945e98447115256a4090976317a607dc5d484011a2e1534b928c028a9b699445b926d17a607dc5d48d170a9a2fd4200869725d619a407194c90c22154c0cf454db4ca2f4c0fb8ba90802234422388a92b52048468f9763021a0d6c72683bd328e479c1338ec91a6e18ac2a6973aaec72f4c2418b911832)) (q (ReplayFast.packedGroup 6 0x385484a89050082314c1248df09c2b177c9a883a10bca164c5e38ae51c2a2244aaf597d91e2400acb3c48728730764261542987422a9c5e390ab17a62da4c16935115722cdc57d88f124d233a45ec900316022e0c47b833300822f5c96b83ef3542207440f8a8715122a2c6cc8a5d123650e475484c303121794a14582d874253f41d0982d04770fd4ab1835b07220bcc553926919d208ec00c997d0059067e1fa8aa706b6678cbb1915d009a0bcc0cf806f11ee3522c16c3a129fa1832b11c6c90c5153f61ad98e911321bdc0445487839a04629a8d3511792521cb1183a11a2e1d945e38669244a53f29a8d4872c460e8468b8759179a23c45ec9687170623ec5e986690c0e13948968bd10dea60b426b86290c5e1ab4358943520ba4d42c16c35b1a2e1d643b286072132182c47883f5011200b4722826b0b4e0eec66d99c7095e0c6ca1a87b4ac470e84a439687170623ec5e996130cd22e6c47b8bd72c46652c5e48bcd0c0e1d64376901728a61404ca9996301ba660ca9199c7312a5f8e7fc83c2ac472f5c47d8b9b17a6584cca58bcd2c462da4334901b0c6e2f1ab11d487074223ec5e9961333c64ad447b8b830eb22f5cca58bcca90f19a455c8b3715f62ec447b88f117ae2f64a438b9b1fae1ff2a43c3a10cd25f8c912988d074249a447d97e30cd24894d578b690c0e13945d88b83079e23c45ec88f717ae584c59b8afb179a4b5c84c9623179619b43359487152628ac70587050e1a224436f921f01d660b2a43c6070c1623ec6f2869326d6622ca4399c6afc70e849348b8311e22f6480188f717ae23ec5e996130cd22ae459b8bc92fc614c48158bcd2f3e448c5e88de521221a4c5e58f4d21b6631e58e8088afc72f241d09269178e69b4a7e575fac26652cd5555238742037408981150df209ac51698c70e9a2034a1a95229a971a7c6a5562d8a4258b2a9dcc8b1122384a1d0d7e32ebe466437783a10ee236421d0d7e32a7623ec5e988f717ae584c5e788f117b2205ccc58b8307422e6c8f187d5066668cc1ed90552ebe1bbc8cc8ab9166e2f1ccb38bc90a1a6aecd5e97f9179617e434b99e10c6e38ec5498a990cda282c48d89050c4a13144b284d2b57b1c6c95a94fcb577659c5e48bc733162e0c1d08b9b07b623dc5eb90552fc65d7c3779199179e23ec5e988f117b2205ca5c872517960834cf08a931352381c88d8da4b2cf54ecd5d94dfa9be659ad5dc3a12fc65d7ca9d80bd0dde13e4c94c0dd11310e86bf1975f0dde23c45ec953b11f62f4ccc58bcf06b640ac68b9929178e0134ab38bcb07422c645e443a18a1a17e434b99e10c6e2a4c5b48a0b0742657e0748624aebf2f3cbf188fb17a623c45ec881711ee2f5ccc58b8306662f44a9196812056296ccaf975eb41f044c879553b91f62f4ccc58b8317620f3cd078bcf049a5f8c8158bc734da2da402086371be22f244be8cd5325a54ec5e89ab98dde2c62d07cbcf33162e0c5d888fb17a62e6c4788bd92e8b205cba2598bb32e6ae41ff8b9b11ee2f5c82a971f3316100c5b48bcf11e22ec45ec9003102e683ad5cca5f2fc5662ebf797e2a4e3662cbae9271353f1bc4044599791f62f4abf1cbcf11e25f8cd5558eb8ee61c82ba2c3db068e12241268c8b1c1e26dc44498ea85730ae462d5613ac265c7a9e5da9f27955c7e5eb95a901862b6ab09d61311ee423c5ea561391da2f62a93c817332d423e45788d12a4e3dcca86888d11125c7c33e88cf0882423cb099ab90af20f7cba25ab98196584c4e285792e8b5b6c5cd571f8f7652ac6338bcd2e8a2da41f5889d14e235b4b8f8704b56f09941b383c2b56b171c1818932b567681c1ca5ab19c9a3ee413090d2b55f355c0249aad9c2a14843668628b55723dc5eb48ef91de2f62d54c2330d1552560c59494b54f20b4d514929ad962ca4494511d8fa6114c10e911c9da712347695aa5903e6a8e24588d6b5432c5496b88bcab5b1a4c31395ad11a96a7e0619526b53b25e412b436da0161c1c382821533e504de8609a9b11320db406281fd0406572c07486930d4a1ab435886271ee6003c6668755027204dc18b829b11a2400c46c8a931abe3eac5d5996517810db68609a9b11321a1c303801906da405c27884d709ea674447c862928ba4ec447b86ad0d6204e40708137119e1e24007806f30ba098c178829ab5371bdc37c96669bdb1ce46f65a99a2c256e2b11cd6f0d4a588ad4bd3610c0d6a562909962b527430434380e1202e34bca068eed01b16a4611980d927f96a3e0e79434b51b00ec0b080c8b517182c80b80d8b4731dd49a659838bee172c3568628b2bf296c52b8e0719fa38b4d2b8de28e771cec44c591baf7e646aa16c88d285964361e7990c98e7008463955d787ce575a16bc05f05ad630e1cc995ea1d72c548755579878e55e2724c36f1c914a562fd92949a7f228c69f580b8db6602ac0ec8d1303926c61a389b0aa47548cc61558791a2561a9cec0dd2739457e448915eb1b30f1cd1c56dd8db65b72c08c8d130214a76061929ca54b0dbc9525809916e6022beac6db2fa914560618514ac2b0374b0a4e7b87b639ea9a7c1cb269d5e0ed039782892322bc24858b78dc6660a461c8a91185260e1b28982b05705b4c5b57d386be636221ac369086958061ad97d2a8b320d4c15536781864d9a8e2c3632389) (q (ReplayFast.packedGroup 6 0x1ac496645ed8e8e63d21d7c3af0bda6b02875c7d90f96303275bc5d70ba2197a1d7ceb721d6149c06e83af15f222dc5078ff907866b2c086875f21134224d504eb7a1d614a475b800f03a204543164eb7a1d611ec57c88b705f609b4252849b1e8e52dca1e999f15f222dc3b18eb70ebe63d275bc8b7357a3adc44e8a7114de29ec0528d2519fa246caed8d5311761674c269ac6b33f6b2c316543da1d622dc2528f47296e09b423d852701ba2be43498627077e0f1447d8dff31e9504e6ed811307721bdc3aa53278d5a50f2904c76304ca1d4a875ceb71bb60ebc57c88b70c5e04340899aa134961d7c844c63b31e93ade57c88410bda6b04507c1151a3917b657c88fb0bd91afe45b8af911f663d41d787bb112e1be437b86bf110e21043a1874500760f0c75b87468d7f22dc57c88fb31ea0ebc43c86bf0e8f18d4d6046bf8dee1be444b8af90f76044c35f87470786347499346bf8ea609b4cd545ed916e63d431a83af95f21eec45b9abf0ec26b64d6d9ac1333e0ebc0488093107e669428f85ed1bb62c2444386bf31ea23cc19f94b705da283c5488d250c726a8406c97630c164824c1a4a0fa96e22dc7a383270152225cd5e9a17141e12bc8448f8b306a18e41f99aa0941f0cfc17782e530be10f423d817323e265ca35fcaf9075e6afc2f6851f35b21d848759412875f6afc1d78af90ec217d4ced43afb57e6a1cd6c83af00926a8457c9adb358222dc31c8a0f31e90ebe57c87611bb20374ccf83af01ae0fcc1de90e330310ebe57c999f075e1d846ec80dd116e6b64d5e9ae1077a0f0c1fd826d31ea003c2fa81e10ab6050c67288b70d7e19a436b81cb019160664208d7b0ea50ebe06e83af30320ef21d7c7611bb203741d783c304da003c0b680d901910ebe1d7849d34a96a1e06e9abf333e6b6cd6088b735b26af4d0b8af90ec21eecd6f85f511f663d4d4383f3306a6b846a383c3015209b43a4800f110e23cc193833f1e8e52dc17282ef211205b421d508988ae42243e28ceb17a1422622b8c0d16162b245a38bcd2bd242243e5904b069246cc4d493db139e4134ccd9018b5c322dc57c88fb31ea17d4d6c87610f764c9c24e9ae0a64f2104993800eb5c34f2cc1a8457116e6af40f081d10dae19a46945a87916e2be406e88fb31ea17d4ccf9ad9357a1d841de83bf04d61d1c6bd9a8734c6078424e94b70dae051c33480d720aa34a2d6fdabf15f26a84d6d9ac1116e6b82ccfdadb358222dc57c8761333e147c28d9adf35426b8631c9abab5bf04245169632b33f6b64d6f81090092667c57c5adf95f21d846ec9ad910821d4c584826d2c66003c0249add8bda156ad6dcaf9359b1d842908dd913ea0454d665ad995f21eec132836735b26b6cd6081150a423adc1e15adb95f222dc3dd9ad707f263d41fb863935416b66132939b0ec2003c420833b0bea221ad6bc26527360d9c3b08edf27ce07340078841062a5ecca13854b110d6b5635d86b7001d6b4e60587c5182d6b46c7a9acf91f62be2d66c8413496044ad65c5270a5204545168112b2870d44ca141078c5e18a4085810732f56626293852933116b264208886b58f6b1460687db307d6b163e687c530796b0e3e287db169e24a460b5ac197e61f145f75abf97c61f145ef5abdaa366afcd5e8b94b5576aacc7a5abfb42e546cd5ec3e9357723ecc7a5aab91f6546ac1ad83517456a865ba87c516e1665eccb81c73511665eb3c81c702ed576e7a9932d2bb5662e2d5802ca383356441591c0b05b4b0c1dd575f8ed20c2ab8fc75d061559a65cd806717aa2ec49729668ad6720ac67a4f11868e0f3422f8f111a51548e244874ea85322744488a711ada35cc7ed837d25bb139484952438d3a123446c43738db635b469289db1a9e0dcc45f50eb87f62a9a385c3f924850e861068d9e80cf23ec1d0870b28a643ac5c18bd306660e84385875911ee50a45b4806717360f745eb905526a223c45ec91851516246c2628a8713523664b098e7b08f633a420286ed178e01046f8812f0c6e090c1bd8bc930f60d14ce89523078543ae47b806717362f5cb8f83a128522da49a88ab9166e2bec875470ba8522da40338b9b26a20e8455c8b3715f61c2c47b8bd72e3e43ae478968717b22ec400890eb1d463f1c5e448ef8d263162385c06725ba50a45c18b9b179a2da41ee870b048623bc4c399e9332d23be0338b83179a2a2c47788f52ebd1c2e3858a8b11ee23be0338b9b26a22f5cb59918511de2f4a385c067173650a45b483dd26a20e844d788f717ae5c7cb59905517a60e041bc911b0ebe43d4065889317a21f144628a8718fe1c2aa14c0670742678ca1483fb215633a4bafcb9b179a2f4cbaf8b82ad672f5cb8f994aa8532ec41d099e31706019c5cd9aab26a22ae459b8afb236a5aca033c3a100ce678c70ad8bf34d9019e47b83a111f62f4ca1483ff170649941e2982d17ae38543ac86ed11e22f6480197650f76662c3f6806717a1662ec169429078a49941ff83a111f62f5c70a86ed0eb25d9438e87230a02672a38ec38b046e1c74cbed3610c215d9639095b9046e08bccf5555f80821bb43ac8aa11be2083412187211cf21eec40683ee9c2b2e0c5e983332c262da45d8935115722cdc57d8bcd25ae5ccc5438a89151628ac6cc8e0b14ba246cbb28ea9224e16eccb3997d1e5a) (ReplayFast.packedGroup 6 0x15460a8baf172e115c10d994b1d1e4d64ae586a51ade482c4e59998955f0f1447883a1130a1e0cd35944d296e015409094e52a362abc24494952a2f545c5bf54e5a89a572c83285270c5218bc35899bd027250d4859921931a21832a5bcc33175a2f0cae585270c5218bc34986a501d23b9e9ac9964930b0e8447888f711425e6495a89851dce30ccc5a96651c1a61ba773c8f102420e8447b88a1256a0154bcc89851dce2abc1e294e5114652dc3a354e5975e2e5ca7284570436383474754b78c2e52dc5d28b7f349e3834a8bd79f174d52de7739495868e5252557c3c5182a2abc5d18c133112525645184892106316a773d51b1c1a4c0cc2490b70f9e569c5c5974518153836ce88af58dea572a4c2c3c500aa019c97290032b5255fc82a8985251e1f3caa84985950e2a2c69289a912362bd48029896874301544789845074223dc45092b5078a3834376996333a214a42d4949526b252dc33486c926c218b4074810b142e003c776822d04d21eecce996bd1cf20d14033880d1dce261401080672a2e2e5c5958aef172a591c5c05517a006019c73d8f9d1866630c5e14ee796fe3b9c5d654b791ee23c445086ed33a252549ac99630a520f1495a98450c1652dc06580e101b21ac4a06800f1dda08b413487bb33a65af473c834500ce20344c28b7f32762eba4c2d00300ce26146198b951786630c7ce54b7b09e18b2a4acd6f0272436a706c8a1078a23dc478943d1c1a3a7e35286731d3d383685b9359007267f4bfd94b734ce68b4ae643a1b08a013402a88f10eb223dc44f8a1101d204341d095670f7669bc9f0980134ce665ca06847b20060bac21d43a18eb223c485b956726b200e4a4a8e0d2ff62f1437799b708ae4b6c1a3901709f20e82706c8f10eb2559c9ac8039216e52549ac845725b638345c08bbb24022ef437799b71b46405c27c8345074319a41d087249c1b42dca4a93590912383475194b70cd2405ccdb4039974a2e64c138038a16f62d485b54b7b0e25fec99795bf0f7e2e3cba28c16a92b019c8a1957f03ee111cb4e543d80ce56a48a181f7174a00e45cc52cd9482191c7a2510d886e443421d5109a21245c2900c7bf2b7947d640d97b8a21b05dc1b550f186465702875c7cf251d16a62d485f6a1930f9c7d443d5af1e2d941ea8b98a113135c7d64f6188826792767cba317521f3c9478a871abe3b3c7d58baa9d9f2a2c48d8ba916fe3b3c7178b989d9f2a2c48d840f175223449818b7f289a4154c718ece83eb59ec03388d12afe55543e7928f00ce59ec0fb8b9f16fe2cbc57988af15022a2c67e89bd1236432482a968d09060ccc769881d097a13044998c533462417cb4789631316106c20e81dd00b607d2723cdeb1a83391c91c4af99746341c68b980495771bdc08949979ada44323a3c121080610045c082b915750ebe57c88b7357601e645b943d00ef226c03b9abf2a2e01e4a6a8af9116e228c1d78a7114ee29bc6928c9b19fa1d1c185877b238265ccd0b9243240257523a3c077357e2be42fa83af14f6246c5378cfd14ee326c53888a32a2e01e4a6a87bb116e1d1cd0b9abd132e4704aea848d03623d04261880d23e9265e03c8747116e6af403b9abf15f217d41d78a7b123629dc64d8a711a4a228ca8b94d50f76116c46086690cda062ccb984c5064e221c4068d710e5e1a4c282865f2c4e15523a3c74707d64224d50474784f2545c45183af14de33f4d538a7b123629dc64d807929aa43ac57c885d2d9247043a3848d1ec26b1cd50805b009e116c0ed97968e8f545c45183af14de33f4d538a7b123635048758af910ba5b7c05282e1120a6b1c4cb81b10e8d3d867b0827921e260d403b9abf15f217b4c3050f1875e29bc67e8a771936228c03c94d52a2e4704b649aa714f6246c5388d251abe35048758af910ba115c6cd97bf0e9e1234d63893300b652527b0c3af14de33f46af9517116e0fdc1fe8f6130c260d46da94aea11301dcd5f8af9116e0f141e983df1ec260d42f6c047326217d4797855d09ae035cb198148875f01dcd5f8af9116e22741e29abd07d60f7c3bd9aa1306a011ca8e9361244901de45b9acf31ea17b403b889d1a9a43c47b04077916e6b3cc7a863b35420ebca5b8f471a8229bc6af908919fa01c403b848d0e9e2364c1a869d25994226a8b88b7075e52dc7a38a6f19fa6a9c03c94d514ee326cb5996c914e234942f6861321d66b1c027845b118219b4cb9893d0d4a60c47dc9088b50f16ac94959ab8e660c34397584d891a61322f6c8b7359e17b2cd2c3f322b543c645b9acf31ea14c403c83eb07be6a84c1a8fb921e23102844c8b7359e4222950d2a1118143c68788c4ab33f0fec1fa80bcabb703640a455d580f25354a8b96c91a8243acd639ac3291e303278bc66d1e2d545ed698079916e6b4445b8079287b3d1c1d7c8f315f101e645b83af1ec20f4c451986100f202946a64079875e22dc7b0951700f11d1e19a84c280f30ebcc3088a321d6354c03c807100e66b1a03cc3af30c222dc7b088a31aa21a4c6a983d321d601e4d638ed30d3a06c40dd9ac132e626c462c9835357e18ecaea9aa080f30ebcc308f41116e3d844518d510d26350417d8079061a55e4c1a8747357e3164d60863923e26a84966d5d532e51d1e44d87470c6a006cc459ac08e8f18d431d9ac13542))))) (q (q (q (ReplayFast.packedGroup 6 0x23b446d8b65175e2eac31d8b9d18b204dc4fa4e5d91b62eac4dc8a7b1d9d36e646d8bab16ca18e45d08b9f11b62eac5b2962d0c762e7246dc40511b636e472e90ab175139765cf8aa710ba33a40734db996ca2a9c31b8b9c91b72dfc5cc8ba5080a609c46d8db9174622843bb8ba92c1a4bba6dccb9916fe609c20288db34c2228246dcba5049a2d945978ab115e63cf45ce80410c6e2e7c05e88a121e61dac0748ba9066637c44be8d3318da4dec4e983ab0752659c242835306a26522340c8d1349e1a0446b8a931abe3b3a340cb9911a2693c6dc8ba516ca223445188ad115e691c5d68ba117361bd47678a6f19fa31b472e88db191a03a43498b9f0c661a04293999d057e11a41b596209d9f35345cc4db99b722234adb4db991ae35be54989cb9abe546201cc8d100710c5e11686f30096045c0488d630eb233a4390840505e24fac12f8064847f14149ac804b0222044c06297ad0e7208fc6198baf185a307c6cd8da3150e309c7038e2c847f665c0749359062e08fc5d6431781d2368c2828317349e2e9cac98ba48e731d643768ce9284a0c4c20282630d7f08cc14f43179ac6024c7278277062e400cb5489830ee61afc11999dd08751afe9e29992862f5764ab783ef152656fc7058db8847f4d6461598b517860d1c1d38e0b152669fc46b91af183a2034612942522c23db2073c6d314c6039c36486850d1218b43148e5321ba1832073ca6311ee1b4c02588f10c0e182c0659059047e135c016806b00da039c79c8e3f2cce35bc31690f31a3a4d643499425062e1d9cb43964b04c65eb4a8d829f23d6025421d806725ca1afc61e8a93152226a4692928f1f622eb235fcc331c662eba18bc607047e135c30586d314c600b40358e3f2cce43cc68e942511ee23c46b793590182169c7229099062e0eb66718bae862f181c27288f7062e2ea45d18b7f175a3b3c896806724322e9a18bd8e30c5a347430384d70c16032c47b88f1062e101445087392b9655fc4e58066862f1ab447b8ff9077e0f0c44f847b0936140c18d9a63346a019c3da86bf1c6508fe3698a630c16181c84c88f711e218a43178e9f0d5a1ac403580690342003c9b4880b005a4a4c00c823f062e22841d688989aef185cca58b8c99c730cc60a86a9985a652c5cb43178196012c44f8ce30ece4b2c130829b260661dc033998f064e0c5c3da951b1aee1aa46194d778692110c24183dd06f635dc25e4ce3a0b2032cc71878320ba42cc4068849312610eca24951b19c6019a74fca391c7e586a671ce331d9e2eba57cd3692eee00b43064a63b25a1b4c0258a630c5218bc35686b10d92515c007860b26d20fd41ad8d1715f21e0c13692df353643c43aa4af984c2503c18a829b0462089c03784f50225298e47b86d311e2338c68b88a11a0e0f1474f8aaf225619a43428a6315f249cc0454af991e2345c47b98491a0e0dbca8d8af929aa6284bfd916f9a7e265c5484a63b092019c801914314c60d3c9e09004a257181ccb5860a9d3f338c45099d10a52681c74f86070c1600b41c580890b4e437ece999c89d3f6744d038685005a1834a6880889bdb148c6164ce38da6012c44f8ce328ae183430393611bda283c74f94fd0f053a7e1ad962f2e96098412e955a9bdb52e434293490c5a03a49b088f711e24d6444f804b26d602440478ded1d3e1e0cc3b852d319e08c400c806704ee0a6c19390df10b60d0404a87b4a1bf6124a8d90df18660f449b950dfabb20f44cba8f9a9d3f149cd03889899c71b4c86f84d70d0a169cd038a110d5a37b444c4a11b25a5e8c31646d38366100468f92251882038c36986c90d0a527c86f8628930b2e5cb528c1e9307260c5c08bbb177a56fc94d891e93071224aec956f07de2a4c3df8e0b1c0e305c7348b8e8e8f260cd584523986630545e28ce3172d06ce47b89850742015447887470ece4c0c0d9912b30920d1c2918c33182a307c22b83c70f9e2abc5088c5a9c2331fc9684aaf91e23a7c9ac4523874223c44c287470ece4c0c0d9912b30920d1c1e384890a4626cc80283a732164d62291c3a1130a1d1c3b388f1036644acc24848926060f1c02a8d25155e18a4316850500c603a40859825136e382c64d8a93235e52bc8328a170df6148c00782c52cb61ee43dd880d1e865892557c8f130920f1c6b9834719c2349424480550d261a94ac8935915262a647088aaf123600d4b6f916ea257283c7dc86ad225545be45199b0955f381c7058c13183a3634282862f189603a4c2498b5304906ce1d088f1130a1d1c3b3930300aa019cad48aaf1866304c56e8b5b17d23074d1b961d15262a44282850b0a12382c70389bf189636140d99848955f0e8447889850e8e1d9c9819055155e537cc244aaf80ce0d24ad480550732400c55783c7292a40143e78d25168e2c2c56499b0955f0d2460a8c1f21d60f1c3e78a118db62a1c8d38a2b019631fc3824747930a0e843c1944d00aa23c43a38067200655fc4e58c15175e45bc5cb49cb83ee3b3a3a3c8f1130a0e843c1944d34d6013402a94b71396228c3a38a1102162abc45198270912482ca8d94952a2e2e8a905d5cb286a22642938e1d0eaa0d1434982431c212abe5dc8b8132962e623a3c8f1074226143c19a6b289a52dc4e588a300aa2abc5dc87cf0e8d272e47883a1130a1e0cd35944d296e) (ReplayFast.packedGroup 6 0xd7460082e39132436c159c6f70df20222145c66902a6204445083c511a266fc47b8c25169e2b44589881d103e403c22b828b150e2a2c4d4891b21f6246485a90010cd64574336983f22aa0204629930f132212242419029270e085c00582b305c5457624681d9288d246643087d50fae3f9489381d9307d0a2e40888f7184a115caec8153101a69147a195210f76217c7c986ed20723e3c2828e790e426294272828b041a2e3c550804112314006601881118012f6e5f28bdd17c62e145ef8bdb142a2ecc5ce85f90dba4002896c0f1240d3a3e6058c0d101e303a0a9c8f7296e1d64b9594b70eb21d9c9e288f102a65abca5b8759278a3a3c786cbe5225a69da747d4b70eb223c4c5193c50ece054ca8d9a4510223a3c5cb8ce31bda403c5ec835d1e1a23c4a6f8bea9e1b23c45f58dc3088245740738f0c82a723c4c51951b348a30846128b8f1802309cca58333103a207c5d381531d5643ac78496d70cda19ac9a8844101ce60fc1ae8bf3091a457476999bf15320f9c0ec922082a73084d2288f1184e2f8c5438a89150228ac52e8cfd13ae3aa42f294e50e0a1c3410c81530cda53f6921983e82a71b7c4478b4f15a22c4c921983f1222314c4fe900b0ada054c32954e58a762f8aa6fc6dd150e2a245158a5d0e0a14ec75447138e26307aa5fc1871f7952dea5b94bf2bb268eaa5fc8f10e2552deaec94c8a95f1a44a4fc7110c194f163b295d929921d94aec93c511e2309a9e2c7652bb2203cd1d53c1983a30ac4078c249d1f30b43898c1f0eb21d943b39a4501ce5374671900f06b66694bb18441041a3a3a9d3d82117d54deea5f88a0a64753f4b4853098186419c98483631a063224588867d0cf605cc61582bf087a310c2319302a61319cc9844d0386c62c446815309a972436c83380c3185a58242c0909901124f54b3d5301af163072977c0e10c11340e7529067192205cc8e2866522ca003ca978d02a53718a431786b12eed3e3e3ac8f8e9927324cb8d86630cca174c0074c9382e2324a12dc09304b6547a905c8ab102249f251fc769147d0ca6356800e805f0f6c194848b105200ba823d243126646948234e3386de23c461688f7185638cc6018c430c3a59ea719c63f1842303c36e9a7707ba0ebc6e18a8714561c14272860d019638cc033836334ee0f7422b836f11e230b460188b705322d4c56a8b1700aa032c82c92c908f6127424d904b2116003c51589a9069a0d2c2d9838125de19a49b08d9b123a0b347528a811516482c67e891b1842576492184bf10521bb462981db181e67cc94d52ef8c0e69dc1ee80cb08ae23c46168ad516a62c5c45b836f00aa41641b192c908f6412c4d483811c0e28ac2728ea52416308494d8ca50dda406c11f8c192bb22f947158bf4a537308460783af1649482ed3b86ef181e086c5c893d517ca44b6073863717e9310e22b836f00aa44b44d494b90ce6436c9058c4320b22e445df948b27aa5fbc32b520bb4ee0f741b78055297219cc86d8c43019641645df838129163a9410d86ef181d44b60618c2d34ee0f741b78b5315aa2c5c02a88b7209611ecb54836321b61ce682c92c88b1323c4033834906de22dc14c8b5315aa2c5cd3b83c5185a120c0fb904b21160fe47058bbf32ae59440918bf5318636c211fc589047e405cb3e45898c5a18bc2eb858909fe13e428090f30096524c3ac9a630d92182cc0d80c100de347400795f90e711626a2b862c847f08fc3068ae71472599a11fc4f90a02162445b84f909fe19a447893610d121b2411f862891b70e5c11b8d390c1a0e4427c9a06872f0e4c46d8396a257034c00397b6a1cf1a5434c8936a1bb1da46c14f7d91a247c434b90032fce30f27b6c8ad103a1a6c6b84ecf86ba436c33994b91a1a5344c3f80be9cbb62bc98088869b730dac73e4a7d86b629f24f6c80d10c63df43aa48db912e6604d0345618d1611b42b046918de66a7a2b0c6910d1634bc11b8561072a225cd03868189f21c922b0c68b046e1a4469786050e4a27b4d4f413791f60e8208ecb99304e2dfc46d8bab023a04dc5d686810ac22eba340c1370b8723b45d645618d0223e4808413796fe236c5d5811d174a2e641268b65304e2cbc5588af32a3229c453b8a6f14f6297464d8cfd18da246c7618b9b026e2e840618baf349e1a044518e9b0072170cd53931d014a3cb41d5880d1aa203bc34999a326122e8a09bcbab1eda229c5378cfd026e1a4c3578d51175d04de53b8c9b14de31b409b80e9049a15841d28891332a1cca2b0c47b2f96239c40699950e6904de12683ab075211ecbe588910d5e3bec709411d91b62eac5b28b99304e2dfc5978ab115e636e472e8137175a229c7678a7114de29ec69289d919fa246c31c8b9f023a2ebcd2793a721ce35449218d53014a3cb4349862d01d20e9c1d5889306a609244968c5312b62414481815d0cd61584329411d9732609c5b288db1756397431c8b9f023a2e6c859cb491f6303a468a411d96ca236c5d58137175a2e645bf98271cba3b3c31c8b9f0d5e29dc52e98bd216603a408e8ba72646006c7d88c94a16762f48598ba7108a325400785290c5d42cec5e8b7f1f62325400785290c553ec6406883d1f610476c5e88450dea520c64a847b001e0eac121811c9f632ea41999680826f236c5d58b65026e3db631c8b9e826f)) (q (ReplayFast.packedGroup 6 0x31fc9ea8bc5068e0f1c8d380cb21b633bc8a686dd1829258611f8bfb185a309c1458a871c0e45c460f8545175e30cc3df8a8914ba04dc3748b972d0e2f141a38961182a187436e914c92c32e5c5fd984529b508fe6138c2d18661efc2a2828b1512297454389a9145604dcd22896101ce06cc025898531521bb43ac9075047e097c1149a51335d26162a29a45184e0a2c5438a2b135225840d98b7d175e04dc07383dd1866115c0258c2d0f7e2a245228e0b183e02f4c3990f31dd6261415380e9064e1dcc83a97ef047e2f14379822927d665441054961985a2ebc619896116fa1efc1ee8c7f27aa6584065860b0c1a33bc36484e5182a31647f7d2d1183d31fe6198c2d172e338c9009453183d2586bf59405172e480460f470fafda2f122a2c137184e0a2c5448a5d0a8a2e5c47b8c2d18661efc374cdeb18591516bec83ff0a8a45a40734545984e0a2c6168a871c0e49a45fd8c1f22e2355c5f5428b8dd21514c96828b11ee30cc6138c2d182a1ef4d229541117a3c3cc678669088201bc303860b29d213d404446e991ee30cc616828b184e3c3c22c9a45182a1ef445e81910a8a55041ae86dd16be2b845918137172e62a452d8a5914562904050890b2da632f41fa82111b5640b42b48647178a24041a9899e8a8b23dc6198c270a8a30b2145c8f7184e30b4619828b0a8b4bcc5d7428b984e30b461987bf026e64b48158beb2fb22e5c1458deb0eb21bb46749a0314b62984adc8d17078a2df46cc891b0e3a2f140208e2f0d0637c403384f90a02090c40392372d6a0222145d7fb02a7345c1fa835b0e1e2262076c0f101da315209bc28b11e2691440681530a8a52dc09b8c27102a204c86f91dd0dd22ebc4508c7f069e019c4b086ed0df21bdccf79387314602249f48a87041a54924b0c28b296e691440681530a8a04dc4788c27102a204c86f91dd0dd22ebc63f834f26a20d441a9889311222fec450840116fa03cc6838b9706660f143df8b5f15c22c8c3a5874d0a0a090c7f78a8715122a2c6cc8a0b148a246c312863732ce449c8738beb18a6241ca29856912c2628c3ce99f305a267a27f7c0f30f7e397c45f866d0cd611647f789051416314c34c862498ff0a2c4789a45101a054c2a294b7026e309c40a881321be477445b86e9175e22842008b7d1a0e2e5c19983c517f60e6490389d114b62a1c717912726a24e1c3a6824318fe26cc4db8d6d1a6667c431b8c1520562faa9c3c6ed0df21bdcc518089206e3ab29a8c06706ba23c41718c08a40f23c4450840116fa341c5cb8bfb1c1631fc121874d0db21be437b808921b64532374c8f117f61efc45b8b5f15c22c8c9798457068e0f1c54391a71c16032c8d88c5321b6453436c86e90dd61d3448182432fe14776478828b178a437c09b94b702a669148ee8d17175d47764788bc5116e47749e9945319c547764788bfb17d64ad4a6d50df851623c485ac8f718653fbe4e88a8732ce592445f4f93a4a650aa767c0d701913a7637691369c671c8c0fc8fac9afb02241c84c7f97f65db45e24c43912e1be437b8089315904de0a988a111e204da101c60b350e183209bc8f7026e52dc0a9880d34960a2c6198c3501ce1bb47c9874d32a616a4621862d076631fc86d860b26c2080c11f80c527065d92101c60d04063bb49c1831698ff0eccb33936903f2070cce0868298871b24358948d0c163fe413182690112101261acd7d123327d462c9a9b1ab504de47b8401080652dca02828b348a23c45d7813719c5242671791dd11851516a64828b851669941c1c28b00aa57644688153101a151480788a107062fd4d259aaf340e64b40738f930dda5d94a0685290e3a4e0cc2585a90c0a437c0444383851623442a2900f02a6345cb548bbf2bb222841e29a77101a03cc1c190010bf21a5c8f88a931c16282c1d58c350c490e0e46895d902a622842a2900f21b60e0c2c4c2b3113115161459a7707ba115c610882911a22d4c56a8b172bb21ca40a988a10a8a09e41fc8bbf2d5200443fe904b2af22fd406889a923aa095ca4a89773225151614581532bb222842c48c4334ee115c1b78055101a101471986ed1cf209ac11f945317ea18dcc52428babb2691440888f7184a0a2ccf18b8f1212652c2a28fee921323440a98d1f201d15161458153102223dc6128b4f15a22c4caec88d1101a1bb4d018e79256a403c1218bbd2b1255e2145c81111a266fc47b8c25169e2b445898153348a22841e2828b0a8a403c95b8a8b1236242481484890ffa3a7409194469213204447b8c2511a2054caec88a10a8a403c1459a4504f2652c73d84051fde39fcaf145458516576440888f7184a2344d2285450db21bb437b86f93146022463f8ae48a8b054caec881111420ffc5c7833307ea2ef4ac4828b078a2344cdf88f7184a2034d22874d04861514a8d88bd150e2a2c6cc8e0b123637c41d581270985151640881532bb222841fa83ff171e562414583c511a266fc47b8c25348a40acbb298a50f76557c48488bc8517054caec881111420f1446899bf11ee309440e881f348a0a2c1fa83ff177a56245c783331232273c4e68d2519fa15143498ecf240e42d422c87d71e11481e0bf845b1e1254843dd86ed2b7142d65a78ad129fa40b2767c7d50cd63c246008ecf1d89246698784bd224e659cc1f8ec50cd6) (q (ReplayFast.packedGroup 6 0x235463c88d69bdb5b54416848b252d3416c99903134321a5c671c617180d32b6972964289fb1bbc39084fd0e3d321e5bb8bbf1b922fd263cd7e532dd2be62ec998c89fb2a1427e84f323b92946d0087b694230dac44c4a018eca473a4fbc35b310a681a4f6ce5d0f65259e116806e8dd3182c30380e118ce2392354d5d10cf5148e07188da85cf18a431781cf15f10546045814d91f630b2045c85d047e054460a88f71866022c5d78457172e0f6c0a683330dde0eb4cff82e7041a2a140fc81fd0a46043c8a193b327b6227c732452383fa49dc3d985d510b60c8c783914b1df90eb65d78c150eb26332173c14d0032217411f8151182a1bbcbfc87250a020b9c16391dc85cf05340a88c1510ba08fc37787210eb223dcbe491428117053400c885d047e054460a88f70dde022c5f582e7045e0d7c39087250eb2227c9fd838f034214040718605336e50345be9143057a5f4c133863717f6660ca468a10829b217411f8151182a1bbc0a682e7325a5d94a06889f046e236c39284f901110b9e42e823f02a25f7c60a414d90ba08fc0a88c15029a45843f699ea829b054460a852305ce1aa442e823f02a2305437788f7172e0ccc5d783db0a460b9c1d6808b0da630cc026814d01961ba49ac98471d4a2f12374c673068603620a6c14d21b64d620a6c45707b60ccc73d8d9b08f62a2c48d84c503aa05340a2889f07f652849d78720875b30cc5d784572b52043c1d68721113e1aa46cd9a1321091aa633484f90a2b036430543ad841a1c6c9ed92b520050b9e42e808b02a2305429186d317f6048411f88f718662ebc22b8b9707b60ccc3778beb1f5a3e3c6438725113e307c17982e7041a14341d68067021e50f42098d8f27b625fc334847b0502090c1dd901701b90eb660f8baf18662e5c5708b230a2a1ecc9ac8c091d4a20345e29869195a093424383ad0e69148e42e823f02a2305447b8c33175e115c5cb83db06661bbc0458beb16fa148c643872505e60b9c1069a0512fe34cc6b9841313a60de403384bd068a31e2291cb7d10ba08fc0a88c150a4613e4cdb4523972e022c5f58baf07b6217411f8151182a23dc27c93b30eb250f4d079820875b115c1e48a35147a34944dc891b1b36457c262866d0477259c0ee4151a16a0eb4033808b10ba2e5c3e78151116e1c0411f852309ca42646718ded088e425c5d78d1707ea0d6c813880d0f06083411d838f01ca352423b82e924de1ed2291d4b9075a019c045885d17d62e5c3e78151116e1c0411f8ce31bda4a3c84b8baf1a2e0fd41ad8a87151220343c18d9914ba1bd40cf978d1d522df4303820d07ce01049b08685071e49bc4f6934905d21ed21d6c08b10ba1f3c0a88701047e148c37486f50d5208fc45b870129720eb41ae938715c62c440358069058e202c8ee43ad916e1c041d646e9916e022c42e8c1f01ce1ba46828bae8dd3022cd3694dc8d531bd4423880d10ba08fc0458b970f9e05443548baf06ba2b8c1638333250a110463f96208a47139442e823f01162fac3e78151116e1c040738bfb0dd20afc16393610c16148c60f92e7101a2b5c04483ac8a47148c11f46e9811608fc38080e717f613945f598d3101a4b9c60f85238dea398475289f7175d075e272870117d60b14c69880d10924b9c60f4151916e1c0411f8beb11122c549ac8673299652e407384e521322fec382965f144e003c66a82c531a6203442492a3183d022e5cb8b5f15c22c8c2988523183e294460a88f711f630cc6828c2d047e2ebc3c5815106ba022c9ac90db325a52e4bbe84fb09e201bcb708089057e690437e822b0415022e47d8c2d14a2305447b8c330f9e2e5c2988ae10116323c6b68a8914b267d4c88408b8a46307c52888fb11ee34145d78b2315c22d7c5cb8531182a30cc616823f0f1605441ae87cf0db6353c81f8705041a13940eb88bf08820e3c44f840124ca4af42ac808b196622620ebc35d172e30b41998c330f9e307c5af8ae116462a245458a5d12361ba443799f51036164c02289ff140224cc48281d708b613141e283e70726038c5be415186661f3c36d80672b52111c94790972ed62a1c5448a81103228ac52e89bd1a9e40fc382886f0422164c02289ff140226244998905056212040a8841ca70f0d745718f65240e0724d44535186ba1bf4cf780890729481e1ae8ae3058e3204a524d05972e0f6c6168c151866338c3e78457111a3412291ca5111f608fc37a88f71866148c9038ce31d4a2c52903c52311f623dc4fbc9f71789148e47d8c2d0eca23dc11f86f5175e345c2918e6100cd2946528902b175d294647d8a51047d27de6168c33172e3054671821b0f9e22244fb9110a3bb1ecc3db85d50b0545a647890df91ee4d627d4c4831ce207dc54c8b7f12363ea283ec6971c7535066a0886c98ff10dc24e89858936003a4b0c093011e1b122a2c8d107322e945cf8ba1349e2dfcd3a91f0851749b4145902b1e7a100ca2990b6851708fc09b926d348a40ac79e840305162ef4ac48ba7236e2e3a145cf3d080642b481580550ee204dc936854517022edc5cc920125e62eec54086ed051633f48824545847e04dc2a280ff89124bcc07f8e908a8b40ac11f9a4528a600e2145c52120fa621c09e98b327e108fe47b823f17f615145d78c33184e30b43df828b150e69144b08beb08ae) (ReplayFast.packedGroup 6 0x28ac9ea8bc5068e0f1c22b91a701963842387c15103ae23dc61988fb185a08fca2a8c150f9e0eb49ea8bc5068e115c3be8b1526b219cca5c94cb239e3c14272800f1356592c6478fee875b05440eb8d57175d0d069b08d6500dd075e47b8c3303ae23ec11f9169185a05441d68d07175e0d0462e98cd18290d060a883ad11420fe45e28d07175e23dc61988fb047e0d0454389a92222083480488f7186605441d688a108062df46838baf078a0fe45e28347150e26a4789845721f644445448a5d1c1628ac0eb88fb22d230b413c8ae116462d7c60a80e70f9e08741b68bfb293a463c4ba80f30e1e67dc59c43ad91ee30cc0eb88fb22d230b45f581510ee61d9c60a80e7183e1b6c3e78bfb293a24c45d7894b150e0eb4515914d16fa353c1a280e3041a380a4a5c8fb185a1f3c11f8151117e43ac2208bd929d20d74588808934350eb647d81510ee6039c9d3434183ae45a41a0815117d6075c61683ad0e02039c5fd949d12962ebc1ff863716fa038c9ba93fc9437289c5408707117e083422094e692970eb460f87bb12631b6c286815104f22b8459188f718660dcc62d8457146a2a1cbb58d89145645348858705068e0d342738b2c86830eb438080e717f6075c8b487bb02a2678c3b39687235a49a437a925711ee2df40258bc5078a2ebc1a08c3301e60d1c62d8e49150e08347059951053d0eb660a88fb047e45848cc992d0759075e0eb8c1512963ae4498494b82a219cc3c786eb126323ec11f478f845208ccc2c41d7a97219cc0a8870134ba4264a65960920c23dc40078bfb03ae1eec93b929c8e0716041b5441382561fdcb3b4131825e05340988c3106de59c481a41319a4a3804454844d1182167409882df004602e4a8b89bf090658146c38185125e243c5248a1b2abe0b7c381878f0fb906d6b3c8632826335cc1a4844d06fe3494454907f118102e6a8b89bf1ae63494454844d069238044608f0f214e167405c866d036a3ac41bf8021121e24bc4a58991026244aa0dac0b9137e3494226812f10ba3c3c45490a7118238042ce95170cda008c4978991204619244b886691ae60d244ed8acf04f22acca5b8fd881733494454844d118238042ce90a72a2e35cc0da8413004602e41f1966c817306d42098d251c021f3c454844d1182429c78789bf01711bae37797f8836b103c1b78d25029a04bc42e8e010f761f3c454844d118219a46b98349180a3044a83971f2a3a182a05cc0b9030a587c81181eb2386263205cc0231a4a38043e788a9089a23042ce90a71e1e545c4df8349121e24bca18895b12e226444ed8221204602e40f581b488273494454844d118238042ce90a71e1e545c4df8d7306923ac41bf83e50042063c487892f12962644895412f9ae60d2469288f308260f7c67088a9089a230482695171c02167466b82df00c2292c495902d025e2c5c37589310fb904be69288a9089a23046b9841307be4134a8b834919c238042ce8cd705be40b4497899112e2243c4a5837b137e3c3c89590230c92276c0978acf25722272811c8a9089a0d2420d961f060e3faa209c413206a11ec0a6841308fa2f0469288a9089a23cc46080c3180a19b4700859d2a2e2b6461490a7125e2644487894b25e619a44df8d7306920f141ed83dd16f244ac811837f2c3a50c44ed44139a4a23cc45b814d0186380461487cf18220dbc207952d0dde1eec4df96051b0e0a9c0a787b30f6e212c4269233001e104c1ee950927922de2375d5171a4a22a42268e01118219b4c89859d2a2e26fc454844d06921bacafc89da8dd722a437587cd2ba95876061814d2c3a3494454844d118238042ce9517137e35cc1a483df1b5e338482682df205a24ac2fc8b032bf1587660285f917ed315658d8ad918a958369b09092abab26fc7db878f2ba957e63248fc303d6587aaeacf89083d24c66b988a9089a0d241ef8daf249224c20a6c8f1029950c616f9431159d0536a7e93b31a4a305470087cf029957062e987b4ab7b62ccd3154fd9ae63494454844d069256f445083c529f956f69d9877311e20542528c2a714a1569e1b783d517020f2c5b14f059142182c1e28f04aabf34948c289bf0906361c0c28f430b3a22a41a489db0c9219ba9d9c8fb1a4a3d0c8c2859d137e120c6c3818506924104a8b844d115235ccb02907f06f60dfc1ed83dd004607acd3b892f18ba4ecaa8bcd731a4a22a422683492a2e2d5caa88f43230a557c3dd866916a631749798b47169e182c37780cb06f60dfc1ed820d31d62caaaafd5172aab23ec5ab555191e22d7aa92cd6113a1547e31a8b3aaa3b032c1bf820d2ff21c9c377969aa06b3494454844d118219a46b99034aa2f35cc69288a9089a0d241ef94fd9b3641fc1bd54e58c6a2cfa567c703159d46768ce8d9a899f133426754df8cda34a2a6ec4f114721832a6dcb110111532690c800ea96f05445cb83e3186150f630288daa7d355ac7ea8664a7b731644fa81cf022d33de67b886ea7a71584071860ea78b1b841aa899ca76725c41104c99912e0d1464c53878dba24bc4958991120e132c93e879d102a0aba5acc7cf16b105960d281a102ca16040645297821a0f0c1368a0f001d3ff696f8ffd0779473e33981712b69452e06c860ca287006437e91dca16b0bcc0d0806ea04f05cc332974719253e3e24491f09ccb)))) (q (q (ReplayFast.packedGroup 6 0x14c039804f00e209fcc1f8279307a41ac5ad8fd903fa08f26f7c869073a09fc1ae835b166e2ccc7fb903516ae10048558b53026e027404d847d219637bc2615035873a0d6c599835d206a2cda7fbc39d06ba2cdc1ad8b331fee2d6c47b8b57206b21a404e809b08fa130c4e88d5f010d3fde028807500a601cc027807104fe60fc04e809f206a23ec5a981370f7e3fdc4355035964e21a4028807500a601cc027807104fe60fc5ab9035209a2d4a830c4f10c0d40d65ab839d04f240d43b0863b167540d644b89f726c642fc59d4ff7873a0d7459b835b16662c9cd038a5b1c16372459f8dcf8a4e4a6a434c39d07b62cbc1ad83cf166518f66b69916873b0e7481a8b56873b09fc028805300e201cc03a804f1b9e60f431e820d073a014403a805300e6013c038983f013a027c7fb897f1b3235b452d890b16b623d45a981370f7a21a21cec05100ea014c039804f00e209fcc1f8dcf307a1b7431e820d013a027c1ce875f16a604dc3de90c310d1373e31e820d04fe40d45ab875920c22d4c09b8dcf21130e747fb5061aaaa40d631e820d07d23fc26e7d7ab219518f6028807500a601cc027807104fe60fc31e8b2f1b9e2d5c81a8b5b20d641845a3506b87c6086cb518d7f1fed4186028807500a601cc027807104fe60fc6e78b570c7a2cbc1f1903516b641345a987571fc21a0c028807500a601cc027807104fe60fc6e78b570c7a2cbc1f1903516b641345a9906109fe2cea830c63b08262c9a826c09d013e1efc67b50359b9e2d5c31e8b2f07c63f645a9805100ea014c039804f00e209fcc1f8e7d1c05200e4018b531fb30f8c028807500a601cc027807120d660f410d8ff090070f8c028807500a601cc027807104fe60fc4018e0380ea01cc0388053009e0144c1e90c51afe39ba401c6ed1005373e7f7863d165e014403a805300e6013c038827f307e1e6cd228a7988ae0f6c4a9d1df2f7d1e6e03a807300e2014c02787bb358a1bb4850463d84fe18f45ab895307260e541e284412f7e274c52e88fb0f362d4a4a9c63d16ae038c593827f11f62d4c3cd8a6112360f9cbdf96df0882373c59984892aa11e6e42e8137219518f61f4863d0f362cec7088b3f0196038c04c809b164e27d404380e914f2254c099479b8c76380a31ec39508825494bdf427f8c7a1bd413f8b5707d21e6c5a3880316a61f8c7f0820d1fe1200e04e809f1fe222741068a770e422974401479b84fe2d5c7ec8b5b013a027c0438a7714ba1e6c8778b528f37027413f8b5707d2026431e879a9a23229ccbf427f8c7a0e7413f88fb16a623c45af8fd916b61bd468897bf2dbe1104223847b09122cdc779928315c533de67b889c9fbf027404c83e321c109fe13f8b53165e3f645ad809d0136115c1ed8d11098909fe81a827f1fbe2d1a13fcb2f1fb22d6c31e90f5048609fc22b8d3313a60f6cbdf427f8436027404c83db04fd40d613c8a85041a3f645ad8b2f0c7a1bd404e80990136115c1ed9035098a2d5c4e889cf1b3226a40a6827f22220de459b824316660d143a6987b0ea231fc7669a2ea0471f8c811503587c63fc2811c6f5106a1eca7f8c89d19e23fda7eccfd91c91344631e86f5013a02644e889d31b3229746884fd99fb22d4c31e86f5013a02641f4889d14ee29746998d11a19634441434fd991ea2d5c1f4863d013a02643cdc89d14ee34cc143824321e918f631e879b1c9323dc5ab479b87d21e6a31ecb5b0f3618f41f48b568c7b0144029807100e601d4027863d307a1e6c04e809f0ebe2d4c3e7886f14b2349437a83cf251e2ccc7528b368f370144029807100e601d4027863d307a027404d809f1c922d5c3af8b530f3623dc5ad87cf11e2054443788a314b629645308d991a4a246c7fb88bf0986083422084891b9e2cca3cdc2791c922d5c3af8b5300a2014c038807300ea013c31e983d0f36366452d8fd91fdf23dc5ad4fd9813a027c8774e498c7a09e404e80991136227453b8d330f360a1c7fb8e49048608345998fd90f123fbc59f86391c224a1c5934fef8dea14843aa862f022a50d27ecc761167618d431d8b3f1c9a2c9a724c63d04f2027404c879b050e090c7248c89340e3ac459f863516763c4e278860c9d631bd429387550c526a3c3174e49873218f413c879b1c222cfc0718b270c762cec4fa995b18b1384631c8e0381c62c9a31ec63d0eb61d5c3ac8b571c062cbc1f18b3b16ae09e404e80990c6a2cfc314862f0d6250d444e947314ee090ca174e038c7a1d645ab875b16761bd4ce18635167e39840719225218218a459b866916b61a4c35792eb16bd1d0637a8755286a0efa31ec7410a0a1d6c59d87570eb21bd45ab863d07da0f5c1f18b2716662cbc72694e48c7b2d4c5ab809d0132027c44e8a7714ba34cc31e886f1fee15043dd8ff0965b0d745714b15a1124d92567cc332a9658924a5c6ef324124c609883e319c91c3e044860a8d5319ec64943ad857e10f211fc6fb0b021aa41a141d783ae19b4335892e83af230445e845b0fb224ba0a8c15103ae23dc61983ad08ae0dbc13c8ae1164623ec9ea8c2d047e2f14a2a8347078e30543e797eb16fa1c3c62d91a7150e032c0668e0b21b624c460f86f514022fecc5580f3229a12141d4900b12ea67da498c3ad02a2075c47b8c3311f630b411f9455182a1f3c3878c5b150e) (ReplayFast.packedGroup 6 0x2d4459789cd226e3a7467e86ef1f7a36d4c1f4a6188f652f2401c4fd048602645998b51091254f44e8451d8d92182227ec51d09fa2cec31d8b2716862cfc04c8b3314c22d4c23d8287113601d4039807100a6013c04f805109122d7c3578d1511da239c0858b5b101a6a04401914096a302645998287013a026c24484c2968713f4a8f463d8ac2183c28084f91d766aca27ecb4316a613f440682870c792d2e3de914089fb006c59584fd16961da4143809d00ea01cc0388053009e027c028932b0e9a60f437a889d307e29dc3de93f49687014403a805300e6013c038801b165613f45a5876921ea60fc4798b5f115623e45ad8b51168620344e7932b0e9a50046928079112e2cfc62d8639165e0e745934b5181322ccc14384892dbe3e7c74844fd89fa2d1e1439525168702645998287013a026c2618a618912126227ec28700362cac04e809f16a613f45ad889d14ee29ec52e891b10da21bc3cd880f0f761f3c5308b2e89fb0264599851d091213f253cc6910c1d29865a78b470eea648a4e4c6910e45147604c8b33050e14746a6495182ce01ba434d3fd01c2503204cc099165e0a1c04e809b10d229ec48d97bf09861e6c220844308f62d6c59b8687119e0d8c21b843911eb0bac0464869850e22721c9c367318909fe13090d32ab504ce1f8877524e102661ad801b16560fc41438099013609fc593863b0c722cec59f8a0f2642003c965940f04c211ec68580e92dbe27444a881330196182c860839326ee0e4213fc35b00362cac13f801b16560fc43a348038f7e60fa1cec0e327310a1e1e2801b16560fac1e983df164e2ccc597835b0e8e09fe59f8e11273108f683080dc803709fc5ab83e9073a01c4039805100ea013c029823d1f7a09fc5ab809d0132026c40188f916b6227453b8a7b1a66246c1438243049a2ccc00d880d10422d3cbdf84c30f361104223847b165e2cdc1ad8e411eca0f0cb3c86fb1cc1147604d809d244229ea00dc07100e6014403a804f00a608f47de809d013209fc5ab839d100623e45ad889d14ee34cc143824d1666090c53d891b14de33f47a0801b164e11ec241879b166e2cbc1ae83f30775006e13f8b570c7201c4039805100ea013c029823d1f7a027404c827f16ae0e7440188f916b6227453b8d33050e09345998b3f114635c43498fb9164e01c4039805100ea013c029823d1f7a027404c827f16ae0e7440188f916b6227453b8d33050e093459988a31ae21a4c1218c9b1fe2083431d86290c5a2cec28285190a3a04543978dd301ba044c00d86d9169e0b0c1054803873a01c4039805100ea013c029823d1f7a09fc5ab8b53102e18f689f90ca873b0e745a9849991e62d7a1cecb5f00e201cc0288075009e014c11e8fbd04fe2d5c04e809f09fa2d6c24c8b2f07c60e747ef8931209a22745a38243049a2cdc5a78a770dde2ccc24f836314ba21b443783c3101a1eec3d987b127de0b142e993fe89330dbc13f8b5709fa2d6c038807300a201d40278053047a3ef404e80990136027c1f4889d1fe229dc53d8a5d1a66246c75482872f7e130c3e78247049a111c1118499139225aa27ec8ed16bd0f866998b5084ff3fbc038807300a201d40278053047a3ef447d8b5304fe2cbc1f088f116be185c8158b4687c30f8459f88fb16a608f459d807100e6014403a804f00a63ef4286809d0132027c4788b5f102e432c6a08a5b168627c4a5c84e50a810f8613f8b2f11f62d4c038807300a201d40278053047a3ef404e809907c2366427e88f116be228c40b861721962d1c52b8f3d19fa1b4c46b8b2708f612241f38b332fae0a1a27ec27f165e01c4039805100ea013c029823d1f7a027404c83c507ea0a1c1268b3287c323ec5a9807100e6014403a804f00a608f47de809d013e0f8213fc8fb16a601c4039805100ea013c029823d1f7a027404f827f07c3296c43688172aa109fe47d8b53073a2d1c038807300a201d40278053047a3ef46cc827f16660f841fd88a109fa2cfc04e809f11e2559c5af8ccf168513f647d83e109fa1b4a1f0c07100e6014403a804f00a608f47de88fb16a613f459d839d168e0dbc13c8b2707c218dc59f88f1017a2d7c900845709f2205c5a78fa9336e2cda27ec8fb16a60e745a3877109fa083431e8a6112363cf41e2879b88ae5efa31ecb53013a027c437886d0f76402409b44fd91f62d4c1ce8b470ee20dbc038807300a201d40278053047a3ef413c809d013e42246cc8a5b10de21b43dd8137102e2d7c06184fc873b01c4039805100ea013c029823d1f7a027404f821b0f9e18f46a7427f80e201cc0288075009e014c11e8fbd013a02641e498fa847b01d4039807100a6013c028827f307e0e741a288691bde2cbc11e8b57348a200c47a8b5b08ae29e4bdf879b13a208347944803847a2d5c5a98fef04fe08f45ab9a451bde2cbc028807500a601cc0278071307e1efc53c423d9bde2cbc434839d112e014403a805300e6013c038827f307e09e404e8099013e08f45a98e031f563fc453b8a7b041a2974699891b10de21b414397bf0f76203412184430e4a1d5459b84d71b7108f66f78b2f10d2014403a805300e6013c038827f307e08f43ab8fd910063f845ad87bb114a115c4a94fd99bde2cbc434839d068a083447c8b5b08ae4f64bdf423d9bde2cbc1ce805100ea)) (q (ReplayFast.packedGroup 6 0x2c8c01a8c6d006e1a5c583973715e637ec57b83fb11ee33a41ff4037940e33f41b888f1164604bc581808b161e00cc01b8de31e921894589806711161bd46a88ea515ed0ffe585853101162c3ccf18aef11e22c8c1b88b1f1146652cd368af2825f04bc585808b161e23c447d88f716462c5c58f87cf11461c2c577994b07fe2bcc3b28a628e17022c58780332d0e49a457b8e9915e50ffe451812f161600d4018803332962bcc68f8d1715fa261c57b412f81162c3c3768759025e0ffc38583f515de2bcc47888fb11ee283cce8996316462c5c58f94171ff20374451874d07862034a1a91e30f7e2c4a1ffcb2f0e8e2c1c57b812f078a0ffc57991c7136634946b988a71b3641fc6d443ff947604bc1ff8aef11f62c5c1e28035006200cc4c3c489075626dc6998df08e8f04bc0458b0f0eb21bb43a383ff26c622623a3c08b161e1d6437688f7163e030c591812f078a2bcc8e389b3029a019c44c836b06d2268458a412f811633a4587408b930e04bc579808b160600d401980370e8e2cec53b8a6f193631b45a78af7075222443994b4f967629dc64d812f15e65b2436c8e84968f2bfc5a1c63b15d51d1e58d83c507d60fa41e98aeb15de1d1c57b4b41a69a2cde27f86910c1904be59b8b23130e2c6c3948035006e0f7c763889d161629c453b8a6f193631b4b648735238e1b64371880d162622646b9836301ba2bec097844334f6313464c4b37930e2c6c01a803707be2cdc5a18b1711f22d0458994991ad12d0e4c38b1b006a00dc40b904311392d0601b8035130e2c6c1ef8ec716161bbc58f8b3b14e204c47528afa9677261c44e8b1a966f261c58d8b3387be2bdc8e38a3d937229ec6a6498786e223c4591898716662c2a506cc81058e5d0a4c3ca3b130e28345798aef07b60dc401a8031006e205c39a8cab1be1261e5978987147723c45914987941a2bbc0458b03006a00c401b88a311f62c5c40b8735147a326c4c38a951be2235c1f383cf08f62bac7c08af6941b2834bec8af2941b23c459189a191ee2c7c451877300662284bf783c515ee471c1a38ea31366115c3348d731e090f86d54901e81170f8458385f9006a00cc01b808b16362cdc3128a0d19361cd44788b23102e0dc647d8b1681170f8458385f9006600dc31a863915fe2bac59d8a351476326c4d08a770c4a1a5c591808b16161b6c5a088ed163e229c692889d078a22fc4ed844106e20d148ad8af296832d044768b1e96832c2c3e788f3162d022e04584ff167f24d49a64b3b811600d401b8d890e662c2c36c934c87c319cc1f08b1b006a00dc31a8aff215a2c2c763863915d648941ef8af287c3030c591867311f62c5c1f08aeb11ee2c7c30b8b0b203618dc57f43e1902e022c01a8037244a4ad45798af7078e471c1a39883136e222464d8736811700d401b808b16161b6c6c48a351ada0f84b5f8b0687c30f8458d8037006a022c5858d891476268401985f90c4a2cde34b8b2791e20542045c3e116361dac58b8773006a00cc01b88f10116205c39a8a3b1342559c5934b338c2e2cbe47b8b1e964f2c1c2fc86970c490f8601a8037164e2bcc1f08b0b1b12200e64d970287c318e4575863515fe2c9c579876d0eea13fc1f08802964f184c01a80370c6a18e457f8aeb164e2c2c6c48c9b14ee2cac0438aee9657038c5a0839d008e0ff40f09a0706b6047c0a44b278c722bac31a8aff136313fc620480390061dd44a9c63515fd200e58b872911362bbc3c383e309fe18e45758d4510061c9449ac6f30de2452a401c03722c22c4ca4c8e2c87c308341f08c4115e50f86577803500620f8c1f082848f370d44c0344fdaa0a12bc1919a2489330d6c132942b07e250749619a9b0721027eb098adb116a301a04ec889114e1cbc5ff409b858e0afc0b681630aee01ba04cc08f012231fccf24075a6922b0a039d9a917f101c6c588eaa80a700acc2e87b280a31b0ca3b404f82a24c0c6ab99e6803702645ab8fef00362cac04c8b57009e0ffc59783f916660d1c1e284570f3627444e789a91a4a0dec065860b0cd223048c28d10809f02645ab807100e6014403a804f00a6026c7de801b165623c447b88fb16be2d6c5a98a5f0c2e60f204dc01b165602645ab87670136341c597409b80362cac04c8b5701365a1c599409b813a126459f809f16b602645ab801b1656026c244828701e6678c5934499813a027c5ad88a300362cac04c8b570ece5a1c6838b33165e0d1ccf188fb2f5a2d4ca4a879b31861efc7068b4e850f0f1c4d8409f8132392204ecb5f013223c45ab409981322d1c5a94099850e0144029807100e601d40278099307a227453d891b14ee297404e809f10de1f3c5ad88ed16a22d7a04cc4fd01320a1c24c8b531006254c59b8b4f0dde227453b8a5d2196203449a87b2966f12645a9807100e6014403a804f00a6254c7de84fd0486027404f880f23ca31ea4a9c80309fa090c04c8b33050e006c595826304be1bb4c8e8b2f068e254c59d889d14de31b41d480e90c6a2cfc869862c92a740e4401c7bb09322d4c143809d013e33da3f9c80f2281126604c8b33050e006c595809d00ea01cc0388053009e014424c87bb0fc61fcc3fa812b307e2d6c452895326e6115c59b8b2f046a039491b44998932006c595876f01322ccc03a807300e2014c02780511006) (q (ReplayFast.packedGroup 6 0xc41b64f79803600c4d5a4929803600c44944c738062006c6394f5b803600c4b9d4f298062006cabc4f13803600c4d344ea38062006ccd84e9d8062006c93c42d780360b5a724c01b006250b2042c01b0109384600d803133e5380e00d8f869bdf006c01899449bb3006c01890189b8300c400d99489b5700c400d99a2837300c400d81b8935b006c01889ac9663006c0188b308e9f006c018874e9ad300c400d99848ffb00c400d87fc9a3f00c400d908a9a2300c400d95d69a17006c018992e8023006c01880109a0f00c400d905e99ef006cacf4cf180364a5266fc01b00626432667c01b322532ae00d94a8993f006c7df4c538062006cb2349df803600c44ef4c3b803600c4bd04b5f8062006cbe84b5b8062006c8aa4b578062006c64f493d803600c449e4b5380364742493c01b0062249a5a8c03100363e225a7c01b0062412a5a3c03122f52d0e018801b23492cee00d906c95db006c0188aec9667006c0189390965f006c9b84b23803600c498644618036118258fc03100363de258dc0311f852c5e0189250962b00c400d921e962700c47e24b0f8062457a585c01b00624492583c01b22052c0e00d915695ff006c8914afd8062402a57dc01b00623e3257bc01b205903f6018801b01f92436018890c920700c44814af38062006c7d049078062241a480c03112012bbe018801b18a524de018801b126d24ce00d803112652446018801b122124b6018801b12590206018801b0101243e00d890e925f006c497406180360182495c01b1255241600d890495d7006c6d54adb80363eca47fc03111fd2aee00d8c3a95370bd49374a3d971a2e2c30b8b90947738249514a298c6e69da4f7c5db0d89268600d803115822e7c5c38bf9236a2ed21acc03106b1261e1df9487077525f6aae860a92a74d84ad54793ab2e2f52385cc3117aa306c6088bc10db627ba210c7690dea5b921ffc6f70df204421b8d60f181d0a16ccb862e816b4d0c2908a290c5e1be450b40b3803600c44df834f0bce2c842478f9b2316125c2e380fd010202d4059899113b63b7421082d30f25069e56d88c082c3228c9a9408bb40e038c78940378d5a622a01ad81b02c2069a019c47b1d2100c61428af7006e2c6c51e8031162e00dc58d828515ee00d401992b3091223cc5914031806e2c6c1428af707a62274678808b006e2c6c1428af707a600d40188df08117022c4dc8a7b06e1022e01b8b1b050a2bdc0458b1f006a00cc959848911da2c8a1b8c03716360a1457783712a31022e577837115d600dc58d828515ee022c587803500660ffc58380c31646122445192b31c162a4c6a886390d2618ec5818c5915fd0ffe01b8b1b050a2bdc1e98aef06e21c2c57983ff238d1c2e01b8b1b050a0dc438583ff006e2c6c1428af707a6022c587803500664acc1d48489068a2c8c6448e7d113223cc5898b0b0dee1be458b80891b8a491a385c63f006e2c6c1428af707a60dc40458b0f006a00cc342936104621c2c95983a9169211ec1a28afb24e648dc44c8e410dee1be40b692448e1700dc58d828507ff26e453d951886e300dc58d828515ee0f4c01a803306e22bcc1ff8b1f073a48941a2835d0cd20ea4b498afa87ff0dc49638af286e300dc58d8b33050b00dc58d83ff15d60a141f483df15de2bcc143c35b07390a161ff8aeb06e22c0c1438b2301162c3c01b8b1b0c6a2bfca29828515de09941fb876924a60d9c1dd43ff8e160dc61438b2301162c3c01b8b1b0d5e0a0c7dc8b46850f00dc58d828715de0fa41b88b0312a62bac1ff8a0f01162c3c01b8b1b0a4231644fa93212c5a1a4c0078b0704da22b46b8880d0eaa3d6c55d4953941e2bbc0458b0f18964c94142810d0a4e3fe400786ed01ba39341e18af3282e126c3ab81f715f50dc601b8b1b050e2bbc1f4808b161e18d431c8aff15d6514c142c037163600d4018889d14ee34cc866828515e60834bb14287806e2c6c1438aff06e2254c5818c4b1685254e01b8b1b050e254a1b8c0371636022c5878371283a2bcc1ef889d14e229bc67e897d15d60fdc9f3836301ba2bec29384d702623d245818607163e1a5c33e8b0692fb00dc58d828707ff18ec57f4371806e2c6c1438aff168600dc58d810d0c6a2c0a143c08b161e09943b48367050e0ffc28f851b06e21c2c57583f71ffa58cc3a3c6f925851c2e58180370c722c6a1b8c2871606022c5878367006e2c6c1b893e687ff0a1c581808b161e1da4132803716361d446ec86f707fe5ed41b8c3f706e10ffe01b8b1b2c660dc631c8aea850f022c587876904ca27d42908cdf1bb22aea141c6af18b104be3b48521020d00de0978c6d01162c3c01b8aff0eca00d401988f111ee2c8c58f88a3154e23ec1e28b1705062c2c3e7870b15de652c5798d171b822bda141c08b161e00dca298afe825f0a0c57b897d01162c3c01b8aff025e00d401888f111ee2c8c58f828715e662fc47d8d5716022c5c6f88aee850f006c24488a3160627345408033153665948c28f43078e0a1c34b818b05c25682141c08b161e00dc57f876527aa345c579803715fe2bbc54088f111f623dc5918b17163e228cca5918528c62c2a01bc12f1606022c587803500620dc431b8aeb33c62bbc199803712fa37c414183db079e0834579976315ed00de0978b030c6e2bac0458b0f11e2) (ReplayFast.packedGroup 6 0x2e2451b893b07b62ba45d04a3791ee21746a18c07158a203409b88170dde2ffc3ac9a030e9a4ad45d08243176e65bc794493b91ee234442e8d4307a24d6481c8e0721022ffc51b926d07f62f743698bed0a1a1cd4121893b08f65fccd10493b91ee301c1e88b890666234442e908117fe40e47038d4326b228dc9368bdd0da62fb46d29a330a1a1cd412582431122223cb14909d02422b1446b8a951532297448d886d1bd646cc25e84c30312165c2f18ba10882341c5758cdb14fa240407480cb127542066a183d1171223dc60388d126b21d64d0192b517422edccb791b6a07323dc1e88b890666350c60389d114b62a4cb408c0120722ffc3ac9a03256a2e84cb791b2a0730f4447b88d126b21ca451b8e711ba2019a6a1c3d1171223dc60388d126b22b145b783e711f6300c1998d4317fe205c81c9aa511ae23549838d331b32274c52d91271bd621b484087d5120a2c4a983cb6f07a22e2446880491a864bd45ee804111f6300c5ff881711ee4d6481c88d708f639c403383e7146e301c5508df1041a090c05197f31742227c90091e3282a300297ac77109fe15743688606a073234447b935907a22e245b783e711f6300c6a18a3717fe205c1998c07158a2a4c54a8a991b32381c52e891b213a37ac8409681224e1f54600892f0dde25c481c836f1d4a604a81cc8fb18061c045d0822307ea2a8479e8bdc946f2ffc40b8b89176e65bc1269865146e235a6a1c7590dda23ec1e888f7180e234467492f50e4240e4bb2820d080a3a946a152f599d21d6437683d1171223ec601833311ee301c3dd92f532de1014983992d35314c1e6018c01026e4c1c8d752f599d20f445c488fb180623dc60383f517423d0c545891b20f639fc03352e3826e5a02841ca8525e90f46bf792e3308a012c47b8c0711a24d641e88ba124d25f721e8cb6f176e0f44cb78ac5068e00445f68ea3a1063a8a971c8f7180e2b14bec8ba125c62edc3fe80cb19dd4b8e1fc8f3ca573012ca0848c794f6246c463886103114ab6c9b836aa53b24dc4bb8254828b07840818144a5371bb4ca6872086530ca49b5529583ca4ab447e500da01a31644fa8761107e661a816d02d1f454a0e15582a91f0d49e67059650a4e3657487952518bae4daa869d95304be098c869800f249704443165221b50a2dea90fc3f5046e49cc1c74a57963a536a4c3ca5b14ae381c67e9a5a86cb0d944c34cb3a3be5fbc65986f109f23a1405e4cb381ba044c8f345cb89fe15642ae85cb19664d32909d68321e547d67238b9e95d3100429145538802228427d855315d147960459940a3bf477c27c999ea3bf667c6529a0e87c31dd41f0901a919b038c34588cd22d1474640b8e46a38f1b0498f46eba9561baa8dac6ef353146ae1af94d0a34b089cac0517b86b666928b4c3fd28f1457e24f92131b01456e1ad83f12c5d38f671e988ca2af553cc25508d8126023cc6448c99192423463350fda1fa4f54025515588320a9c3db43e191920f828a6c4f906d5440637b9100a297149c7c8513f81c60ff411a83968feb14043fa51378102266c19a512b8c5a502472946bf85e21afa892c25f2f51448e06e83b301914456034990105da3322881c0e307e6236a877c76f07e249c27a7c4a51e9d439e4838fa8a1c3341c25f50358c7631045bd4e8181ca1a44bb3806e948708d43ba901e93fb245c42092fb001d16f63b6901e8a735c2c5d744b78dfa1eda169cba124fe2f2a002c39b0dc6205c16984b71bc600145218a411c0e296429c44b795262a547038a5d0a710e6e37188ab102e3a0446a8a931522381c520872f0b7a3d12169c8ab102e43848738de3000a29145208a8914b222f488a8864800b40d425b81bd126e25dc48889fd15de22ac40b8f4530e600145438a891c0e357c52e8dcd113a219c1cd81f104fa0952002cf09117a0644169858f0c862414002856aa1cf2a4454a8d251482297445e8f4510ca163c02250e1896e40d44ff848d126512de455881711ae34045488a951a4a297478484b710cd40d637188ab102e438454a91af218e0c1c81a9680a1c3205c52e8c9b10ce0bfc6e650cd82e64fa2442c137110918f6072863c8feb1fd439350cb96e218e45f750c5a4e65c6a861c599214142ae16e90a183222bda845dad525c618a209cc1390c1942261d788bc82cb05c4047914708725fd40b28478a0db30c460a949b183d22164428c22a0d73cd4cdb982aa0bf13e4cdb948a8b931a9c32f85c90dad04960868125270941361218abb0152412e163972ca08f05cc33250438f9a1f2c5755035aa2a2962816c977126d406677c8b031b15402e4488a6f18da0f5c0dc8b0f1e2a24da7ddcfbb1365402648389369ffb2e7c2fc8ba0995b32b40334ff799aa31b4a9d4b5f878e2d3c7058b5e9fe323ec9814fef92022baa728c93315d5344e40b824d079e3944689935b1526382c703953a9fbf2b045fc87fd173d3f669888708946f2a4c4488a36970b2d8c31b8b848f572e3430b8b8a8f3764cc34b8d051805075e9ac8c1d00e64c04a7d87ab2c4900c6018879a8037006c0eb4c55803631527e2c01b28613f0e00d924a9f7f006c01893869f6700c400d95229f5300c400d90e69f43006ca5640ed8062006c0764f9f8062006c8d54f8d8062006c8234f898062006c8fa4f87803600c49d6436d8036))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d7e1e492b50eca1d7ca269a6d0a6f0c5c4788c3303ea69c498643c98792284c18b88f1186614dcd3687772cc914de5ca8bc3183a09344788c33062e304c5d690b71bf61ddc29b8be887932f0c70a8bad068e2e541e48a130ebe30ac18b8c132bc223c46198121316a6284199957d0dea63645088455154a25fc4d989cf152267a42618243035a3ac45fc919319bd2a963af8c2b062e304c4788c3315ba35b46b989d91c4e0df4444888f0196182c306866909ca2b5c7ed873f0f76021475880c7168e24ec03980ad0ca1284e5e18b95062e304c47888a1316a0f142008bad2bc2284c5fc8317182632cc60e834711e230cc5529005348a3834a864aa5862e304c6b98e27154a1b64ce78bd699670d1c6594a13914210041e28a1311f630aa659cfbb1915284e3098bc3175a0d1c18b8c132bc223c4c5a8c33172a2b7442e833331ce628485b98d908aa2c6449d807326b24e5c2fc8a130a2e65945498a91152a091436f80f91c16346c52e8901101a02146f54b198dea52e433991cf2996284426b9880862f3b9c18b8b190eb21bb46599a03256a6114c2d8e3309f242346dd889899670c5c5fc8ee729c12c664788c1d163262d465991990dde23c447d8d130ce6436cab383430dd64dec1c5889901b60dacabf4d139dce307447d8c2b11e22c64c5a8bc3062e2fe461994e31a26638258ccee7062e23c458c88fb2fde55fc57494e299673094773831729f623c4ac98c329633307418b8bf91dce23c46198b19127623ec61599e11ba2533a58cd4b90ce613e46818ca521992abe67e9238862f23ec77388f10da60c5c3ac8773155e2c9c85b98710d1252bc58c4aaf862e1d6477386d3194a32ca18bced1194a3b4477386d323be22841e288f1178662d4189862d0c5203a408b85050122070c55785a90dae4d84c258eed062e1814934936327110c4e450804b0d921ab43588b27001e62bc18982692fa610149f594429da33b9c36991df1da21b24305901701822262768cee70da6477c450862d1da20fe41fa98cb02253b4631485050c5a03a46158ee70da6477c45083c511e230cc5e198b5155e67440889667018a509486d860b27fa62bc9ac86891da22a4c7059825175a4e24bb24ed1a35e235c612880d22c21eca557c8f118663b9c60e9301155e3b446d088d6a3bf228477388f118661bbc37691df184a307459398b50d923a54ac94ee78ee23b9c27f934d0c1a515c37886f3270b599c31652f58886019a773d4531dce42b679e93d725e93b9e4788ee72fd65e9c47d90b69dcf2f0c5fc8b7b01e623c4619902b215a2eb40398ee6a6e3160c3da5365863263f29afc1f904e14d4e24f8f64a61b04dca24452580321494a3f52a9985e308c6148c1b0dc6203c48a435f86be4aa28a9d5350dda1d64cfd4f7f93162bba75bc197332d36fe39892b12621324e9479465150e19344cf4be3921a6a72381c67d2e7e05ac8a9870319252d867bf8f7317b1046e986868711362d8408d99cd01c25cfc3fd889d14e235b485e94c50c6a2f8c5ef924717c92d8634388ce8b93110cace4551982a309c9238c2c82371a1c30387bb261a23b434384e509e21544633992d01c2606c0ca819b21961bf4a52889d14e229bc6b68cfd18da1c14444946b200612ac08d98ab1bca6564349880d0dae34340e985eb277e66ea2a8c4f10b5a139447c87bb261a23b476c9343100a4b1c06c82f105ea0bac2a885c92d36226caa393cb113a29c45378d6d19fa53146df935f26a6082c06e8e651efa40022e4c0d90d0e22dc44d989906d64e945b08c7f0d4e3adc2e4865f027e626c185855a8aa313c427288f911da1a1c2ef854f0bd615443668eb30cbe4d94c4c836b27494d9644d9547113a29c453b8a6f1ada297467e8dbf26be0a7ca698a212b3221ba9afd35f0e0a288412f8eb4a6bf2e8cc9c825d03ed4d4e36c86f90e0a40c47ee5343a196675c923931f97e618e45ba530d91da032c343889b261a11040d090b10c0e5034ce6846d08d26a4cae3889d14de33f498f863517ba2facd088bc6a63f5c3c4e28b9ea61b1a1c44d90b10c0e6734d498719119d4a265f98bf525122f22983c4ff126a525a676c68f0d1619f415e914287c70f8c676527187ee58cc1df526d925e266a8f0c51f35b933b610d8ceca33b115c1c0911b06f2032c384888d09ca467287ec3df248e2fca2f4c04707ee17a403792bd09e2437c12e96332bb5437e15082ed054517a627d85e90ab93cae1fb8f2a8bdb1dec2f64a0d8dfa2832671c8f1127724ec9368b6f21fa019c86f815119c62e241e891e117f949b642e90fd02a2338c1e88bfd11ee301c30b98131c2a2ffa8f0da2111ee0f9c6038447236d43f647d90fd174223dc60390df19c62e241e88bfd3296300a8dbc7cf0666478287ec3d121fa2ff447b8c0702a223ec601861717fe44a637a8e60a1fb0f445fe8c010dba23dccb98c0721be338c5c48ac511f6300c09b83331bd64a1452d8a5908b228ac69288bd21035b4c8505039903a2bba6a1cea922523f6a671c3d117fa29f45b799e32f322ffc3bc8c0311e223dc6718150964f181c938860a95e363a487e4a7d82420f445fe88f102a223ec47b8c03180e4d643e7861717fe49a4b438ba1176e65bc22b8af11d32315c0779aa51f3d28de9af88d687a32c9c1e8893b91f6300a1e8cd4307a2) (ReplayFast.packedGroup 6 0x3a4d3b8ddf1d4a205c8374cdb9146019cac1814d15212b4633994b921b6340c9014a5f81ce23c40a8836f000219cc32b8eb100aa185c564400182a2122445b97271146226c671879b0bf265940008b5e870700bc4788151114622dc1d78f43150233f41c188fb07a3697447881512ade604424483d10f350e0e1c188f102a200bc1d78f43150e28ac1b788fb3012185cbe6438391e2054401788a318160e0c4c1cd772fc10e0e01788fb34ba338c60b88f102a20ebc7a18a8119fa22dc1c18c19247203fcc9983d1b0924f54073402f88ae23c40a888a311f600bc13c98452fde297c53e838313060f4460c80ff177529f63b991990dde036a1e8c8f1005e5fbcc2288fb08ae05444518a7d16ee2efcb5483d094fb23c40a888a308ae23ec0178279308a5fbc52f89830dc60e0c1b797ad0f7e4bcc07f92ff150e2a245408a8b156a2d9c03389a9148a33f448d938b22ba26847a29803354a29f42b485670c96190c57792e10696240a4c1d0292b122dd41e8cc572add00be47d845711e20544451836f130639ec0fb806713420f446e883831a3200bc71d8ad1171e0f6c1998e0d22ee1f547a68a91152a2a6469289d914ba246c66d886d1d2646cc336848d0916243c495983f12b625a434d85b503ba2a4c4d48e07213a2c6c32a938b02b93d3692190f724726a9446a983f17e61a4c0bf860b1f72394c3164e3ba5e648045438a811c0e33f491c9a5b170d00be4c18e7b11e2054447d81f700ce0dbc4d08dd11a320f4422b88a300aa2ddc56a8b911842638c0178f051e52381c71d4f2983b212344ea4f0588ae228c5438a93230a22fc719866d208538ee4d486e317222b54305901b01962f941bd8dd32d6614244d64d1991e2054447d838303ee019c4d083d108ae228c3349361230a247471d82cd150e2a245408a8b091a122c34986970d3636647038a5d148a33f448d8e3315de262c68c8bf534b6308268ccd19170e2e3c31487bf0dc661cc282913b0e6d346622b83db1a320ccc9008deb098a2fcc3ea8fb915d6076c5ba4e7b91e2054447d8c19171a3b9c03389831ba239ea773d4fd321139ee5c68c1911460e0ca338c16930723ec4788151114607dc03389a1130630645668b8d2b9a2eec3fe907f1cf5268633994b920be405c79a8172930723c40a888fb03ee019c22b88a306de22dc1e88ee70cd21a143449361230a607469286930d2e2684314827526922efcc2a89829dcf05440fb806725b6405c1b58ed1177e2e049008da317793b4622b834709123ac40118ad52f222ab2758cfd70ff938e62448f289c67490c87b89329c4f61f4c814e238df21bdc06b98ac9c1b0cc4d194dbb97de2ed45c38447079e46da6d0c0ab074d35068838111284a344ec4a98af087534260f081090295336e72f92b6996f2e7c31b8b64996707d40a84b47973e2fbcca58b8684eb0d1c244979c84e709cc13a9a4106423d92586d4370d852b2e056818302b92a9609b8e392111284e0af895715dd27fe2b4803093bf28e4722493b91ee01ca46ec8f102a218a4317869301d2368446e475f8ad2158c1548fee8e2b241c4c6461d996e2674325920a8a6f05b421c4317a48645b457741d784ba412a076c53703b901ce47d8073062e03b40eb861d0ece5a1cce880e727b631644fa96671ab518760eb80ed00e60124d56831701cd14de496896883af075c5fc80ed00e62dec30e853707ea2a9c38a461d83ae23c45fc80ed00e62dec18b98a10c3a1d9438ac63717d1187637a807317f222842028e610f1623c4c5a8bc3186601cc5bd80672b5237247058a9323e22b2c9cb894f0d26436c7a691ab0111075e5fc80ed00e62dec18b88f118661d9c9349687175a2f0cc5a83471d5e26cc7058d73152647c49cb894f0c3a3c1458c92f481db01cc18b81d70ebe2e544788317182630cc60e871526b237b4615833312761b6c980807316f62b745098d8b213a277c5fc8d0533c235048e896ed2c522a642cb80ed008a27fc499890102ae07649534a13986630749ac8ded18560ccc9808c9b1c0e2a5452d90f7248637ac43689330fa243524efc8f118660c5ccf380730ebe2e5461583332cca012438a935926021414314869311aa2a5452e8deb10da546c2ef8b0d2c291df6022806114051d7e478871512760c5c6098c1d0db64c04619875f0a624f540278bc3316a69fc1a3851715262fe47058e07304a34246c5475f80e60c5c07394e28e2b23c461983170e2a679c980875f0efa20049bd966507ea51223bec8f1260230cc18b871533ce1d7ca5c84f109ca19cc86d98c72afe340c518475fa1b601cc4788c331aae4f543be9059316a2f0c83a8d0d2b8a1a4c7058a9326b51c5618b807303af2dec29880e72af501ce18b8c1300e6678c60e86db11e25e643bc93012fd62fa461986d317f2075c95194b92e2e28d21e4d37b297207e638a889880e70c5c47883c907f61d7c03989df06c607e447d93011c461eec9bd49df91e223ecabf41f9862e304c03995e1175a1d7c1e483fb256a07e47dc8c4b021a3e9c2eb83bf12ff07446bd41f991e224ec60e8b95062e2fe4d308317182623c46198add0a621ddc61599e113be2a4a039c75f183a23c41e483fb062e30ccb9b835b01c65d8c49d8aab045607e47268cdb01462fe403980e908f617e49cb8a9314161894a7d855332f9)) (q (ReplayFast.packedGroup 6 0x100e14592690ece23ec0d994530dda012c06d84031b9e00dc86986bf26c24ff4c2c83132255100e14581b316ce514cc6b428b927623c447d88b730925f640008b98836706cc1458b98836706cc57484031c2a69b43bb91e53479100e5748bb901c606cc44f8779235a2efc5dd86db244a183433488cd09ca2f0c0b08ae4851706cc44f828b235a3192145c1b3113e0a2c6748c6485172e045dc88f717860a2cd1f41b383662282145c161329506ce2018b8108022e6447b8bc30366030c5e2816111f62efcca58bb91dce268403341b391ee2f0c0b08403170210045cc88fb177e652c5dc88f1036636441458d4522c106ce2018b8108022e6447b8bc302c223ec5df994b1772115c5db8c650dda23c45e28ee700ce39ec80b81b330b62ed4846826f1efa4a6c54887bb1e0539ee4788bc502c2226c33493611182612c54084ff0c0a33f40d98011110a44126ced0170c16181c06c80e10a021bcc6ce4d919b2213fc49a4e3b86b63222706c50127a5377e5c480c3172d35de1298485074902763948f8915de21942db809c9a8729ec48d8a6f18da121c0d684be90c321847c481af897a06bc2624d19a5621cc4686c92b03d2470a682c8b719b723cc9ac4c6f87da22725acc3e9049a227463792b29627116cb444a498faa66824d5c9052ea9217e42f85bb117e24cc22c8aea8fc3077426245b58cda19accf0881715262a4454a8e071a4a26fc4ec8a5d2c5242748548aeb16a2262423a89010caa0d5c7cb963f0ada22ec2da8864841f1f841078c0b2d6e0f6c44e8a711ae635b410d866908ae446c1c092dd0e11083e605821b07b609e45668c190666083c4d5859518ca306c44e8a7114ee29ec6b68d731a66246c88e99e90512336c0c8806113ce29248c08fdb0dbe14f42764a4984f20f6c10d8595113a29c46b98a7b123635b488e8a771a6667a466d8b590f7630743348d04935730641998c0b04f2086c1ed866914922c4c4d58d7314ba34cc538886d1d5222747fa87bb0f9e16743e98c1b183a233c48988e90882307cb29881d091a062c7de4b139492083c60c83331816086c1ed8669162621bc6a18a5b09ca28ac383889121260df2589c21b07b609e433487bb0f9e16743e98c1d1626296c6cc99e9119e110466dd1d319b52c4e199821b07b609e4334886d1d521eec2ce87d31626306c44e8a771a6667a47fa8cdb1a0b11044674cdb959a594c1c091d5030e09644bb892a96271eec467891311d211041878c1f2ca60e0440e848d297d29261ed89d11abe22743f0cc651835083e632834707320dbc3348c1904f22b3460d94f314e229dc6b98a5d1f4a083c605821b16b20f8c7148c1d08821f8475487bb119d1f860c785950ce3018450e8670841f0dbc60c8c1b073209e4a798a7b123629dc52e8a711ae619a438087e11a0a51bc7148489090a121c1068a490b2a083a524cc1f01861bbc3c5833310da3aa44068b310f7616cc3d892330e491f861b78c19073209e4a798a7114ee29746928333182e4bcc60e87e1149221b23f0c36f18320e6413c94f314e2349460b92f3183a29dc52e87e11bd62926aec88ed183d1f8642f88ed1d1a307a107cc0b18360d1c1b78c19073209e4a798a711ae63e9453d891b14de33f453b8a5d13b20f6c566878b1a0a51bcb2991731c524a942428487030e083c497892b121e24147de8a4912b616ec2da8acb1bd61f845898acd19b6030c5ff8b1b114e1952682c44108ae413c60e4cdb98320e6460f959109125b048274c65800224ea622c84d0d85297e3b684ff0bea27bc2ae8233009127be9b0901a930717a4632800e87f329bc6368cfd14e2485412280b2870708cc80f414d946a2a44d2d402f858e3bcc79c914280233114cdb400191e20544017800118162b340088bbb11f61ff460c80cb0f9e436c74c898101d21a4c3169a18802300bc0008c0b11e20544451801127aa260a008c001005e0e0c478815115a2338c00880672c32053454891f117e223ec0734011805e0e0c5688ce300022b34605845711e2054445188b7081e0d8c588801111f60fe460c80e70f9e31746829727150e2a04c3185f91416442c67e89d708f6122cbf388d5077a02a440e80e9163e0c5c31284d1120500460178001181623c40a888a31305000647d801111e205441c1802f116e297c4f7984925b63b44339800093df0e0c4788151002207dc03388b7005e297cb938cdb13de346266dc8f1005e054400881f700ce0e0c52f83631622419466d88b72e4e343468cd9e70f064ad431b985099b7054445b972702e61e6c66d4d0d86c60dbc45b8d0d238a1e6c68c860b01b2606c964849d001e0794c3349efa0ca0d8c58888f102a2115c1b788b70d26336c8e28d190c16181c681981b259213ec23d849d00de618c00789ef057e1eecae04d198cd24d843399185228e69cc5404cdb9146053c0b980bf19c6182c2fc8669249a461252fc8f102a207dc033836f01ce4c848328a5f06c6283cb4b800f306e471482c8d5a94bf228c45b984925b60d1c2448ed1200a19a46929184802323c40a8802f08ae228c1b788b711f6297c9ea97eb30926144bd683470912315c46b881715aa0044751993294bf23ec4788151070600bc45b99e701ce5c9c52f984915a2338c3cd8cdb1a3267845144d1986c6338c2fc850d1526282c70386250c6e) (ReplayFast.packedGroup 6 0x12cc243886710be21ba528cce3180a353453b8a5d0f9e37ac75485bb035925ee6718c051a9a29c46928d6d07a61f3c446889118de22fa0d6cce3180a35345378c6d19fa29dc52e8a71148234946b68ac516762f2c1e983990f9e294422b845b08b22e841ae897b035a228cd52996f1cbe3e5c4488c6f98de1c1a7cbc8a307a60e9424b8dab237a24da72fcb3506a20e924bdc7cf1cbe22944858b250dba20542cc8aeb131211d48cd879d03d60aba0d6cd4d14f6246c5378c6d14ee29745388d6d07a61f3c7cb8c51111a463c4198b3114aa06b4243897b09860e941998f2a9f2f0f4c6a68a5108b2116c22b844114de31b453b8a5d14e235b41cc87cf149222441a887072da6293e67b820d04f24eaa524c7cf231e20cc5988a4f14aa121c482897b074a2924795cb3504ad31be6718c05113a29c46b682dd158a2234448908118a12d068c791f9166129465378c6d14ee29745388d250f9e370c45f8f09111a463c6a18b30943f08345628ce3180a2edc59d8bcb06ba11041ce93aa9427284c5b78ce3180a44fc2918b89078a0fcc44e8bb714ee33341268c9b179631ec1ae8da31801284e6718c050c76284c5ee8b890eea2d02509cce3180a18ec6378bdd14e213fc80d8d25325a50343348fe31cbe30024c7cbed11d718d45ee48b38eea636a351c6d90db668e45fe45e1ac5223fc398872f03d22c0c48191b123ad13ae21b843f08d6665a20bc363063a0c848e284371d6e0f0a17ec80d10ba0d8c34985db11aa690c17e885b063a4714a2f83099d6e10da17ec5db04ca21249ff83c282bf103c1848a710262301c0af9a21035723b4604415f99c630141848a711ae636bc1068131180e0f7c1a4844306f629ec48d8a6f18da29dc64d89bf1ada1a8c20791cb097e12f47ce8b8905fa0cac44488b3279613ac5fe86ef2f7a1fa4822875d0eea2ffc5ee815f14a2105a0afc187035602b40af895b12ae24b47c48cf489d707540c3844306922b1410a84eb1fd6105c0d580ad02be25644ad8955120e243c04284e90e0913ae6718c0501960f7c5628991131a262449780850e0a13a4275890717ba02ac0668b4916de3cac5db42fd8886338c60283df061229ec48d84bf069229c46b9837b030e1a8c7ce84bd239636bc4df8ac5083255b40f581ab015a0bf44c7815f12b2256c4b7890f125a08842f0881316951a8e221840f19c630141ef8c031da230245b09a211e9a39c47a48d53036e12fc25e81b1060624b450f830911d61a8a184cce3272a30120dbc443069227444e789a9137e0dec20c956d061206dc056818314253d361ef8d5c9da323cc60148eb979629c40988c071da223ac7a64f7d932a0cd27a6cce3180a0f7c5e58349088629c46b9837b14f6246c5378cfd137e30245b09a210d4212f425f956d030e2c5c05690329da32f2c5388a6f026233f46038f4911d63022751c6e7120d3a866718c05113a35341ef83eb176e2e845b7836307393a4e0618ce3180a2b1459d8bb71b2229c444e83df07d62e8473dc28716dd364622380c311a234940988f0f21d62e846008b371a3b1bbc7424ccd888e22a46718c05158a0ccc1f48d29113a29c453b8a7b1a4a297448d90a914922c4c57b4cad8c722dba64cc35d0dde0e6439482732ffe2b8a59bcbfd0186305258cc3692e5d2bfe21d98af059529fe1dc92c294c71edc3d996410baa4b024fbc6f3278d2726114875d25f924660fb8b7e8ef320d4443471d839e6712381c5f50ec220d437a99db314e1ecc163867d8c0e182c27d981b00dd1856023829f1fd2097c00785a981b205122acd1cf06860dac0b9843f22ca0b1400744038cfa100c1b59026840f226447387b3085a1ecc3d893df040e018c27c80c50c650a2ed038ae28367453464c414d8db63624cd5929c817b02f44788bc4817b24ec05e85a9177622dc47d962a817b16a414581b316ce15645d998d50b5223c45e28615178605845dd828b170206cc381876b177e205c05e94af1cc22c04cac928120060ccc93d40bd8c2a2f0c381876b177e16a40d9828b11e21564593866917762f1405e8cad09f266dc5de929902991c0e0d9828b114210142d481b3051623c42ac8703242643cc6668b270c0a140445083c517762e049b0823727120e5491b894b08822ec453f9a3e8e07228405e860d071627222acc0490ee23cf427f85cb0ab2101428c8b372901185645b893a8b5316a43ac861511f6039c38145a991f61854381871d012206cc3bc8dcf0d62298c68e992d340e1bb4bb285a903866a64a0693830dae1814c254779851606cc750461591f61852381c8fb0e051c7647d828b036618543818dcf01ce00dc3ac86ed19d2003c2029363325a5d94d4c871d2706674c04447038c2a2ecc0d998d516cd185649d88f1178a05845df81b3051601245c08ab50a621d94d568aa7176a101481589f717722bfc84882e319c5100e33e870311960d0a145c28b11f6100c3bc8615119b24645004615851624ec9348b9911e22f140d98b67235a0f1447d8bbf02c2100c5dc8c5d1516246c8ae8a8119fa2ed4d528d4b15de24ec14588fb177e49a45cc876702c2100c5dc8c5d150233f44788bc5119a04dc92f81b316ce1de4406874b0a3628446f292e5176a115c54389a927162ad457e8615133d23363b38e6532b22c6470c477983662d9c5d980e731a9))) (q (q (ReplayFast.packedGroup 6 0xd8c35682fd0786090c136831917fe31fc31794d71e72591460044eb8d8a4c9c3578c0905a627843498b6132de68841b186ad09d60f0c1de831933de31fa275d3270d5e30246718c0505a64d5c60389e10d2635c45b0996f34420bf431384eb1cc21becb0a44eb980220845ff905d359a3a1c36c8e7b17b90b4e47c8ce3180a1abc60493270d8a1a4c1698bcb1e92057c5498ba11abe13ac6a68bb689d7338c602940f1f025a1444e42d39806338c60286af18124c9c362869311962edc1b182d307760f0c1e284eb058a300480094b285a7103c6718c05048609b418c826117fe49fc1698817272a3ddc6b88a77111234ea465c40f19c630143578c09264e1b141e984891196090c18c82d3248226e453d8e9a91971abc60484890d5a4c9c17e8693119629bc67e935b14ca0b1480048cb99c6353460246c585fa1a4c6718c0508f607444658093063e0c6c6fc88e318121b145278bb707a63574532d35b14ca40045ff86f5288266ea6fcc8e31196024c0e886931bf21b126ffc6c9203537e66718c05181211ec5278bb707a623e45b0cce3180a4d5c6ff4a4f99c6301418f849b1796057c7a48ba1152639346af974f16dd232e0e8847b0d26338c60286b3168a3b2460484b10ba6175c4658c0316c22e241f48a4f11392d8660486931d42293e5378cfd11b223e49ac48cb881e0bf434989e11195237e5278ba0919721746718c0518122b1444e8a7114ee29bc53d8d6d14ba34cc67e891b1bc623645328c0111124d644518bff24561bd412182650f622e243dd8c670fd23aa4a37817f17fa37e438291810b26118217ec5db20520bf220bcba102be2f2a17ecce3180a237c3648c0920662d849ac995505fa0f4c1f483df07d62edc5c48ba116de0d8c233973885fb237c819935911f2300c604995516c222342ed880d0d263a6c5388a6f1ae633f49ad8bb706c6105c17e885b001e2e2437a81cb039e3c846638efd275e0f0c22088cb17421cfc1bc872104362ff2819c8df181220343498ce3180a23545498d5f13c22272814c32303a2003a2fec5fd13b5409eb6891dc9fd30c8c7cdc1d10bb6003a075cf9b233e03ac55d4fbb868e462a4a8cc0119c63014a9f8bfc81370b1415f809b001e15cc9a389509e97278474dcce3113a301273dcce3180a278444e8a711ada2ff492a8d25158a30048448dc32156242a70bce9b17fd36fe3ec890498df31644fa860b0d624da2635c63b17b9278652789e0965b31ac3874a51871a182a527cce3180a0fa41e983eb171239ec5db4a1f8db6470449449e19742338c1ef8c0486ef1c1c1bb88be90c7338c6028bed0c72278431a8b6f0fee218a4f0cce3180a2fb431a89ef17b9218e9838bdc8a6723cc604421381f22c0a04ecce3180a0f4c56287cf12f601fc04e889d191e297464d86db001609441a88a7114de4b446698ef91b1234946368213074a121c7c489e1143e46a4b6988630a6613b250fc45b096624142c9886e90c71f3c6718c0512f62974432880d1d522e246478cd303da2cd436d88631742083430b8c09143e29c45378d2518da43ac5e5835d149e2edc1e983a901d2385c68a9970949f0fc49f792cb0d65287e6718c052e9e35345b78bb706b6385a4bdcce3180a29dc544808721d62e247508bca917348945b748638f9e0f7c10a8ddc813b338c60287cf1a9a29c46b6807f19a629dc52e8c9b2dba21ec36d8a6f18da34941e98399158a25ec63788631d5221bc198809d2da646a491184b31742087c50f83a712d62dbc0778932813b1f3c6a68a711ada334c53b887b1936297469283d314a222e46a1809d149e5c22528c7cf2352488c22d8cf690c725ec6718c050f9e35345388d6d00fe334c53b8a5d19365b74968887b14de31b469283d3158a164c43191a922c6488c22d8cf7120a322c4fcc48715dd218e3e78ce3180a35345388d6d00fe4b442c98c6f12f6334c53b887b0db629ec48d8c9b14ba0f4c45c8d43013a25b44fc8a4f1b7e218c589866e949f353453b8a5d0f9e326cb6e8a6f18da29c46b98d6d07a64a4488e98f3031e2c8a03fcce3180a353453b8a5d14e234946b68ac507a61f3c03f92b121d225ec52788890e0a29442c98ba131e6488c0c78af6949f338c60287cf158a2cec5e58bff1a9a29dc52e807f10ce2cb487483d318a216545274a5199c630143e78ac516762f2c5ff8d4d14ee297403f8867165a25ec19590e9256229445378c6d14e235b41e988b70e0e1c142c98a4f1e964d644228fe8965b338c6028d4d14de31b45388d251ada0f4c3708b3506a2397c383918708f612cc10a8c091b862e84600835d103b1bd442281ad9f76520a03fcbff19c630146a68a711ada2b1459d8bcb0f9e06b44098c010dea01fc0f386e10e0e08545968ba080ff338c6028d4d14ee29743e781ad0b7621bc1988ac5167620746048813180201fc4068a5117fe29bc6368a711a4a35b45e583d312f631bc44487071fd22e84c799223031e5b4c57b4fe98dea0dbc1ae821f12d625cc12b83a508f6239c7ddcee51f2f0b143594c6f958a338c6028b3b1a9a29c46928d6d17960f4c3e78c5b18a22e841ae8a4f2da61b6444c4a4f958a338c6028b3b179635345388d250f9e316c5d0835d117e116422083d318a2064453b8a5d14de31b44bd918f1ada0e644828975149e334c5288257074a) (ReplayFast.packedGroup 6 0x9accf4886304362e8217ecce3180a300c1f4889d14de33f453b8a5d05a60bf46f591351ce21eec3de85df1796300436b86f5243267e44d340358d0e08f43b48265006a2f2c0af8ba110c650ac1f8874685fb203480e9000806b09943b48687047a0b4c01a93b11dee13ec2f899f91dfe508201ac76905fa0b4c34384ab006a233a255c2650ed208f404885eb2ea61b5cced92712662182a01ac2650ed208f4a2982d318fe0254175802b1cee12ac77b880500de108458882c7006912aecfc96b12e362d1217ec4670931049e4688ce311f901fe6718c0505a62b1460488ed180e278466687cf12f622745e58a5d14e24fbc24f880d108a37ac6009a2b1712342c6fc4053a8a62ff43948bb700a61d843b48c03171201fc3378c0680a7014c0938c0305fa338c602945317fa2edc1e9889d14de33f4394807f180e253c23d82d311da302425591af1802233c90c93b10962071477b42fd99c63014a298bfd176e0f4c601889d14de31b467e872900fe301c23d82d318b22fb417e91af1802319cc9688c917423abc5b742fd8e52514c5fe807f0356301a093c0530bea23e4ced8c0705fa338c16988f9180e11ec6028bb707a6514c5fe8c5911e6227460484ab14de0dac67e85991e821eec1d7880d0e061bd4c53936080a7338c6028bb707a6514c5fe82d318b22fb43948ac500a62e243378c07013a22746018a7114ee29bc53d8d5f0bea34146928d3319fa31b448d99db11e63024cb78fb31daa235cb6b80a51aa62e844069a070b321eec3ec87c5110e243c493832712d23fd485284c303ba049c6b4459999c630145db83d3180e22746af8ac518123ecc5d08a711a4a5b5ccb78d6d10fa3c2485084410b325aac9d5466f99c630145db83d311f2300c44e8a7714f6297448d81ab0666338c6028687176e0f4c169996f28de130c22081d5119e1b5c3dd991480a7338c6028bb707a6514c5fe82d318b21ca433785f5180601fc44e8c0714de31b44768c0932de014c07494a1169260945e58cc71741014e6718c050cde17d4601996f28a62ff45db83d3113a29bc67e91af18021bd4394807f180e29ec48d8a71137e253c2f885eb05a6316436a86c5097a0c9c3658b4533aa098c424886300a63372365c1d3029e3b745e593b102c65cfa362c44119c630141e9811b218119be6718c05176e0f4c169866f180e253c47c86d718060754476889d181229bc53d996f19fa246c8d784bf18021104b9f819b218119be5db945317fa027460182fd8a662edccb782fc8bdb2e84275cb2b19590bf617e8ce3180a0b4c62c8bed158a18e430c8b6f16562e84c5c8fb285fb338c45b8c0507a62d82169cce3180a1a4c36282d317da13ac4758c0912c236444c785f50bda2ffc3b0945305fa18e40438b6f17122cac79780471742175ca19855d08ae6adc365923332de516403b986285fb1a4c17e82d309d623ac6048d911a0a263c2f68bff28a61d842fa8ce312c21b145388a6f19fa3d246a88bcb176e0d8cced866f0bae50cc0078d4707860ef4d5b81cb2246356606c8089081919be5fe876119c630147998f55180201dc89845ed931e13ac6c88d0511d63024169896117da1b1417e86930cde3d2c5378cfd1e923b4c77a8d59179645b460083630bda09e4c2f8e9317fa1db43f186cc9d271a4c2758d911a0a23ac60482d31e9629bc67e8d5917da3b4c337916d0bda3d245e582fd0d8a3bd46008f6511aa29dc52e8a711ae634946b6898f13c22b14b6b8dab08b6230433488631742287610d919c90c74184387466f93c222dccb78b608bdb244450e8081133619bc5d0898f09d62e246718c0505a62fb41f885ed195919be2758d911a0a27846718c0511d6302442e82d308ae19bc4318bfc8cdf22746948a7114f63494b65891b2dae19bc19a8b12931f338c60282d3131d364665084ea91d723cc275c2d317da1b146718c0509d6302435988eb0c6a18e45ee8b6f1b222e840458e929b23364460084eb1812300c4768c0725e6349c7a54e93a81e038c94383f3334a0bcc1dd8523012d36466718c0505a62fb431c8b6f0c6a2f742758c0911d6300c17e88ed0d92301c11e8f4b14e23a4c6c88bca9d274d4c3058b1101b134ee16286ef1dc933367498ccd171123ae6718c0505a62fb469d88ea9cf723b46034d3b98062edc69d8c07013a37fc5fe4d3b835613ae601869319c6301469d8bff102e649c5db8ce3180a34ec5ff82d317da300c40b863517ba13ac6038ce3180a1b1417e8693129e406c11e860717fa139427890d11802387c5e58f7302be237c6b84e1f9eca3c7433e4d3b8d8a387c2758c071a76300a70fcce3180a0f4c1f483df176e2e246fcd42b174134ee3498e9b14de33f46f18c010d2633f47a48bcb05fa1bd4cce868b0d8a3d941698bed1d4a2edccb790c11c3e2dbc532c6e901b113ae6718c0513c222744518c030d262992169c6930d5e3024169935709d6300c7a58a6594de33f47a48de311b223545e58c0132de205c1b18c8917fd208619d87bb0d9b1b3444344eb85a6301c4f08ce3180a1abc60493570d5a4c9c3628693113a2d84538996f344234942758ba1230a316c3348821149e0b1416083af202e044a527c36318fe232e75b843e90431abc60482d326ae338c6028c0713c222745388d251742316c3dd86c5264e1a4c5b0996f3442)) (q (ReplayFast.packedGroup 6 0x3d044068383099e3aac3dd8459193613ac03b860b26c203940378f590be602242bb8c4d0b6113ae3dd8c03158a1c049fe80e50d2201bc7cc858b21722e2470b8fc2899f11649b08ac52142162c4be44ab8c6a2fb21c1cce3180a12241e98ac5070629c453d84cf1a4a246c17088be824f338c602848907a62b145e58127069e111c44e8a71099e34944df904080a7014c22384ab1795014e02982cd1a0a338c602848907a62b1444e84cf94e20294692919115ed12ae02982cd1a0a338c60283d30732234401a8bdd158a110422b90a117420d742558bfd113a01dc53887e7057e35b4b1087b30db24952029cd0519c630141e9839911a2049c1c1844108ae2e841ae84ab00ee014c15f962089570d74034806d025608dc9d592370d223e621c1cce3180a0f4c694412799c630141e98bcb088e34a2029c7e700da0afcc5387b5112e1bec2c180931ec234a201acce3180a2b1401a8bff00a62edc1e98127180623e46038d0511e63024cb78e9b14e229bc53d8d5f1a4a33f448d874f1b6a3d045d08c01101a0e0c334868526c2230469a87e708822f2c1ae82bf314e67943da86fb148d0e0e16988f9180e17d443186d703aa12fc2238bcb34f23d62180c2fd26c1049e6718c05176e0f4c44e8a6f18da049c6048301101a0e0c5f684ab1796057c6e48ec317422dbc5958b888957338c60283d3113a29bc636880d101e30041c18bed1036206453d891b05a6239c23d84ab01f603cc499896311da301c04e88c717fa07744598c99288e2e82255cbed14de31b46718c05304a2d645d084eb17110e0e6718c0507a60b4c68a932111ce03a40e68b4925a612845e5430199c630141e9889d14ee326c1698ac507061a8c5c4824d03721cd428283008707338c60283d3113a29dc64d8a6f18da29c41698ac519f2384c398850517120c043098513070633c44ed83470bd90e0e60488ed180e68ac04e88b317f90c063148bec824f338c6028bb707a622745378c6d19fa65bc40b8d01324e22244468cf9074e549c3118bec80a700d45ff812718060c045fe86db0706105c029868711da30242558ce3180a2f2c6548ba107be2542029cc073456014a20bcce3180a2ff45ff8c0307320b4c20b8c0713c21f3c4bd8617191e297464d887b18125b746668bcb27de2034d149261293606a459a929c882f2ffc6018bfd0706105c9b0823d11da166460488cf0dfa12ac5e58ca9276211ac163927709f6320453185d50c12082ca7a885b1c7e0904527945a8957338c60288af0906133a20bc06d00d212ac603894f2e7e5b6c23484168957338c60282d313c2185c6048ccd17960d8c9f7849f057e20344258a4f23b6526a1c1cbfd180612ac2a487f105ee0bac6038617070515262558bfd18060b4c9b0823d0a92301c40586171dee30246668bcb27de127cd1487a5038210fa2a4d3610f76338c60287ef18ce23b460488170b3215249308b888b33418433e454999c630142a48609234a13945d0971925a1152642a81a101ca529420b44ab98062004343823d0956359440244ab99c6301417b82eb05ea23b46049a4309562f2cd1084cf82be237c68044ab99c6301421b8a2508f62e841ef8d00860300d45ff8ce3180a049c60183010f7627bc3ff87ed05ee0bac6038c01000a0e0e6048ccd20422f2a180c9ef09fe2ffc6718c0505fa2e241f4830107061c9444b86f30de2527cb338d5923cd0e0e6718c05041a08dc5d090b119de4e5460380cb14e2115c3c8430185fa2e2427f901f2a8608dc60090b11742480460342fd8eea0e0a093c03517fe049c5fe876d09fe41c460085f50aaa14144f08ce3180a227453b8c9b1ba614ca093c8f9180e34144f08ce3180a21741cc803517fe14c456286db113a29c453b8a6f14f6349464d8cfd1236014c09388bf1a521f6c3ec866915ee02940c58b1311e60c0460491c1091a688424189370102278c4cd8b3d05fa086c13d8ba1014e218c46997e685fb35cc6928d6d233a1c2427680090016250c267412799c623e46038d05180a00d45ff86db00a6278444e8a711ada0e642988ac50882111c22d845908ae2f2c5d090811c6e1eec3ec8aeb00c2279c093870909da0024005895d099d049e1b199a516de1e2c6718c0505a623e460389e1113a29ec48d8a6f19fa29dc64d8a5d14e21b6c68285f5158a08341c7966f072a2e2402480e5024e157465f91e90a0a30246c587333356470413d8dab091a50e2093c4f109f64d44813405399c630144f0889d14e234946b68701158a3004844890b1b865b4c855403585a6338c602945318b22fb402980350bea1d84ced80dd024e18e45b78b2b07ee05a203bc9e119c630145fe889d14e235b469296d700ed049e01a88f9180e34144f087610bea676c671945317fa3014479889d181229c46b68d252dae01dc41a86f5024e1eec4f6412799c630144f0889d14e234949478a11179501de6718c0517fa2b1460080772112370c8618b24806b014ca298bfd05a6338c6028c0300fe049c343823d006a2e241f4889d066629c453b8a6f14f635b452e8cfd123612ac17e859910c61be42f88bcb344239c4261880d03aa1d542a486d68be3218c37c8019047a300c65487bb10ce20348008e1f0eaa147ca7a45999712300c5fe8ba11cde322460044ab99c630141f4945317fa227453b8d330486) (q (ReplayFast.packedGroup 6 0x436a4abc67322c925464d080a28eef0f249eb83fb07ea028c47b83631132697c03494dd0eee1bcc3768cef0ee205cc39c85cb0936422a3bbc0a307920fd41fd9a5f00d21ddc71f90da8eef0f241fa83fb0146697c03494dd27ae0d8c44c91cf0dfe05cc3b2914709360ec400780c922ca181495e43c9814623dc1e48f3d11421ddcb9543c981460d8c1e4494f80d2065c89e4943834a11e2017d817005d028e47880a291d7215c0e793ee91bf08044658f00918f678c57848b981b2051a051c0a3127521f637e8b1890b70d8c58890650225215693997068fff109406440a382a2004444d80a310aa5a1c47d885b10fa2e2c60788b907ea2a9c0738bef0ffe391a45cd68710fa00444568ba318b62a2452e9a71181e2e2c19992e31819216e3ac8d172d0e454a42ac1510022000442a97ef11f6216c5d2901117522dfc6e88333265e2e9c433898723e9216e1fa885b26c261649fd80e52819216e1b1806d243d215600080a3116e054400883631746302c47d9789181e21545c5885b23a237acc9989872efa303242dd77d075d21565d188fb02a24f54027839d01ce2dc431b97268fdf23ec50080e681471c0445b801102a222b405187ef10aa216c47d8b9126462ea415c887db4e20eba42dc8b70e0231947f880a3116e1fbc42a81510e020d8c1fa88fb0f36216c610980d3021216e380977c90ab1c040a893d52d0e23ec5f28a292e4d1fbe05181510e0222dc00888ad06c6217430b87cf0fde5a1c6329a192606633c9b0885529aa412467e8a1a90ab0d8c588870f044e075a3f7c7cf02a2185c42e80a30e0222dc008889b10aa2fc43d58c650fde391a42ac7cf0e024c8c42e8011115a226c5a387f10fff69c444247f1a4722a4454a8d2514ba3d0cb7740a38e0222dc0088151115a0d8c75286d911f61fc4507805501ce4f549908049001e6ab424d8c652606028c69b8319149d1fc650781510e0222dc44d885d0f9e039c4cb93d526422964c1b8049355a1eac6328deb0fdf4c0cbbe88848f233c6c0374747a1ee0c5a39ac02100460e0238bc8ad0dba627c66187070c8e15a40f592f9196a00c44c6470380ce2f5236ac1511861158e2b485631fdd1b2e34585988d8b299430545d59e0e1edc3d999e50baa31fa360c3df23191a8e40a96108d03086c8c083e306f20634042467d8dfa30e22fecb03069a17f2337c59b193d188e12a81f1001636da2f8c279081a5bac6e644b9815e3682167c483162e12e44ab8905059e40f2059c3f306b63aecb00994e800f354c1a780b3000e03f22f6c6910e2e3eba2d8cf811e9e043436093f08a9337ac75485bb168114ce1ae83f3093e58046c09997077913ae334922489571374a3f43d78de21a02169c34d120d06d60c3837a83573bbc50b417b8dfa1bec3d785d30ba206d479b415f94de31b453b8c9b049a4d2c1eb850912020d4c07a83a8824f1fa409340b981723392093cced045e5b6c2809044813b065cd44407f901a5c82029c5e31032219201ad47d0c5100460298c091da201fc5d08ce3024e301c0af8bcb180a278444e8a711a4a35cc9798c01006a2edc04e8da917fa032c008403580fe2e846718c05006a2f740af8bcb00a630249b384aa824f014c0d5407f80a630240938c0300fe2f2c6668e7a80ff13ac5fe89e1024e300c74d8a711a4a35b46718c0500fe014c60482d3158a23b460387cf18a2027445f8bb708b24fbc0bd908089d7049c6018053181223b46038ccd17960d745098e7d17fd049e029853280ff27840298c0919c630140938bfd113a29dc64d88ed180e01fc6828c0280ff00d45ee805318120b4c603809f013a2edc9b393ef00fe2fb44069a22824f27840298c0919c630144768c07013e68ac682835d1806227453b8d33024e4584344846501ca13ac1ca41278dde049c34293610d123f8c27c9026824f1bbc1ae812709d61c941ca850109f2039481344eb806a2f74106823517122a8445c4127a4e61404392838d0c1d014e6718c0500a62edc01a8bdd05a6049c5b78fb90955049e6718c05006a31aa03bc3331fb6086c73a8ea880a7338c6028ac507a61224029807717fa227404e8a7114de29ec603894f137e33f4636891b235e30040938ba109d6319cb9f8ca92db611045e58f730b1612fc25e8edd069e354c24b818116b513ae0938ba100a601dc5fe809d180e0394860412799c63014244805307a601dc5fe889d14de33f48d78c01013a301c6368a711ae635b44a7885d073200d41698ac502be4474c128bcb01d2049cb9f84cf32e2549c305862b17fe14a4a0444cf80d6038430486e900590e0e5378c6d304a0d1c53d891b14e235cc6b684bf06f6350c09180ab03ba0db44b2412794de31b4c12834714f6246c5388d7308824ec425f837b1a86162c0918187135501de6718c0500a612241e98ac500ee2e840af8347113a2f2c5388a6f1abe35cc67e874f235e301c4a78c010dde1fa4827844127620de42808c9680ef338c602805310ba12241e98399158a01dc59d88a3113a2f2c680838314ee29bc5ff84411a6633f47a0880d20025f7c376835d006a2f74671991d0f662e249d582bf066608349b08e83117101de01a8bdd19c6301460392c70c762dba029cc031942338c60283d31806014c9b08d05024e3a6c5388d250912029453b8a6f19fa2b146af874f1742) (ReplayFast.packedGroup 6 0x2a5452e829120566abc8188c7917e62e1cbcf8bf4852323ec03a813704060a145c38deb17e90a1647d80a3040638546e78629320e039a11fc0a311e2054447d8075026e080c70a8049348a399446b9aad1b9e18b4c45862908f664b40739107281a1bb43ac8463086a3502101d26911ee080c466876733c601d4051804b11f6039c6e786ed21a6036c43f86bf100d080e47b99e301465eb43b38075348a02f447888fb02a204dc1018e651526382c11f86ed28a6036c0259801281a1afc1219187068e2e7c5b297cb239908fe05188f102a201d447d8137348a080c7328a911482349400888f700e6678c05e83af21123c243348441047e1b6444b860b019641649648fdf087a11ec15383fb0f2e2e9a11fc0a311e2054403a88fb026e69141018e651522349447b8073075e3c2422090890cd22a4c5058e0b0022678cbd68767017a182c30380cb20b23f7c2fc8697050a4cc411f84d716120b9cc4042858122023cc4399af0a0a090c312918701e6607a11fc767047e024c689423f91f623c43b38075014666bc00784b104be0a4c57f806d0059080e03a8e18838b23c436a41a58c3a289a0d1c6f5058a486414898c0805f3bf47798197005d01d603a81c520ca068c0d299b7142202fc0b686f5345208fc47b93611eea080a11fd06503460f240d2c1a3038a2c4437d8433034a1edc26c823f245e415a11fc1a3162210cc37d81a50f6e13641ae823f0c1906960d18b1108660a1403a880d038a028c3dd81a5245e319c21480730cd223c486d8151260a31e41f74429838a068c5888433034a48bc1ae8c67050a01d440680a3017a032c51c860511e252e42a241a58c0e1eec588835d09f206946338f1f0c16032c51c835d00e641941428075101a028c05e88f102a23f7c21791cf1922532c007869310921dda0d2c1a3086607140d241a380ea071447481a30f4a10ec17b925d190a181c27a84f910e2202a0d1c1c500ea23a458881a30ab2183427a842900dd15660e2807511d2068c588835d047f032c51c8b1106ba0a1403a880d014602f447888f7047e15160a88fdf085f004447b88f126b2054434b8d2d11ee23c41ae80a3017a10bcc1383c711f6678c2ac442f802223c40a888f712760d741a280a3017a36a4217854511f61566c229302885f23c40a8893b11f6678c9be915315a61fc20d1c1c500ea23a4588835d068a1bec8328285101a028c05e992b019606840d180e1033610ec2ac88cf18ea0b143d6801100e6229c57384d711e20544173800f03a61a4c47d967311aa5eb454989a91c16461c12187510ece36a408e42e78bb6173c36b428580ea07140519065050a0b9c0b388e885cf2b9c034806b09e213e426b967705cd0a163d0906500ea0714142806f332210bc3d388e986d6388450847a7850a01bc27a9a96885f02fc58886fb0aee390a142c7a120ca071415f82850c0e182c2178429912e0dac26c95d0850b07143d08285228e225c1b595d109ba588a142c1c50f420a14234846320ca01d42148b111b462bd40b69a2904050a1615f84370876225c1b595d118ee137414247a180ea07143d087a50f464f8444c8a110876069478f91610f4e4ab428c80e68f4f13c407341a580d248bc046407580ea06941b58897057e1e9c3d7c7b1189a15dccb647a7834a0dac3d384d70c0e01d415f93608f4f01d43d381a506d6225c7c8993709e224ec45b88fb2e491dde4c09302834b07147b28075057e2c4444c8da30eee10e40d2870f0c0e166494988f71e7106960e28777087201d415f81a500de16ac3068075038a0afc34587771622631c964477780ea07147b28b11057e059c05f806f33da07147b28b11079302fc3054075838a3d9403a83c9112e5fa41b543c9962205cc21f4075838a3d941e48075085f2c4405f843e80eb01d444b836b18d21ee203ac3c9019600440e280a3017a19a4917842f00de23a417b8c671e3e458421b843b00e6225c1ae999711e21ee403a862f02a21ddcbe587ae91d33d946ca87b324e64ec444b86fb017e4b221e4c60b079210be2d785a30f690f260e2860b245e01bc1e48a1126de629c56b860c879307140378f75112e1bd43778f1d11e2080a0e2c0a3038a10bc21881c9162241940b980bf02ce100c30583c911d2319c3478e4f26e10f2605183c901460714218842f162241940b980bf02ce072420188990dea368c21299df08461ed49c0806f05ea0e5410144238b0648cc2d1860e87f70d1c28b43c991e2393a0e2c0a308462c4437d842d038a3b5c20187b909b21374b118606838b23dc2118b11085a1bec23d80a300e60f243dc87b7101a100c3dd8871012207140e884a302a20fbc334860709e213d4a0343c980e6108c1fd83c908f6028c05e84d90afa677c0a886070c1a19a406587af8abe00444538777173e3ff434b9a0b23e11dde4539846884723dc4788a110dea66dc1fd8203840601ca1fdc35d1622028c8328e611cc6631c06481cd07f6100c3bb82bf0846489a3bbcf370f6a4e049394403b45246ea1fdc7af1e6e49cc2d185a10c1d0f2605180c3239e12c41e4831b1e6e49cc2bc935c879341942018073018619cc3328581336e284437a820380023fc2051c0a3040619cc681420391ee0d8c44c877712a20f241fd83f512ae1ce4101495787920fd405183fb239e126c007895720b2))))) (q (q (q (ReplayFast.packedGroup 6 0x20343498d930f3618a431695b327ca1464bc186070dfa4d84342822b057a49bc3d941c5927623c40a8803901462a9c0278067038a2e446078c19189e22a46f686db15aa69dc223848300ea2a4c5488a991c16381c69289bf12365d846e19521251e5ccc25f9309082e167433481d90036218c688899103ce20ac158872f083a143c5a841c5888e120c45487ab236e0ccc60584bd2f120b22051c04f00ce24ec0e2844701450716027806700ea0fd405e834f11e2400c9328401007224ec454815134ee2b545c88c0f088e0714d5698c3200a306425f8f2d1a4a08fc0ec928f2e6620ac2ce8d10838b013c033893b088e2b544788151017a400c4548bf5190e26cc7058d25137e2744549928f2e662a7c25f8ed323e216740c582ce814723c4027807507ea400c05e84010072019c49d88a902a207140518dba838b013c033807507ea02f41a79265007224ec45488f102a26ab4c618e2f0f55028e0518b631716594484390ea814722a48db8e2f16e249e44e84075807224ec45b88f1009e00045538cb305c64f5cd564001927622dc4788001260500e60278067127622a447881512056514c00090ad007101ce47d80e70da61bbc039992d281a3474d4c8fe30eb22c9c44f943c80e7013c03388f102a224ec0fb905516fe2e749d08ba900820ccc24184bd13a227346cc8cfd1be239c4121880d1cf2404202ac1fb30a5013e47d8203038a1c0402a807300ea691409b80a311e224ec47b800107a264cc51d804e850b3dfc15740a380ea04dc10181c5014602f411fc8f1127661d40a84203838a01d402a8c1711f630643de8eb50e02028cd2280bd11e224ec47b800102a234fc981848919fa0d74bcf8a1b1719071644d81c51276028c05e848900ea69141018a93152226a4692823f050a0a441a38d9b078e33843348eb0852301d447d932e850b028c05e848904062a4c11f8075075e23ec09b8284847f01d4d2280a3017a12241018a911a4a316c5498e0700e6015411f91451746355ca7c423f814602f42448203152201d4d228d2518b608fc5498e0700aa01cc47d82852a02518c1f742859c0e382c05180bd091201cc02a807515d25f6481598df1cd253da11fc075113623ec442420380aa01d4d2288fb2add031e6068ae916e901ce47d807300aa01d406394d5348a028c05e88f112760544c0283af22dd01ce063805511ee01cc47888fb01ce14c4000804e834b285ca4940c7818e006437884f904062ba4c228fad0ee20692101c0c709f21bc4573860d1cc228e2063cf35018d06963b583a0818f031cb33860b0d12031cb33999100de531c06396670c1619a402a8075014602f447b8073000223c447d97732f96054499783ee818f0154316862f0bae37fc2964055818e015403a83af1275031e11f820322a5015602a86ed0146080c11f82e305221d9414280c700ea23ec09b88f102a224ecd2280bd05262dfc5ce83d503490b8e47d80e7154e5014202429380aa1bb4063807511f604dc4788151127608fc1019a45014602f414882850eca0a4c5ed4055818e004405180bd11e2054403a88fb026e08fc1019a4505c6514c3ac8ce9080a0e8402a985b1cca090c5498e0b1bf647d45bf42e3818e01d447d813711e2054449d823f0406691405180bd0fde0a443b28bdb050a069414983d516fd0a1603a8203047e23c449d88fb02a2031c008813705090a4ead381a5996e00441a3829311aa48e48188fed17e62e1c5fa81a51cdd0a4e1a38a93152228ac4d48d25337222f433495491442342c2728b8f1c621822148c0c70022028c478815100ea23ec09b893b047e080c4508405050b5e543f88054818f23ec47b88f100ea19cca5c89a12a6a55ac86688010d4e1bdc26b80c7310d08fe03a88f706ba01cc142823f05c60042142c7bb075e1bb43ac9764847f18fc05180bd11e205441018e15160223dc47d8075026e01ccd22823f187a2a4c54a8a991c16297448d83c9260a19a4189828505220fec3768759202e3e5412188f102a212241d580f334ee2d8c199829287f70f2403a88f711f623c40a880a3348a08fc61e8a9514ba18fc0398137260a19a4189829107f610a6c6e9a7687f7028c05e88f102a2103c03a820311ee01cc47d8137348a08fc61e8a91152a29749828489152628ac1e499b90c7e19a41898a991236290470a8b01052637acacc8717171d0c4e03a88f711f623c40a880a3348a30f45488d2500e60fec47d88f10146080c70a8075202e1bb43ac870f31660c4cd2943fb87f6110478443fb87f60acc30543fb814623c447d80e712c2355403a878507f6072c922860a87f7080c051843b26ca181c3a687552d86555a1e4c07511ee23ec47881510146691411f8c3d1522349431f82031c2a01cc8159aaf0eca2a9445f86690882218c37c83c912c256f4c5999af001e4d948be43c991ee01cc47d80a3017a23c40a88075348a40ac11f82031c2a6abc552866d0cd630f45488d25117e29045498e0b026e11641e48c2115aa2fd4d3b8c0f125646544ff8cbc879323dc039807511f623c40a880a3017a691411f8c3d152234941018e15160240ac45f845909122a94334886303ce2a6448d8a9514ba290409b840f05260cccacc8aad171e3b8c00d899119690a4e4359175098508fe31f88f102a223ec05182031c2a01d43498697047e) (ReplayFast.packedGroup 6 0x307cadb8ddf31e60a7414f80cb081204f4064436181860b2445186d52ce2030c13e82932b510b26000827d018656a41b58c2f05920fac1ef83d316f62eb45e1831306c23b3a164c0c304fa56a4164829388c649cc2328579141a0a4a1b0c001018656a413e8313185e58cc08999a68627331477e857f29e90b2616490da85c7030cad48efd10fa473c6bd42c980022eb46178441111a5c4a13ec0c32b520dac13e857f0f521eb43d1843f2a16473c007427d8cce030cad4836b04fa4d54149c67b208d0a461f58b7c84fb451c1918f9b0ccd07fe06195a90b02343c332867b2dee176c37d82bf2ba20bdc21d917f0646004a0fbc0c32b5205ac32d81f702e61bec0fa81ff1eae529a0ffc001018656a40fb817303ea304c37d865b02e230bc41d81ff00262124191965b183a1eec2d7880b04064974b6c96e1047f22741b19594840722245388a771ada326c38284e51bcd07fe00080c32b5207dc0b981f5185e05c441d8c2b101a304c37d865b02d6222442385d9183a0c2c54e84e50b5601bcae882f105ea1eec3828a27191e35b466a8a7714b21cc444e886704860f1413e829d172907de000865b018656a40b8816b186622241b482c70dfa331425b880d10761eec2d7925d295630ac03796d918260bd4b5a8503048635ecc4e85cf183a0c2c6c28a351c0e35b452d870510ca139429d855517d107d60b8816b0b021bec83198552cb601bc2b7800e838b000406195a902d605cc1a18f1f29561eec64885810df605c44448c2f038a2fe408f93390c6a4894a65833717d215ec162975f04c2011c1fb94110f7107162c08f7082eb0b1424d817482ab000456c8bd51846056c0aa8562833f1a4c0348ec92ba6067c6ae8fdc833f1eec60f8c33172e309ca8787fb14ee30b452e891e82df00043068391072a136c0ff8231142e044c205415384ca0d9c376982c82a330cc0a888f9185905465be8c330daa054c5e292c72ac2054460a9a930d0e405c303836b2d59054e1b18fb918963a9426f90c1291a036424d96ce82a32ebc380885d16fa30cc1a386870daa182c30380cb01c213944e283610aa104de00088fc81cf000485f40dba1361ed2063c1312f9d02f650a8be48147030c00840758f2e4a0c3ca4073912e388a033c4f90d05013e4e88a930312130c6a9924301d900e60b7907a800323ec0278067127622a44788151007201cc03a905500025fbc3b99845017a400c97297ad0146630c8028d2527663d9c19380c70096039c3768dcf01b6434c35f829f26c21e3a073c03900e601d449d804f00ce23c40a888a900025fbc9729003017a6114bd680a3200a4ecc82a8d25116e29f429740c7916e22cc2974001807201cc03a804f00ce24ec45488f10002231c8d699e30ece02f480192e5078a028c0738521186a203446e40a39276013c82a88b711e205440338ac1173e2db47ef93b318a6048c72c4075927622dc47892691aae5f64073993280e700e402780731aae5f640cf804f00ce24ec45b88f102a200e403997d924d2111c6ab99e70c261e6c31b9877073a038c1ad860b0cd26072039c03911e2054449d804f00ce01cc00088c7235a678c05e900325ca0f1403a99e321b619ccd2e90590cae56d42104073807223c40a8893b009e019cbf79845017a400c97297ad00e601d600891f115262a4470593b3191a2d92039c04f21b619cca5c878f0dd65a6a01cc93b11e20544027806700ea01cc0fb80392cf62464b478ba70dde028c86d86730dd6405c44c81fd0181028e1998ab111e20544309804f00ce24ec2238483115200447fe869723e22a6448d84bd078a33a480880c7174900e60398075007204dc0518428826f2ba45c240a395d223c40a8804f00ce24ec223848311520ccc0518d170eb2559c00886970bf247c454c891b097a0f9c5548b73102e031e2da953681472ba4309804f00ce24ec22388f102a2120c38080bd16020d3c8b989d1139a382c67e909f1b923f3c8f887590dda031c0088eb92ec901ce09b8075009e019c49d88a911e20544b3d8073170e2dfc05193b304ea02f2051cb8716fe028c6324073809e019c49d88f102a201d401c8ee7173e1b4cc7188f102a224ec02780672d1e01cc5d3413780ea054c09b416f902e0b2209bc07515d2013c03388f102a2120c01c804d127622a405e8b01069e05bc5c88bf500e604dc7078e3d20a105be03a804f00ce23c40a880bd069e2ba4580893b088e120c01c88a9038a2e1c039900502de2e3a0e2c04f00ce23c40a880bd325a0d3c03a8ae9160224ec22388a9113645cc7c189cd31862fc467e87590dda39c4d4c888481471d6437699d1325101d605180750072039c0278067127622a447881510906111c0e2801103ea2e1c8db8bee83eb111c241869723e24bb454c87cf123662ea0e2c04f0072067e86d8673240652e2051c0391e1901d60e28039078a22843c188f102a2013c0338075123269b49918b0080eb013c033893b088e23c40a88483078a22843c180e7115222dc44d83cf07ce0ccc05e81f5033e2dc45b687cf250a618c442869715a2004201cc93b116e23c40a8804f007201d405183c5154e07143d583cf07ce02f4c3b835b2ec66694071937705e6154c30841c5b4ee0f9c5c840a380ea00e40278067127622a445b88f102a2028c55388a10906071446b956f11b2)) (q (ReplayFast.packedGroup 6 0x2344228c1d029653ec27784e282cf00044068c2f077a0f0c1e297208297004c00888a70e024d640468845101a589464d8a7702c9047e00080df0e02004c00888a726b202344228c2f101a027c1ae8363255a2eb45e183cd0296047c0b0d4992c49052e0099359011a3114314411f80021c040099359011a211400888a709ca28c4426801904ee00ac41b8c1d29f6025466e40df80021c040098011114e4d640468845183a30bc04f9a29094606a4425880d15ba223444587ad2466037c21b843b204245fc1ae814f038e2f0c3198bad17f20f340b2949b14ee29ec12882531936589480c821318fa24e206fc0010aee02343d680190e02004c00888a726b2211460e8c2f106e0a64d1481a9109a203404f888d111211049399231175a4e3c1ef9395293629c453b8a7b048635cc64d891b06f24754b1297bb2bc2086c06f94a31ed62fe4a7d851319ba0e6494e40df80020a7414f8845183a0d8c66e840929f604f406acc450c6502360099359013e035406f808d0df6047a046c08d01aa004c04f935906d646e4359408d8026027c04680df01361bec05f80d526b23e5c3da85d30845026e3d9809b0f61035600080130022229c0a58c1301be02346178add013e4d64446888b11124fbc5e180d5112e1bec37a88e70152307423d84a1094656dc0078b950b660f4c0b08d4d04a2094c5388a7714de29ec64d8c6d12360e9c0e78167084a10c405f87b50abe17442b9862900de2fe41668b57191a068c07d821309aa2dec57795451c2211545d641cf8002004c00888a726b2027c9f78bc301aa239c23d8c2f07a622346a68a6f18da0e9c07486fb112e023406481cf0c5a0364ae241cf81aa1becc6340d580264d6406a88e6834700444538add26b222341d283a704a603ec07c901911e60a6440c991b039d0356000801301be1ec404f87b3058a4d64251800f0ae615f48138011114e4fbc5e18c2f07a61744216847b011a026c446862917f205945378c6d074e32340748b7b01aa03220b2c0010022229c44e8c2e8297004c06f86ef013e1ecc0a5842d1b45052e009935911ce004c04f935901be1bbc08fcf970f65037e00993590022229c0b29a7b011a027c0e880df192a1abcc5e942528fd037e00080130022229c5fc9359013e05943f19a7b03a22f0c8b08c2f01be1ca414c817f0dde1eec9ab878b111a227453b8a6f14ba31b40ff8093011e128416298f1034662f469d99bb172a1b3c3ad835d023e1524026840702962dea0ffc0010022229c617889d14f6246c5378c6d17864d6414c809f111a07dc23d84a302c20e9c646800f048603ec2d9947119be2e520e8c363093e34ec0fb4165811a004c04f935902ca61040e8849f27de07dc04782c5238a1b24810817705ee1c3c23c41d183fe004c00888a70f7605945e181d103ee4d620ffc0130022229c3dd816517860744c20808d013e4d6404782c511ce1b248868c8105ee11e437d870e83ef1acc47341f58d66520a0e8c001002600444538c2f0532304c046809f26b24d5c3c5888d111211ec25084a3001e16cc1e98d4d1bba058453b8a6f03d22974636918f074e03a40e88bf901f6073c0408b3112f2498412b41d19a2a4d620e7c001111a30bcadb8b9507a635345378c6d074e03a44448ddd14f6246c8e48a7714ba463c5388d6d0e0a058456e8c8d16ae03ec31a8b7b098e13a44998be9164625ac06c9311273e11549de41c5922229520b2c01319b5058644683d318e1023600080130022229c04f935926a62f0c6178f6507a6331400c82c70dfa66ec2e8847b0cfa22340469a7b2232090c638408d8002004c04f8011114e30bc1e9847b0f7622344448c131a9a29c45378d6d18da1c1c1d2820d048621f2009c0c32b5205840b8801306d605cc16386fd011a1ee4772867d25e215fca7a84b0811b030cad48161002605cc163808d0cb6059425b408d818656a40b08171002605cc1b5816b038a1e8c32f943b1de60bdc04641c58dfa53648f6806f001e60547ae4165800252ac06195a902c205c441d880d002605cc1b5863f03ee4974b2a88a31de60bd436a840310fa075c121826b1bbe0fa48364013839e030c00986d50c7e56a40b081f503a2160437d816b0cb20d0c3dd8f1f05320cdc16298c10f72307c40692611bbe071444e8d4d02ca59c45e282f722b507163dd85810df6222453b8203193601bc39785ad20f1004e31f80c32b5205840fa81d10b021bec00c817102d6222445181f719220d0c3dd8f1f053207145388a771ada326c38284e509c63d4428280131b1a0b14c608c1c838b000406195a902c207d4617816b03ee0d0c78f8019192207142c086fb02e222740b283c500da0afcb7b85db1fd2004c96096e131820f0498183cd3091074660988a3166d073e2c0976e82cb030cad494ed018656a40b0816b0cb201bc1a185ad297105860ff80c32b520dac0b0843d057e1aa20b0c27d018656a414980c32b5209f416488a30daa11045d78165198a0c4c2bf816105c608343464165818656a413e82c91e720d841b586731922603c1d091c5001e07440e7816487430004c078c910186228c5d7836b02c20e8403781a1019203a40e7800f058a10fc23d9825137229ecac743a180020584c0780c311462ebc36a836b0c7e223415f914705de0bcc17b87b308f654bc6bd86f50616) (q (ReplayFast.packedGroup 6 0x10dc04e843e805f0b9c4a19a1d35123602009c0133456030ca78401380022224009801126b2027c4538c2f011a2034d1488450946307405380d506c63a145d6802f0786090c4018730805f00040098011114e4d6404f808d3452128c0538045182600bc06a8c2f06c6071c08a843917f2037c31a84f317d1037e00080130022229c9ac809f011a68a442284a3014e01146099a7b005e035474283630032037c3938103237e0f0c72b81090819040e0008c2f1bae1dd408a953081bf004c00888a726b2027c0469a29108a128c0538045182669ec01780d51d0a006417982390e3e0a3c14b8e5681ab000401780130022229c9ac808d108a027cd1484a3014e01146099a7b183a203461788891786035406f835d1c8210dc0b182bf00de13dc39282352c2d037e0098011114e00bc9ac808d013e68a425180a7008a304c27c800101aa004c00888a7185e2f0c5d683cd005e4d640468845013e68a425180a7008a304cd3d8c1d023e1c9400080130022229c5fc802f00324d640468845183a027cd1484a3101a30bc56e8103172a420c0dc80de8207004c00888a7013e02349ac9a290946029c0228c130466040a08fda290946029c426880d1112227453b8c9b0e5e14142718f6b0f5a071c21d410380260044453802f013e02349ac9a290946029c0228c1326c2405a06ac0010026027c00888a7178611049ac808d109a00bc00c884504ee68a425180a7008a304c60e8c2f106e203444480d5175a040c9188d3d0d1a2e54106877519b9040e0098011114e2f0c06a8001002600444538bad08824d64046884d005e006442282771786307461788373452203444492311a7a1a3467c8b95041a1414a7d965902163daa06ac001005e004c00888a7013e02349ac9a290946029c0228c13108a3074617880d111249cc27b857720f233e2017c0130022229c9ac808d013e68a425180a7008a304c1b5802f1dfa040c73192c9019100be009809f26b20234d14816d00264d6404f808d3452128c00888a7014e01146098e63005d029e37e86fb02da23a2022c161002600444539359011a211460e809f3452128c0d4880d15ba01143dd87a501aa528c21f81cb02ce2f0c0ff811f0c562fe409e814b0012144c0b2888914e229dc6b68c9b0e0e029c106904c823f004c04f8011114e4d640469a29094601143d280d5086e211460e94a302ce2f0c0ff88370e02610417b806f0f4605844268f6b0345035604687a30f760584009809f1112037c9568a7109ca2a8a022c00102c21c040098011114e4d640468845183a30bc41b8299013e68a425181a9109a203456e888d1116222406a877f0f02011477981cf033a0d741b180df2bee2f0c5388a77293633e464d825104a6074c3d6843b029e071c0b181c11ed62fe4109811f0176032c9cf94dc83a70004009809f008a06749ac808d106e68a42518ef3039e2114380816101aa1dfc27892ac833b004c04f9359011a68a42518ef3039e05840ce41cf86d614da0cec437057e1eb40e7404582c2035411f804500264d64046809f3452128ca5187ad057e071c0ce927312864b24000801326b2023441b88450e021dfcd14871d0a9e18220cec10302c2074a022c16101aa00040ce820300264d640468837108a1c043bf853102c200444538c1d185e0a6404f9a2903522034444889d293633e45388a7714ba0a4c13e836f24e6162c1648d6d04a622242898511122224cc4f38a0312d6011416d84ed1fb109f6000888d0882004c00888a726b202344228c1d185e20dc0ce8bad138a68a444e8a77193629c46b98203101a526c12987010f021dfc0b081a915ba09f480c82c98c662fe213ec0cb21f62dec0f0939e847f0674220801326b2023400888a7013e212c446835d084e037c5d687b714e248cc6b997008407004c00888a7013e2f0c1b18202833b004c04f8011114e07fc5e1836304f9058638080130022229c9ac808d108a20342829625193629dc06f827d0002004c00888a726b202344228c2f0e022034282816081bf00040098011114e30bc04f835d047d035600080df0206004c04f836b0022229c9ac808d108a3074d1484a3185e03540b383d31785035606f81030026027c1b58011114e4d640468845183a212cd14820301aa072c0b6816324ee409c919859f0c56052c2aa94fa81ab040c009809f26b20234d1484a31dfa02a406a813d8002004c00888a726b202344228c1d185e20dc14c9a290352203456e8bf92932047a081c0010026027c1b58011114e4d640468c2f3452528c16381030222669a08fd7852031037e009809f01be1edcae8811f039e10ac13e8203033a00040098011114e30bc4449359011a211460e880d106e027c06f8d3d172a213400c839904ee1c0491881d324e600ac66e829d053e04f4b2c41d389c6004c9ac808d345244cc2d3871c833b004c9ac809f011a68a4251884d1ed60a4c0e9819d034601ba149c01326b2023435a9a288407004c00888a726b202344228c1d013e68a42518bc302ce000400993590022229c5e1808d185e080cd14427d8002004c00888a726b20234617809f3452128c1e281ff17860ef4101c109022a669a0ffc00107a630ba0e7c001002600444539359011a211460e809f3452128c4268c2f0872071c0b18f6b00de059c5e183d30347004c00888a726b2) (ReplayFast.packedGroup 6 0x40e1328367147e437c8f58ede802f005c2128f7707d62d9401f8079173e10cc00996f1078a030c00888f30d664fbc5d4946920aa40eca6085b3173601e47fe8b9f04f20e6402385eb02062a1c5408a2b1416381c4598ba32eae1f3c96893c5133e13941a285570a0a36240a682430d32657c1df41039736069c875866920362e8a00bc4251eee0fac5b2803f00f22e7c1e280170c6a2e7402381031a122be481d4017807e0fac5b28425078a030cd1484a7021207849e483bd06c6037400b8195028d040e3bd8775260501e60868fb918964c9c130945b08620c6c191889701ba13743dc403f8866004c1f58b652de23ddc21283c5174e01e4008803f021a3ee434986af264e59c4bb9826128b64b2c9bf843108f62e6c82a8a91068a54dc4df8103217500fe03c803f2ee623cc91a4079974e10ccb7880c303260c2cb38403f973e10cc1f58b652de23ddc21280111ffa00fc5d78045173641540df8a351a4a4a3c29786350f7601e49838b9c837f0fac5b2803f175e01145cd8279073223cc5d386e300262ea4297932f1dd21cbca7f8eeb122a2a1c54585b705fe12d425d82ad133e4a7420a86990c3606fa01fcba724722a4c31a8e07173a011c6e98505007e0c2e5d4932f0009064e1f58b651eee10941e28ce7173e530418580471e5e17d48a78d090d4e17442ec86b90cf6198436b8193130505a63b18265241251c46c184df112e05a221ad30709fe2b9c0954433975a0f7c1024431821a0fdc1df442b912e1be413686f7085510be37886f3022510b645788d88857044c1e14001800217c2214c0012049109e0008d58884b0004afb44238002598a20ec0012551105e0009294824b0004092440d80021e4a205c00118a91026000870a880f00048344405800267620efc00103bd100600096e687f70004ce643f58002670a1eac0012a710f4600096e8879300049d1430b80020c2a1d0c00127c50e1e0008c6286c3000499f43438002542219bc00129990c860009584863b0004a9643138002414a184c0012a8d0b9e000953285cb0004b2c42e3800256ea16dc00127550b2e000939c85930004a8342c18002559215bc00119050a6600093b8852f000494f429380023892147c001081509f6000840c84ef00045c9427180022b6211fc001184508e6000840884670004203421380022f02104c001185108160008c2e840700045f3420180022fda0ffc001175507ee0008b7883a700043c341cf8002306a0e3c0010efd07060008c10834700043c4419d80021e020ccc60709ca4b420bcc2272c99059e044870f331618320b2cb1d01860fc41ad8b110226631c06483bd072207240bc4163800230bc5eb8c132b862e520b0ce270e95052e2fc92e0827b1b7c5a8413b8ef658f209cc89d026229c208fc001279e64945e041038c92106a053c3632d161ce2046c0011c0e357c44e9934808b00bc24f836301860114047808d078637dc18c826d086e10fc6ea819702ed02360228093093e030c527831d27de1abc02280c30126127c527831d27de1b2418c8e57011a0fcc668408d808a030c049849f149e0c749f786c906c60234aa692c90c1502360008363008a22640618093093e293c18c8e5705824e7420684db027101161b180c3093e01140468209014d03560008c2f1846304499f8f22813f535444e8a7114821e5c5c78c0d23022e9a04ec001185e308c9d48c10811b5fd406a8308808b00bc24f836301860f0c022826504ba5fd4479934f1baa253c0bb404586c6127c1e18899040a09c43a2809e805f127c1b1802f0786011478090210632023473e8270811b00040178363093e0f0c0228f0120420c6478c82cb00da01a4172808d00aa36041de82651bae0fdc9a7872703ee003c2ed85d90c6613fcce6408d86c6127c1e1808d1bae5d24378906b001e210c9f785cd110d01161b1849f005e0f0c0228201063210acbfa404586c6127c01783bd078623cc08182f7100e16b40228d4704ca04ec04e8682808b030c1b1849f11e610fc9a78045032e05dc05f810305ee201c2d6983b0c1d040e0178103023e04ee1b1849f07861cfc13681f6823f000401788f306c6127c0818dd7087e0f0c061934f0f0e011413883211bfe4fba081c00111e60d8c24f843f032e00bc1de83c30206577c13283f107ee4d3c23c81f7001e176c2ec863305fa6732081c8f306c6127c21f8197005e0f0c0618103023e4d3c0228177258202fc6ad93ee823f0d8c24f802f077a351c376809d0e41040e24f836301860244049804504e2213c37698b327dd02761c39082811b09c441e98ff0eae4fbc2eb94230cfd00be24f8363018600bc4658436805f0d8c061849f005e035418e8319013a10e472b93ef056e1b24357808d281e4b2469c408d811a000404793390e1e103204ec02f0186027206fc001287e308a06ad7f5059601a4ccb402f893e0d8c06180a7058200ba053d4a3008900be00083630186127c46f8e5711e600bc1f980a7338623aa053c3630186127c46f8e57005e0fcc06a402f8d664fbc15d83630186127c46f8e57014e042409d802f001d029e47986b3012a4fbc0fd82bb014e215c06ad3670231029e00083630186127c46f8e57081a00649fb884f23fa24fc3ae915f0a560a7c4a1854b0e39027e35993ee813b59e4ccb8199202d023680b9632808b)))) (q (q (ReplayFast.packedGroup 6 0x1860af81ff1562028c5cf85f90c6a170c44e8a711a4a35b44538683117e19ac336845900c224bc4f389711dc2087c53586e113b50b965388d6d002e184c35788ed29062eb45d3977b05c91d9600b81ff01ba09941e783bb07ee2d9431d8639173a0a0c5cf43cf893e0f3a26ac01703fe0f142128f7707d6037476f8b6509aa1d660c99312879f2e6c476928f17590b965cf86af14ee29745388d2502be005c62c8d150c520f3c406885128961d244338051064e0b921e7c0a3174e22c4380885d002e23b416b83cf17590b5e3578037192a62f4007415f8f9e170a07ac0170e522ac405188d10f1623b44198bad0036294a05dca7714ba3aa41998d3314e234946b68ab10e0e1c3414488890a7a23b4c888bac805f1d64051401791da07fc05d88f3175200bcbab8ba30146004c5d687cf01ea0f142128f770ece005c35788e3259609845cf83bb173617e41a2990481eb00bc5d188f317522eb43e7801303fe2e94bab8ab1014622743418ddd14e229dc335866d1ada349452e8c9b10f61c1445f96dd20aa11644828aeb15de03d416b854902be2e6431a9367173d0b5e558802f03fe2e945d188f31752004c5d687cf2eae377405186830cd619b444e8a711a4a29dc52e8d6d0e0a326cb6e88bf08b203d459a8ec70c6a14145cf86af0c5103d649589e3322213b40058548817700bc051876511e62e9c45881ff174a2e8cbab8ab1175248d4bc9889d293637745388a7714de07a46b68a4114ba21ec63682d724fa330c25d8deb043e15a44b58973131224cc4808255055e0564240860106a612e407a80ba8ecb07fc476803e8b7b1b8c8e98824886b1b8c4118cf483a310d452f89ef0fee16f2017c8f3174a07fc5588ba90eca23b40098bad0ee22e6c0e88ba7007e00bc99786e30ed622743f98b991c6e116c22c8a7114ee16545208a5d193624bc3cb86a31df264620e8c77117361d940ff8ba503a210945cc889d0ee62e7c31fc6af0c5266dc80b84dd0c7e4d823b9c1ff156206e431a8b7f11662e720e8c7711736127c1b181d134522c448354771975223b45d684470ed62e9c55881ff16762e643b998e50ee22e7c68a8ca50d851dc64768bad03fe2ea4223876b174e1dcc3b38e050cd21dc23b9c1ff0d5e1b245cf87718c6a406c5ce476b975a07fc3c58f0f007e38d23b3c1ff084a639400b4765a46a20343b28767173e1abc47391c70c5234547a799df0aa64b623b3c765246a20340ff876722c23514b2e47678dde1ecc37784ff11662afa3b2d235101a07fc5ce876526161bbc35782068ecb2e7491a81ff0fda45843f58635173e1abc9b093fd330648fa3acc5f91a2a2e7a3a3c0fb20151b0e36181152ab11d161b783e5086204c45bd43cfa0aa54821dbca1904260f3c13b40738dda01ca0a9c76106b6165c1df83bb27360edc0e686ed0dee6a6c00797830722126cd6b81530ff235222cbc6f904d660b224cc8670b2e21b20a9c3f1335a054cd6b937500de20242378498828b507c28f80470bea676c19e861505ea089444380d9028a210238bc26334a90c7e726831f1f011c2e33997508dd74c9c7dc46d39b1a3824cf04667869e199a16bc05b05ad198633088528d9f1bec3d7401b914e006a001c34b00051af637d93508d770c8ccb045d783b2175a05acffb0169026e33e809a876f0ec41db40058f7e0012292c84f0a491536c78854c8c7f01a4c2a40158c7e0052332c63f351105f631f817c82ef18fc0bb45878c7e161a2c1c63f0b05004633280108cbf197c00846638cc600420b9c1730021197632e801082d705ac008417182e200422bac57500211ae635d80108d571aac00846a78d4e0042352c6a5002119e633c80108cef19dc00846758cea0042339c673002115fe2bf80108d6f1adc00845718ae200422c0c581002115e62bc80108d6b22dc0098c5c8d5322dc00988c08d0722dc0098c508cff22dc0098d9a8cf7008c68c46679126392216bc05705ad198637c88588cb722946854075916201d232cc48916bd000e0018e02873f33541cf43cd879a3eea18bc8ad062d195e00c929a86e30dc4104462f91563e321b6d24f06d9187645390e48c374a2c6de4611915a1d1a2f8c8ad1c65176e1b1915e8baf1a6489640b5825e02d22e7c3dd22b917361ef911c8b6f004caa945b590ea08122d7c0130d7916ae00992d48af715ec102459fae8207022bbd4bb0da915ce5a98e388a671dbcba440c3818614ca1dbc3b714fd15be81a82048a4b024c2924559a8a6172a2abc0dd3519155645692428aa7213491d454daefe15322a7c0251c21152e0118dd88a93008c67b454580da63b229bd50f0da90da6993955a83af0da40eb452b8ec24782281c7691f2513de37b9440878f0f1c6d444f380463f12277c36318fd096e047825a89d31bb462144df87e264c226cc6f3288513563b49252897722c4c5b44b78dea495a0c9c3f7032512d686581c089631a3c6b244a7ae6a073a23cc7ed129510fe37997d288771be4d1341df91e6077a21cc6ed323910c6b5c8702882b5d6411f43c1ad42073a191d6710da90c2e9e6823e85ff30dc1094195808e34240ca41bf908205a20cac265008e06520c9c10d0325040e02387690205069e9c6897f086106561b3876927ce040cbd99978832709949f383c1112e037429394411fd218ca0a3c6670021) (ReplayFast.packedGroup 6 0x1d5c3dd81810dda1c9cc9445ef9082483c97d800f0bde682444347a182625f123c6ca0f0f191e26007884120b90cfe47c87890bde06043dd9aab0f42024c41f86ed0eae5dfc4439115067d1e86479820535561b543c48093012219a40c084290f4619cc3d08ca506d11e8e0e89aaa8f43080491c8a911a4a46141fd910303fd1e2636487888f2723e4d5544e38dee149c271478d8dda1e4a3c4c66903021eec33986870d124d84d5581d10f123ee43168629141e10bc3c687938eae27f23c6c52d1ac60f5c306823714711e260e8820504021e241fd910306c241f43cd4789901a1e24214879a8f13399caa798fe8f0f19d433c806e8bb3156c2ec914e8e7f05c435586628e6f1a9c36b450b8cee32a226ec4dd20e514263498662872f1a940a78662845f1a9431641818f761e240c08793072e1bb43ab8fe10e4e5ff4117808927f90e5e3c981810f121eec1cb8345081a142411b822f26c2405c38745098bda0b6c939846308ca1a142808a791ebd0e5e11f81cf0f261eec1098789030223e410287cb0f9a004c3c3820304e21e8438184470f461dbc7cc913f046a1c9c3bf86910096047c1cb80a90a12090c14f833d27f9142623e86e31d8226cc4db89bf1936106c20c878d05561cdc28585090e7d1e8e109847d039e09dc1db83c9049a26cc64e89bf2b191e860e782130bda09dc1db824d11e6073c109823f0daa0e1c2148c9c8bdb1dbc2f6439788fa079c12882ad011210641cb89c1078a382c7604793847e1e240c088f9040a07fc1b084250f261e6e47986d48f27084c1a387cd0e0209c43dd84891c721ff47898b4f041a07a47058fe1039e27546458187044225bc66741818f121eec07a82050d0e181c28096db0f121eec07a82050d0e08fc47686d504120e1c8d78a931352084c70586070a022a6448d8a91137e22ac3e087c30e0207fc2128dfb2182032c46781ff04e211049d884bf097a0c841c08333030234323c7c2f3216a65f23c3c7870f136aac47c82c28f0f074407a90b104091e1606e84272d3d1e0e2218702824b04947dc478187220e5411a828e8b47168c2c3424f8dc622ac6e68ef92dda093c311477f8de63af2142c30705091c9e37884f90e3d17b611a8f990bda1c9a3bbc2350ac259bc3b9d40b1d751dc60b980c88ed705cc00840b39c1a02ca0d5c1ab0c591d9e1a38703008a084a3b2c7c30f822baa3a8c3d70111023e2af865e80ab023c02a809889a32bbc4ee88ab0dba32c46db84d11ba502d63b080b48d6f1ae435b800e8e7f241c59945c38c66170c30346338cbe57fc00845c39faa3accb4c86628aa71be437b80d88a7f07fc109842514e914be58d892a8a5307fc1e2834307b605a413b44d591e61354476951b0d5e639226ac8f311da546c26a946909551356476951b3452045468a44aba0ce0da21e7c3cf17e912a688183fa879f2fcc3df8bf882bf3d3c4278b0d02bd0b0e11f82090f7a0702030c8ed00c1057e29494130c6501ce37c86f706b60fccb1993e700e50186030815f0dda23cca8d415f9d0a00ba07ac23f0f7e0822030c7bb005e0d6c37a88450f6601841618ae280c31eec37a88451bfa51a4007857d31360a2a017c01700c21bdc0af80f5095251a401787bb1bfa13742be905d001d00be25488ed002603d401781ff1f5629c46928bad002e4a3c45f83cf173611040fa82c5204112a601788f3175207fc5bf8fab14ee297419984ab0952219a255c8ed175a00bc5bf88f3175207fc7d58a7b12362e647178b9b01ea057c0308019002e1eec3e78dfd243212ac5d144a9805e2e6407a878b11da004c4798ba903fe2dfc7d58a6f18da29dc52e8a711a4a35b45d68f7700c2131c00b87291562028c4688e37117e3aa4334866b0cda11642dd892b202e00c45248ba281eb00bc4798ba903fe2dfc4768fab14de31b453b8a5d14e234945d6815f1eee018426380171562028c5d388b101ea4cbc71b8813102a19ac336852f1d52415422c885f008a0b5c4958aeb17322e7c01880fb1615057e01788f31752005c4068845174e23b407acb7f066607fc5d694191f5500be0ff8061002e03d400b80610dee13543a88265084a07fc0af82431732227400b8851109e003c0d480a3108a2e9c458880d11e601842638ab114e229bc6928a4118da3b044768bad0a5e4cbcad8845b08b219ac497892b132200c41d283a9090a03a47c3802f0952650c15744d5802e057c428884f001e07fc3b4873f173a1354a2895fa89ab005c3b48b9d11e6057c422875d17462e9c4068ba903fe109415b853b1695057e4798ba9002e018437b84c703fe2ac405184d50eaa58d42a6824304ca2e8c2128b9911da22740af8013175a29c45378e371a4a31b4335866d117e07dc22c847b125600c41d244d583fe018400b80f58a362e74293930a80c301844798ba881770ebc947406180c22e8c29f8b9d01ea13545388d2510ba01845d188ed175a005c05d852e89ab07fc26a889c8a7f514c00b42e5896e07d207ac01703fe18d431d8b9f16ca1abc314855300a102ee6dc905480c307fc0af84d5113a29c453b8d6d1a4a2974699806116fe5bbc75485bb0176086407a88ed1562004c8908bac81eb16ec5bf853b0a7e288485280f480c307fc26a889d14de31b45388d2502be005c13c8765173201841728d15006e03a4cef8b491735)) (q (ReplayFast.packedGroup 6 0x41644d810506ca09dc1f381fb2ec6038c8bd82f31d761a2cc9e4365878a226c08288a70d160d6c1b280e506810d96c9f8390820b23b4082431584ba0d92082c89b06b60f144508201062a226433b827709d204141f3810d03f519de33b889b06b60f14a3d804b1146119c75d88a90c1e469484c84f50226197c1df82610d6d22a61ad9a490c660a6c2ba80889147226c1ad8899078a0e44a308836862b226c1ad83c51146039407181fb00960f9c13b88a70d160c5423392af160a0e3cb9f8837227201540bb48a788da456a18ac89b1146038c0fd83e704ee03941ad83c5062a0e3c8ad8227114b2cb403743159136228c07181fb07ce09dc1e28ebb34920c54303429b84ba0a6c5a6431586b613d45968adf04ba0a6e1df829b039a0c5425748a386b60f14ab1839105e6299a450c613113f4b1c1fd450b81ca19dc23396fb0a1620dc03785a509ea515c32f489ba58e047a445c4292546073a43acf4718b630ca438c36f0daa27141c08df5021e0d1c1068b9703ae2f12435c441276212f425f858b10bf076c5ad48598c16416400886630b42515a429c6870f76233c3438181088223e4610889d138a29bc53d888d19fa246c48988d690a312e4069484f890a27e205ecbe117be02f4968484d81224942402c805109701bc345860b0342233a3afc8b10f16060413887950ebe1e5a424d8932b5d211e99283d1252d210e31a8bc6907f13c488042ab80323d64662806b0b0501d6381823f03021e5c155879504e201d42b38155088a428c20546bf81ca10e43ae8e730a0213e4037808904be1afa2b5c79d0f2e209c2b5429d85360a743bd804a906f681c93380889067225c37e86fb1af920960b584951eb205ca24ac5810df61ec2129c495105a094c51b48238df226d240fc8b30519201e339866290071bb473547fb963643b448347f9a02e3cd43cf47f38452097c43e47f1903e40e2218c6f5108e10c23f7c6930cbd1f0eb3b806e8f833d643d786fb13d11ebe3d898a70af201ba3d6d32728e91eae382870d0dc20b742a4414b82960802083c107331218b23a2c0fb01f2102a067c2711266102c0678aea8e270d1c4ed899d1326433c52c8a91144e29144338de30bce1c1c73687972416431c10a8e9c86ef35b469283768ae36624083455990a263c226cc57f0cbd10c62bf87b087cb1bb448b43e18faa24121e7c57f0d4e197a1e5c5790cbd0c060b5801085fb19cc80d428da162406c3ba934d28a60c041e783cb07c20a34a298301079e0f2c1f085cb334e514c18083cf07960f84334801326c20bf43dd8e3687c319a411f8209040a1b541008f0b0d2e19ca146c3c513ee1bc46779667017e225c36c945306021dd42ac8669079e0f2c00985cb26360efc1de824304c20a3423d901f0f76497478c843d07ca28d4548956f094e0f8439843e5802634943a288bd17590f3e3ba84ff148630fc44b86910c1e4e24c1d43cb8146514c00983010b9600bc26c83cb07ca15c421885f917e62fd41e7889d14e24b3471b4571a8a60c042e584a688630f941e59453060200bc2e584d900261c4c2188045017215c49dd40b9984202e45e84713868e4eec98f4431ab7e406c3348e3687cb514c180802f0b9613640518013047e06040e782010dc617e41f2804504260d1ca3192e087cb514c18082010bf2073c11f86e30026172c2b8916706390f2ea298301005e172c26c80a30e3e17e41f2823f039e07ec37183cb0e26011421897a506390f9601783e52cae2dcc5ba8b77008a1b8c3df84312f4a380238fc20107ca2db22e5c77528a6011c2e547138eea13fc1098b3f2cad15c61a4970f2ae21c0a26cc0a3002608145fc8c25183a2dec2fc83e527760d1c1a4846b978601145eb43e18e2630b2180c9f719de1dd49a686f12cce18b434983e10d2213fc303866900260c04aec88d5152234947938013040a10cc6b8430187c227dc6778775269a1bc4b3384ff0d22181c33480130602345436a83231c6e30ca180c4ff0c0e1eec18042c3a986423a157d3270a5a17dc00799c50c5506063dd8181055e0b0c07a82050d0e23b436a88cf0e3e1eac23590b12182283c652901706d2586c049852c88d7073c442823f11561a1c10090b1040638ac2868c9b2b262a5424196cd24721c0c3498363276211ac32f86630ae215d40b88caf02e6136400747ab8f76060415782c301ea081438f86872182329480b87848e3f23b434388cf0e3e00dc3d187aa8e3f514c37687290f5a09dc14b875d30f61c7a3d6c8cf04f21eae376946b1d0e32947e983d68f475dfcc4993408f270224c96843f056a503238fc6ed18921d74aa7871e867f4b7cc1983bc855f060419f87a30f260abc3cdc79b0f4b3ee40e8860b141e405c3149331276a14b23cdc6ad03a2182c30390171ac63294b0d42af8f461e4c157879b0402073c0e882030d2608fc2148ef51526381c71542af8f4608fc3dd8181067e1e4c47c82050f9a004c0e788f30daa10a43d2870306c61c0c10081d104061434ac982af08f60fec303860b202e14040708a6901b11e9610081cf0dc639c45498e071b4a1e923cfc1730cc50abe38186e30e5e564c51a8c9b091612345208a9523f648e4577865f0cc6262c2af81970f3e0abc0f381730aea5e6c1eb47a99c0e36923d3c201247238246d247a583a2080a3d1c8f93556) (q (ReplayFast.packedGroup 6 0x13c427284b1084a0e0c23395eb061115860ff834703f61a1c8ca89b31c1635cc54991af047e430406584690f060dea0b7c2af00aa1094343816f218202cc06590590afe11a497289cb152615842e4c5a7175d158645692e5084a65642b0869318b24044a8c89c514de110c6368bb1179e549c5e9457f80aa406c30384f109ca12c42128551056e22b41c192e520060c242e48467987a23bcab74383a7620dac4029149119d05be15790b108ce0abc02a86872a3229bc636816f0afe1cda0b7c0552a3229bc0b78a7b123631b467e8a711ae635b423382af084a1a1c456857f25ca400c3c9905b32b258ec42f91f1173e2ed45e485cd1226110c6d983828aff182c234d0590afe06842348e3f0d9515feb9f94a500d21b2a0b7cc6d19fa119c157868700aa181c86084f120b20044331857f0d261aac007816f0e6e15868478de482df05bc1b5971a88cf0154194951914de33f434595a486531a1c30390c120b207e2157c8f90d0e015423383870daa0fec86080b320b2181c4568329202e14041578561209e1bbc3f4868f109515860ff81fb0426315c2b042af80aa07fc2208443055e1c0a194c607115a032c02a81ff041207ec1098271084a0ca446784410342315c29f8a390aaa354c6b9802d139e21ac765446d838222b4104823f03022214203989121a2192c38944678d0e119c23683fb2182181c33b904f0dde1fa480b8501034201bc347c2e90f6e12b42c146778c0e032c025805504721094a8c8a711ae619dc22081a1147238fc016938f1d962bd40e397db023a4a941c083472c066222236c055084a1a1c23683fb2182032c30385010d1e11049d892e52796400ca8c89c514de2ebc67e85608d1f1a1c23683fb0c0e015486090590196109415792e52796400c14a99c726621b5c349951914de33f42b085390b4f11bc5ec4561aade30f401b869322550abe34386070a02405cc7c836b1c9e39f4b8d82ae88db015421286872a3229c46b690c10196181c23684e5056e233c22089c5068e62245de9823164911be22189c488db3b644ef446780aa02cc1fd436583f2183a0b7c68710b24ec2059c68721821a9482c866280ab4b1c476816f08de11b41a088f907f605bc75d868f0ee60d94237846700aa02cc2b08607141e13942d381e50aa21b5c349889a870b12f41c284be90bf2db48f88b7c870b076442f436591da05bc1c28ebb0d1e0d9239bcb7d0e6e2f122e1c5c30c150e1647c83848e6f2f646e48bfa870b05bc23393cb20063aec34787730882015405983850c0e13942d38577113655bc3498a990dae246c9de438582de43041c2858882df1a1c0b743898b061ee20b7c38902dd19865aa870c82df23b40b743b18e0e1c1410f897113ca445c32786010bfe2432192cc0f17163a3c6f5416fa58e05bc86041f980223f54331419f856640320b7c0e503f22234258806f00aa02cc45b868711f242c4303886309ca13c41158551340e0e3c3308737115a1ddc44f8a0f22b64c840078267056a082c0b788cf05e20c941d8819f0c59227e47c80b300aa07e485886870c0e13942a88c6f200635bcab747778576626404c86648e6f1a1c30384b100de1a942e187373132197c88399471d651a2e3bb868a911b0154059811a8e6f0aecc4c809909de5ac433285eb0e6d07e634381f88ba72234449865289c7138c29385870ba618a244dc3091aba3d2214ac5a7330507e614a835b119e07e43034837a5121a5c8f88f492bc648445e94295852a227a3c9cc8717a51dde456869718791a2e5f98bb517ea12248d74295a44a0a5433bc607119e0ca672284d728b90a5630390c101ca23e43489017281a34bcadc8501340e08dc16d838f33060a54ce38793065118f65388d6d225d049e349808e80ab049c2b080548b73038cc9e456186b6295c860450b86b62c44c63811313750e26b71973e80ab1a1c912812703f623e402a846d08de0d0409381fb11f2015411f804b0ee6070423387031d7608241ad90c134920e2459688ed0daa0a6c241979f04ed015631e8407038223b436a88850412060411f80550e06120c738979f1526158413b4055838223b436a8885047e22ac1049a4d00aa09dcc14979f14b211ec52085b924fd0156476835b07e2229cb378227072220dca5a805502ee142a31ec8ed0daa221410481812f6242c413b82031bd6296c6cc8aa1041a18f469788ce8ac328ac72a966e824f049c34390c101ca5cfc75d8365963a2cb2152cdfd108a0582150cb11318e0e52093c12711da1b520b7c16f13e9049e11f81270426122447c8209235e2a4c5158687030208fc0e082698c0e1394592416f856605ba093c56111da1b54134904f024e2cb475d4269847e23e41048213016612248d78a931c16381c85892c7040607ec13482a1040246548b883451cfa073a150c561042643040728d2f1952103472d862c84d34b1c8588489047e08248d78a9307f615848609327202e1e4c044824304d20232130c35b044e0a6a082c3eb16d502ce96382a50d0e29441b2806b00da0f1444d80b32d0a0d0402582a511f20d6c8f7940d0096071c08282a104c248c2152c68706ca02cc44d835b078a45ec1c782a52d090d96059889b06b60f1475d917b07220e3c072806f04625a12152c2271659041602581c7054902ce44d8105016607ec1f3877704ed) (ReplayFast.packedGroup 6 0x4fc38182c90daa07fc1008349115e110c241815101c2036402383f70682089414d415183fe032c0fd905907ba0dec4d28cfd23e2142446c413f80aa005405e811b0d0e181c27890c1019642c411e8141027e038406c834102a23224b9f8c670dfa0af4d248a630415054605e86870c0e430400a90b100aa046c06584e50282170c41b8a931456357c9ca815482832ebc191810e827f1a1c30384e52182032c02a908f028205bc64481510d2e04fcac1416f906e2a4c515815507be4d0a0aacba3174e5e4c5924141a11e430402a905901961a1c194866319121a4cac18151027f2a4c6af8639272a2d9208dc6870c0e13c427d90c1216208f49d888cf02360e5c07080d9056e0e0c40281550eee0bd417885eb0d4e197c36b84dd028204fc2ad974d0339046e30384f109f611a482c8382817b015405e81ff0daa0054343811b0e060d244578443090605bc1fd90172182367430380dd01b2038438882990e36503410582a7057a10642e18fcd106d05be381848300aa07fc22188af0692080434383fb2182181c07090990c6647c428b8a910db2101c4df8c6722a9046e343811b0402082436a82030d0e07041fd90c10c0e038415b84e5039e205c973850d0f76060436988cf11ca1a3c9d840bd817a0054343816f07f6405c8608d9d0c0e037406c80e10e361c442808299281a082c15a968b095e078491e416f817a1a1c08dc56107f502f61fd868700aa430430380e109ca426405e86330236319cb9f8ecb08e20ba4269411b82362a4c41b83230aa1046e5158d5f298a227431a941a817b1a1c1fd860721321394860801500aa05bc15b80bd11921ba433b40bd8582576408d8a931456531431a80bc8237046c91c8bf521fa2fba15bc5531d4905be34383fb0c0e00541b1909921821c4c00886ab0d4e003c24d8155276213d406c82672d15055646788f509dd043e08785a682a35c3c5cf871f08de2f2208dcb9f175e2e9c9088ba8802b23b447c815102de1a1c02a811b0c1612c4303901b01c2139427880d903e20adc2bb8155002a400c2e1846d042507c6343860b0c0e13c406c80e1096201bc1cb8c670dfa0af43db87b3095a160c3528c590cc65904a81401582de1a1c08d860b02a2181c27880d901c2032c25881550b8600542bf415580de0dac9d882bb0eee10dc3528e4f0b0a197a08dc1f1023601540ff86d502a205bc34390c10c0e0e5c06580e109e21c0cb9f834101b222bc22182e90dfa14fc9b78155134907c602a811b03fe084c1a3820104121b541c38151084a1a1c11f8885115646bc7078a931c16609407c901b047e22ac8d78a913336290454982710382101cbcf8cc3133e0c140f886210c3e2a345f1411b82a205bc02a84250d0e046c5d78bc5068e42c42e48466823705440b78055084a1a1c08d82c3072e4b942e4c6872182032c070973f088227121cbcd651192530a161c16f02a2046c0908055084a1a1c5d49a4f173e22745388a6f14f626fc67e891b232643046b280cb01c25cfc633844127620b0c25f966925ca6a94683841a823701542128687055e0e5c97285c3106e2a4c4d4860b019641dc08d439780aa05442128687218235949d8811a855f2e9c8078e8d1731054647c815082ab33f4967415182de0154212868702a2084c1c386d503fe05543628703055e0804305860701c25cfc63384711d960ba426990170dde1ecc25687b7101a160c1cb9768855f01540a881ff02de0e1c36a8687084a084c0aa86c50e060abc02a8687209e3b2c3f486ef202e110c4578347084a430442580cb01b20af43d9880d2b3a6562157c1ff0e06110c1a386872182181c065909906f618cc98b89a482ab0d1c1048271047e060444288ab235e383c5498a91153226a4520891b23960abc2e187031f6e110cbb48ab323aa474c0aa815b1e8a2f8a157c209047e46bc5498a2b0302181c2b084e5164a07020a8c16f0d0e0154157860b0c0e03840a8973f18ce1b14765847105d2134c80b86ef0f6e12b42c185f70d4a1b5cb7e866289a7426494987b682a31a1c30580cb00aa10940a892e50b9205bc343815120060154157860709ca182c065842509a614046ae93cb1bca55bc34980370bee61b431644d3a5ca109415b846f06110546343816f055e181c272860b0242015421288b70ac2054444e8a6f19fa133c4568c3d0d26134cab795892d5212249238bb889a7154c31484d72b95133e3528712855f1a1c0b782af099e158402a8687209e4b9422084252182032c4e29312899f0abc0b7812100aa109444e8a6f14f631b448d8719175e2f141a384cf20062f64c1284431b6227140c384d3128e2142267c687099e5cfc2208fd713891c6602a8425113a29bc6368cfd14e20abc0b781210d0e1b14801908f1bca235c349871323e21a745da800717911c4e84d865e8d8b1a1c83286c48d97693cd0f468f8af2182c33bd27701b10abe0b78687055e54ac02a84250ac2170c6ae868a8ac3181c6ce85010e32530a157c055084a1a1c44e8a7114de35b467e82af08cf42f42bb42af80aa1094343868b2182181c06584e521320adc32f86932cc230f444488ab09123034429870482df23e41578055084a1a1c0b78213070e1b540fd820903fe158410090c101664164456846708d21c0c2218c571bca3f243498c59039d119e02a901b0c0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bac526882f05f6462c97287af0cf205c233bc01500262ea45d1889d14de33f45388d251ada002c5d78ab1175a1ca43659a4f023a5b5c2aa80371aa6029405a87ad173a0bec49389330dba4954575412781b21822005c01500262ebc5d18bad00161f3c341889d0cd229c45378d25148233f445f81910cee41540939a71174d19de00a801314de33f453b8a5d14e234945588bad0cd65b5cd52856b8aaa241438c453dadae3e84754432f80261a0c3e7889d14e2349445f819114de33f47b6866b065e12ce5759aa50aaa24ca197c89d14ee34cc52e8a711ada0b74197870d10de0a24155c53d2129002e00a801317522ebc5d18ab1175a22745388a6f1ada349452096d7055609e4cd68ba720260ebc844890b1b865b4c0c88aeb0a9211d400581ed03d626742b586470f390aae00a8013113a29dc6998a711a4a35b45378baf17462ac45d686771c6e22fc82a82ab0e761b6475242ab802a06445d6905516fe5b5c67e8ba9156219ac00d890515d625e42598b9d0c6a2e7c01b8a0f1082003c17d826d093618bc27b82cb05562e9a259c92119fa0e643948531359a2e7c8f8848b09663e8c31c801e8cef00545d68ba3113a29bc5d487bb075e1f1441a87770ced1df62fa87611cb91dde0098cfd17522ebc39485550ee62e7431a8b9f006e283c00782fb2432249c2418b9a8ee720d437a87678bea1d844f6473b83221c1cb6982dd15ed1c7e00984070dfe267238dc0133099117622e821d223d1c660098aef0fe2288c87447118026287a385c3dd03f51bfe00a83490ecd1bae22e821d2ef11366009882d2dfd117e009817f1e2e117c78f86a51a5202f426c46e98026117c694818f13891b4e33186c582d63c7c05e46b98d4a17d4356c6d72d62198a347c013173210942fa8613175e1a943859a4f1e3e235c7cf880d092e1f0497241bf802a084c36a820504e20e1c7ad403387ee09940df8169289e203401946879f662ed233bc49501ba32220cac3f7032918ce32f86318b021e7a313c6a518b1188600a801318260ebc62d4013802a004a30fc8b1104e159c6bc96390f29051e37a81470ed2148435c997a8bef24dc58d893c8bd70c7c9af8e4c8b931adc0b844d98cd2198a0a3c43b0c62108488381110b02051a0b8c4d90cc605c400745a78cbe198c03195c88b0b2efc5d48c19068e3dea093cde3024e482a2bfda9b0c1515de01b8c5922551586be3879684932414497884f15de25c41d282490441156e0ae86548aa706048ec823e8aa33ed475189da8a873c54598453f843a114c714450f90ae3252284ca33039d13f61ad83f11e6113d641a932c89bb1b743e482190e0d136e6da8bb88963009401080231d122ac2256c3871d2112661b1884688e30d242218ab71b5d11be5f79771247111b61e281511eee4f9c08481be88d30f4c5e244678ad2102a1ebc6a51f710efe1b1938d09361baa03cc3dd07b607ec03c82768777054403c8f7687371a94314439783ba0c42094c4c3025212fa174c32b23a6115417443938dea1da4132839286870f741a183db072e07ea174c49905d102de5818aef016e27746234397820609da1c1c3db043629c453b89eb1a660964cf44085913a29c46b98d6d12661a0494e8b35010a4752194c521284e4c9c62c431b86964a72142c28523ed08ee483823a863309e40e94305a38a003a178c6ab001d0ba63be886c859324f41648f9e85a7302c3c5894d245609940d142c99e92584a161d42b283a073427e42c195fa1fc20e2c1c5105d0aee0188936854b1d74c7b8802836b0d2422581b485371bbc42287b31bfa0a9486b875d22322a149b283d701ba1cea14cc75d2249099e1a582d2847b22d40ac97c2844b143c2b2895e83f311fc86c41f1a3a62f8a042c4550109069e01783c5084a0f6c14b8e5682df1f446e541558b0220fa0a0c8ab163e209c3ca411b842a2c6a087c579002202f64128171107502ce1fb8b4c80ab1d8c12f8752807307e4303401591da23e400a8687017a430450786070072312c992810d09ae003c06e80d904ce5a2c18d8055216221a4a49822d0415015600a80bd0072043434386071896135c06e8a0f264a003c86080d904ce0efc1e2968b09363ee40d380cb00aa02cc0f893cb05920a640a040b39ac6068c2a99894807302f486080cb0d0e181c00a8a0f0732015482c9331016642c480b8501052a037436b8da30d264c9c35682fb02360554296961b03ce043c0e786d5041207fc0fd8703030208fc01c94d707ba110c1cd8f292539043e0a8816f021e2eba0b7c151279659fa0aac6ed04da1e8c13e83bf0776189c424411b893663e2059c0bd21820054507933100aa02cc34386070196046c0aa9321047a13c400782b70d2605bc065814102a222b414c8e53022601a414d8224856f150c314429b8a4210ec37c98391bb50a664fa862d0d26089644e8cff2b05055602a8015017a43045079331023602cc343860701960a5436b8693264e05540b7c6d503fe07ec38188ad07ba0d2422184831a460dea0aac05509ca05044568151113622746b88a6f101a33f4c6995830632322427b80dc82a30facb94411ba18241643438607141e0d8c08d8ea5052a136c94986d700d64c9c71f8e531d3e126c8e297e30dfd04fe1068ef082070fdc08140bd8d0e005405e823d00aa430430384f10236) (ReplayFast.packedGroup 6 0x22fa120c763028a17d4120900304ea1a4c35586a730c6003c3dd93ed075d09d633986ac848319cccd685c2836f002c054814304f2017c339873f108206dc44e8a7114de33f463684cb002a004c3948bf903e609047698bc3316a1b741e68926836f00540a28275334d00e6cd687630bea676c339873f1082208c0b9803880bf00540098add17ae57941a484431e9a39c47a48d53036e5c4438d84bf06063de44ca833500b6017c8e5902f059d090600a801317f20df40f9c763241e482441186f721ae1daa0a1c015002602a400581431826303c0f9801518260ebc3dd8b8b0ce60bc44988bcc828700540058143185609045c841438152050a29ec6790b91050e0a1862709971a941ff4163802a058a1ffc6730e2504d609a88808287002c0a183ff14e512de8d190a087ff004c33987bb075e1f6c3ec86f5106a0bc424a905532524b9469492a50dd2008457b4143802a19cc0058b952bc22fe40a194290af50b2e44882ca82870054009889d14de33f4636800b02c629c433987bb05e24a2c0a1837d978662d41a38d512be65cc20a1c0150f7622745388d6d02c657841b1814306f90bc641a8431092a486433e82f10f3d0df600a95e1113a29c46b68be923e635cc56e928b184a1c243e384e50c12032c1be834d1bdd050e00a814309ca1c2436c928b106a1d9a0a1c7610bea676c0b586090092050c2cb80d884eb1d8c8068c590a4227d41ff87170d6d041e2c087b8815b00a457b40a9801602b40548c150026303c083832907c62f7c3108d250c7609d45b881931771041e6078bef0d2e22740098a7114de349467e8621335a329a054c015002602b400580a9185a077c71a88748153227408380ad001629c45378d5f1a4a04c467e80a90026386c78b8ad517a6115c7a18b4f0aaa54843dd87d908f6122cb549219120a3cec577826506c60fdc2d983c3001e0454ceb40a99a4a02a426583e38ec6674441a8f33096e208ca129327249502a609889d91ae634946b684b10cb602a41f199ad09970ebc7a143e3865e18d4343432f9f662eca054c0130ec6386c78b8cfd0bea676c62d8729075e1f64cd6892f121e294c4ad80a90d2e1a1a054c01311aa45b46f299772fce01ec41785f9015217042ad4107815a227400a8c2b14de0cbc5fc80150ec6041a197c015140e33f42fc8697247247c4406847b2bca62d41b1826524120f0c282995e820f0ca45f4832f0d26041cae7432f8026005444e8a6f19fa1d8c6b88d5111b220345e1847b2412483c4118a0f08565092194c7630bea676c21d853d06510abe806857f13e902b600a800b015a304c60a82af14e50bee02d8217065a3e941c084c5069a07744a380d2855f00546078c13075e20d437a87bb17162b2444e893114e2357c5e68d2501361ecc3d8867f169e3ecc334847b17720d8c3be92c921f102b600580ad055d0b2e272909307c50abe00a8c33172e090644e8a71030734946b68d73143902b600580ad0482060a12bc5550c5e2d0c2458f408483004c0f9c89d1e0629c20c1c015015a002c6158b952bc215ec33086d911224a2c27283e3106a032c0b198a732f902b600580ad00261f643ed889d14e229bc53d8d5f1ada34946b989d9026233f448d8f17096224bc4828aeb133625944aa8457169e15547d9847b09162bbc2d9869b1ae217040c18b8117062cf41b181dd024243ec13e815d067e19542fc8b868307004c10d8df506f22b2c4498654815b00540058add18562e54af0889d02c629c453b8a7b081e35b46b989d91a66246c05680af002a0b840c198b4815b004c02e859b0b3a16443848e89111e1b8436f91a10ca625640568906830700545ca87bb059a1f2417092050482309423d824310fa1bd441a922b19720b2a057c015002622745378cfd0aaa29ec48d8a7113b235cc6b68add03e6095c22a92491bea0de438480af0306061c449834b0ba612fc32884cb09161a6c8044257802a004c2aa8add193e2bac5a19aa30c5d07ce00a8add005219c20b5c761230500a60c781910701002e00a8013175a2ac45d18baf00162e64197827903e621743e78683113a19a45388a6f1a4a33f445f825709123544157905511ae1a4c37a880d0cbe198c0b885790b0205ac0b9809b005201ba12bc0130d061f3c44e8a711a4a22fc0c88a6f19fa4aac53b8a5d1eda19ac2b580130d0619ac44e8a6f19fa4aac6368a7714ba29c44ec8d6d0f9e0b7416c890b1bba219c44788910dbe125c38c893713ba2bf44bb856d33ee0e941d488d31f0907ce197827900162ebc0f99a4f04ad05162fa8763008e05142ae84fb0f85095e00a801317522e645d18ab1175a22745388a6f014a35b46928cfd18da5b5c6a888d71aa61a4c40682fb1c6e397c94786691736198c0b587772da6152438341f3865e09e40058ba3002a004cd278b99175e2ac45d68729113a29c45378d2519fa31b4b6b86cb1aa2235c00d869312f218b407492b3074e0c340f982568a7b27d40888840865f00540098baf17462ac45d68b7f113a29c453b8d2514ba19dc3e78683065e22fc0c8853c8cef00540098ba3113a29bc67e8a711a4a35b40058b99175e2ac45d68ba90cee693cb6b8d5111ae354c0528693101a0bec71b88bf0cd24154331816b0e761dde36c90131e3e026a17dc013101a31b467e87290f760ebc3e287d90dea)) (q (ReplayFast.packedGroup 6 0x326c5378cfd23822dfc5388d6d207e2ac4769892902fe116c0528f1f1a5211ecd2786690cda0d8c05e810f228e01ba055c01301522ebc0019757174a227453b8c9b14de33f48e08b2916fe29c46b6903f14f6246c52e8ab1013e1e2c20790552cd6120c38d80a51b55027e0548003013e0ebca6a889d230229c4556865b171d027e00983af00062ebc5d28ba716fe4c7444e949b1ae2027c5388a6f0496091c6b68d25148233f49688a6d1e1232f474884111d3902a600a80130006307436d8c332bc22e545d68add113a15ec5388a7714de29ec6b68d731a66326c67e891b19e613648e080a9015630ac9808d8b1a02361469e8d71099206f44d680848157004c00a878b183a2e54af08cf30b361b6c8e084d90f762eb442e80ab17ae02bc769855517f219cc35280bd0cc502be4888a4b0fbe114c1968311241a0bec09682888157005456e80ab1f96327a054c015002630746b68cf30b361b6c61991c109b22b74aa58acf184a35c446b909d1fe61ef40de85fd015e24f2015c5f917dd000e00a802b1826000c01780a92a2206ec44e8013002a304ca8888450dea23cc017872914e229bc692813118da22fc5e687bb258a03f416b921921ae07d488c82d308f6090c5dc9889074906ee009801511e6303c6098b8b113a24c45388a7b179a349448d88bf28de1eec23d81ada43207d2054c02b000600bc44e81f314e100ae0098003005e02a4a42802a82df099472b83f70bb503f63b4842109460b92015c015015222745388d6d1ae612c45378c6d14ee34cc42e8003005e06b401580fd108a05bc0db8d1505ae4afc074926b0f3106de00a953082df005400988450dea028c3b4828321ba0b945fc8bc308f617e41a38d1a81fb005413c8a6f18da29c44df8d731ada028c394928b184a1c1c7368215012a224c2fc86010bfe2c6c5fc80371a2a0a0c0748be902de24ac07e8bd7008a2f0c59c90ff17c503f600980150d5e028c5a8844b1b66106c5bd847b266e1eb204ac013002a03f4612402b802a00bc3dd951b1bfa1bd442287b3005602540db81bb21ae0b5c68a92bf17ae03a45a48bc28377005437a91192c6a090c13281f514c22f0a0dbc0150ed20a0c86e8dad0a36147c30a874d048616d20d6c01510ba00bc5ca95e11cde309437a884502c667a412191190e9a068c28d851f06d6677c0d640a98152000c009802f014622745388d6d1a4a35cc09884b10cb623cc6108bd3108a0b5c22b8c5b17ea49243dd85f92432276c35983472fed03f65388a6f13b648b41a3846a815302a400140ab889633aa054c01511e630aa001c0150026002c05480031866521460a4003802602ac0dd80030ce603f4005889d14e2349409881b68157004c07e80ab015107ce69286208377002c054800301fa050c564885d31460054009885d2a36227471b914114e2165469290a7214254820dbcbcd0e7e06dc3dd8c5a81fb000c07e85310c6a005433984cf17f103fe86b922a81fb004c00a80ff000619cc054889d14de33f45388a41137e35cc6b6800b17d2189c5fc8d4b03761e2cd528ed30102264407e81df802a004c5eb95e508e106ee00a8c1310ba309430d8ccb241503fe00a80030ce602a4609889d14e235b442e800b172a55f4737873f184a06dc3dd8015172a304c2bd82cb1fb5000e00980a9001622747b68a7114de349467e80031e2e429c03b80ff159212ca07fc0130152000c055d485001501de00987d50cd638da001c015002602ac44e8a6f18da33f40058be9000618d45fc8077091235447e3973080ef00545fc8bc30326573a001c015002602ac5f48c130152217444e8a6f19fa29dc6998a5d14e235cc6b68d5f1eda002c3948b952bc2488409083330b9a6a942aa807733d2013c49b87d1091225dc0018258815702a400580ab0ed206ec0a180ff0dea6a54a888ac90152002c5f7889d00261a5c5388a6f1a4a33f478b90a7117e352c1f0831681ff050c42e8c0d3146077c07f8b7102062ee20efc769181a18e45f78c590a42674421d86932c3640dc78541bb802a02ac3b480a9113a29bc67e81bb184a1bd40ef9a9517f1077e00a923923e2203486e98b4837700546f192110d2642ba055c0130152002c44e8f6d14e229bc53d8d2519fa246c0558f17214e050cacc80712a2206bc3359aa53079050e00994848157005400980a9113a29bc67e8a771a6629c46b98f6d0a62002c3948add18262e54af09aa50666155449b828912662bbc4918977003e3a9c57e868111260d1c1c140a9802a004c0558ae1182a30b461980a9001619cc44e8a711ada3494098865b1c362f6461382f103be1eec5cb88bf096e38da055c0a9028602ac6078015182654440dd8bdf0ec618d431d8bef16e215c411741bb80720902055c0ab002a004c615800b08ae02a4339889d14e2349409888bf2a422f4c3dd873f036f10c4a6440fd8e7e1082055c143015206dc3b1800b0ce60b3c39f88410072051405586f505e20f8c78f8161060102ae1d784cb00260bfc1fd83470242115c62d8e99234e2a1c54080ab1c1633f400984891aa2235c6a981bb0c3203f20a2c6730e7e210426781f2807319cc39f88410ec605142fa82750d4e003c131833b284e00e411c82a30a8e515a167c76320aa090416799ad106a400c1ff86930d561a9cc318821001d0b3e00983af1c6a) (ReplayFast.packedGroup 6 0x1dc78b892b121e24144b4951118b621840388bef0bf258a4133919706f21544279938b066606bc3f0407180260054001805f1816304c0578c0f113a29ec48d8ba314e234948538ac90052028c03b8f17120a316ca88886102622f345378c6d1ae6345435793670c5203a45dc98890a0a0ea48888cf9049a13ca014c0150026017c6098ba30006302c0578c0f113a29c40988bcd1a4a429c53d891b14de33f46b98ac9182a5e2400288d5181a1a4c0389aa51e8619a43ea812d02362bdc0b886630b022c4c01481732b32083437e825a815f23cc00a80130006017c6058ba318263054057810f2ee2535460683af0c422a245408a4519fa1e542378ef50abe19cc3f7410f821e339208dc6730cbd043e00a878b00be02bc5f78c13182a21740018c0b1746227402dc0131a4a19fc7a1859d14de29ec67e891b23f63b4cd538aef126628144b187dd00b60c4431c81dc815f0054009805f1826544460a800318162e8c5648613015e5dc4a6a8c0d075e18845448a811516291467e891b0f2a6a9c77a871b0b7e24dc49e85690c96099c4ce40af99ca005402f8c13174604c45e68d250cfe30547a1859d0cd235cc3c5951110ba2b2422f8fc305be3f5c1c040ab802622746b88e3714e2190cab440a7802a57948fb81de80f719d43f2810e80bf004c001805f014600bc03d80af113a29c46b68d251ae635ac0538f1702ba05d470d801b18b625e43ec892b143a04a45fa9367233a046c08e40a7802a004c001805f005e01ec057889d14e235b46b58a6f18da29dc64d8d33137e1b6c0518c2b014e02ac3578d150c5203a428294eb1b1666acd3e881908f60734b988bc326ce6394aad8bd70b5e079c57993928157004c00a8279113a29c46b68d73185617346b58a7b123629dc64d8a5d0db6028c5fc85f92726276c04a89eb17ae0d141a38bc3093e058c35981f71df668a495187312c4a06a428982e90155058e24f954d2371029e00a8c2b0db600bc5ca95e10af6058ccf496372a36090c12684e51786127c1b18e57014e0f0c13e81090c1268a436488e682eb35b40988d6b02ba2f4a08ec0130b0a1f3c1b940af91e6017a04fc013150501ee00a8013183a23cc057405f802a000c04f827900be01ec981889d14e235b46b5811d02ba02b4616415d80261b6c44e8a711a4a386c6b687cf0d060dcc6a788bf2da608540c8852f214102bea428c1880f70054009805f013e000c03d86db113a29c46b68d251ae635ac05480af175e04c443a8c5b0cfe2f643ec866902ba1b1457b873f0cc63c4441d86a7178a05d4007415d802622745388d2518b61f640988bd908ae1b6c6b680a91ae609e478b801b125625e40948bfb233a085458d89db068e0dd45e28871141e0da40a1c83b02e904a6009889d14ee326c53886db0bf227ac4ed834704ce144476399ab04a902be42e8279015b004c44e8a6f19fa29dc64d84d914e25b2c36d8d6d1a4a02a453d891b015a06c424680a524da04a2056c0130db6470426c87110102116c4cd970d1a5101ee02f8003183e33940098003174a115c5668d250262370c70d8f43230a2f3c60b87bb0fb219a403d8af70e7e1b14087817f031e20ec33187af00de1ff43538897228e26145dd407b80062e9442e80131a4a386c5668f430fb23c5c487895b0036294c49589051ae6115c9248dc3026227646b6889d233a29bc53d8d5f042a33f448d874f16361c6c24589db1f7a0d34133869b002622746b88a6f00f633f40ae83170aca1952054c0130fb622fc16e8706810b004c44e8a6f19fa29dc64d8a71010a1144a6f40858026349422786db23825b2c4948afb23fd017e00a80130006307436d8c33175a2b7404f8279113a29dc5378c9b19fa13648e080a900be30ac9808d011b0a35c40de84890636021202fc0150f1622745378cfd14ee326c5388d731ada2eb456e885d015a02bc5fc81430ce61a94369805e8287004c00a878b0db6470426c89bf1ae62eb456e8555126e020458d899113b6077c1a3834d178605346e080bd17d102be00986db113a29bc67e8a771936470426c8ed3015502b600a86db15ba0d2c10a921d0d820de46698709031a19ba055c013113a29bc6368a77193629c436d85fd1d8e05341a38cf113b502a600a8013183a30cc44e8a6f19fa29dc64d8a7115ba552c6128acf1ae2235c2828693037a2c1c4ee80a90c522fe2054c013238224dc4bb8a412472093c2fe409f815602a444e8a711ada34946b9809f143a2e5a04fc013015202ac001889d14e2349470d8d6d1ad629bc67e8a77193635cc04f80af023a185c26c96cb1722086c8c2812d015904760a18c18815f004c001889d14e2349470d8d6d1ad629ec48d8a6f19fa29dc64d8131015e04740c18b8308be115c38d8710823b004c36d91c109b221740c180131a4a386c5c38ed3230a24a44998f7d162502be5c6820f230902ae00a809f0152000c9818ab1175e5d5c5d28b7f113a29c453b8a6f1ada5b2c64d8cfd207e2ca40558b9b015e2e7c08e84cb025b004c44e8a6f19fa17c4575845b29bd04760098baf113a29dc64d8a6f19fa47045948b7f14e235b481f8c6d14ba2ac43c580bd1732693c08e95f11aa20294347869d1b5502f600a8363141e4c8441d800f238a126c162843710b62c4479c8197045e160cc3c40af80262e6c5d7889d14ee))) (q (q (ReplayFast.packedGroup 6 0xce0018271040a07040ff86d506c2217441b8703012202f410099ad030208fc20384312ef2196c5438a89150208544e78a91135229144eb871b006607ec9c580390d2e17e48f892390d76209c2338140807300e40a240bd86c600dc24c8a0f07a20cfc007842b24b209f2048c0030daa07fc0e0820504e2073c36d80bd040202441098387068e19645a785fb1c16381cb768caa8123000c36a8271040a07040ff836110ba20dc06a80bd0402073c36d8703050a1a5c2fc80c9012209dc10d82b90f5e313c3ec83350cda00a4495861112922a4c54c89a91c0e0f3448d8df52dda0d3406985cf15dd032638186d5040a19a49b086a908021f9c15f8a8715022034415882d0f6a0f3467e89d70abe0d3425982d28123000c1008271040a07040ff836110ba20dc38180d5050a1a5c1b181cf0db60efc064809107f503262189863150e11ec51587391b8a1c12048c5f5050a0d8c3dd85150122127438e87390c1213c427d858324ee05b406445158ef617d43dd883b0cfa221c19e8598877f000c1388205038207fc1b0885d106e1c0c06a8285039e1b6c1a5820302861eec78f84310dd605fc2b08a8682870fdc1b18143093a04240f08f8b288a1adc0e5809b10ee1b5a0a1c83b028619f400785150f620efc84c92ee8a2b1bec28a43bfb14e1e421a5c5f50ef6011c09d85e91ed25d4219ac6a90f262a1c540834b069a26a492d89d70ed60e02182c6fb0b050a16339828481ab000c0e7820506c207fc0e08271030208fc21480d50dd65de432d8cbb013a08544e78a35152216f441242858e7e1b141e78304817b000c0e78271040a07040ff86d506c2217441b8703066a0a1413b82b9030202f4752885b29210a1613882050382217441b87030736073c1df81fb0ba2060411f84290dd65de432d8f291976027410a8a910ace0a122e8ca0f1076050c993955b001e18a42e88cc4873719cc352839b1f72197c35c8062866b1b54102827104260e1c0df834704a638e43fe86591e260944058821d107e17fc58d890113320cd48d989cf1a4a047421987d915d520fe3398eb0906f0d240988483139e2a4421691b306223c4c38d8f790606086c10e8f7c87c33ffc1f0482f8d3a10b2412ce9d1de9158651592550e0e1c14495821509ce2c6c13383cc8027004c2b0455180261542238c01308e1094e00982528763004c1d847fb80261fea1bbc01306ed01d60098074816f004c05b414b8026052a219c0131e2d005600a8432807f005401f4821802a615a405c01524d5011600a804481ab005406a409d802a027206fc01301bd013e009804e8c47004c31140078026001a404c01332850fe600983f8900b004c6a54739802a1ce22b7c0150add200e00a98409003005450647f1802646da20ec01508391fbe0098c928fd3004c8444417802a105a3efc01327891f260098e368f8f004c7df47c5802a2b3a3e1c0131a011f0600999108f7b004c95047b7802647021b9c01306e51ebe0098dec8f4700549bb479d80266a9a3ccc0152d5d1e5e00a93008f2b00549e047938026367a3c1c0131da51df60099aa48eef0054b92476b802631ca3b3c01332950ae600982b88e9f0054c3b4731802656b238bc01534f91c4e00a98b48da7004c7da4405802a1012200c01508011b060098d288d77004c8b646b7802a4b22356c0150d750e7e009839e8d4f0054940468f802a64ca343c01332b11a0600a94ea8cef0054c774671802a4a2a337c0151945195600a96368b6f00542db465380264212328c0151e71193e00998728c97004cc1845ab802a16aa317c0132add189e00a8de08c430054c05461b8026383a30cc0151b2d185e00a98488c2b0054c0045fd802640522edc0132fcd174e009936c8b9b004cbb545c380265cca2e0c01526f116fe00a97428b6b004c65340a5802602921d0c015074116be00995868b3700549e8459580265b322c8c0152a950cde00a83368643004c1904585802a562a2bfc0150c3515ee00a951a863b005418e4313802a0c4a2b8c0131ae115ae00a95408acb0054afa455b802658fa297c0132a41148600a95e4899700546a444c9802a55fa25bc01325c112ce0098b1e8963004c942449780262b9223bc0151d7d11ce0098b1688df004c8f1446b8026469a22fc013092d06c600981b088a3004c853444b8026442a21dc013224110c60098c5a884300548ac441f80263a5a20dc0131aa5106600990048823004c56343ff802a2b0a1f0c01313250f36009899e8787004c44a43a5802626721c1c01313b50df60098de486eb004c77543698026354219dc01515b90c6e00988d48623004c46b4137802a04da180c0130ca10bfe009879c85f7004c32742f18026194a174c0130ca90b96009841a85bb005461242d380262362167c0151785081600a8204859700545d642a3802a2dea12dc0151855096600a8c1c84ab0054619424f802a2fa2125c01517f10906009841e841f004c20c41f38026330a0efc01508e506ee00a8476831f0054404418d802a202a0c1c015182505d600a880082e3004c45e415d80261e5a094c0130f29047600988be821f004c46240af802a2e52038c01517ad017e0098ef529ae2a4489d951480531f6c6df4003802a004c001805f1592304c5d18c0b015e303c44e8a7114ee29ec6928d731936246c85380290146) (ReplayFast.packedGroup 6 0x107c0a187bb1e860ddcc318a87146a122c246844b253a3622093c6db09060d2409880c70a2e28d434986a10d3e19cc08d814d213216040f3812680f300040a880011eee01e401f8b9f084a5304094c13b0ef617a4344834a80f30f7c000403f8002109401f820503fe1b541b0807907ba02441eb81fa807f000421283bb07be00fa070c25d35050006479800081a7028c12582dd04b217e43718094818b146479240bd801a0bea053c8412805016e3768d8318920fdc7668f3a806714848f8824a800302f4019800128a6016c062804d04660fec05390b90eae1bb4420928d03c604ac0378eed222a1b44d4540c580660004a2990b900b61bb4299868903e102f6019800100b602f4060d45307f502f63ab94530dda104c3938fe10cae58cc2f780d903c25112053d4530eae013420988690e4e3bb42d4405b806600043ab86ed33a2016c358862d0386044405381fd1131029e3ab86ed1fc2050499a405b9cfa1d5c1f28a2d1082674437680c1018a4ff4305862d0d8e4452000c05b0066029c000820503fe1b541b080910dde073c13882051d4a084c05e8eb104ee1a1434485328123073c1388205047e060421486e308622a245408a4519fa193c25d81290aaa3bd48fb83070ad2190c49b826713e500e63718a7114de34945208cfd1d5604a43218ef48003016c00080e1036e4c4ca9583c107f6048444e845714e229bc53d8d251ae633f448d84330cfe10c439a85550f3a17c43358963072e2baa000c03300021ac401c8255175e115c44e86c114e219a46b987a5012100e600080a70066283c01c82cb174a693c44e8a6f19fa47dc7a08ba7101a1bbc3f1867d314e08ba01cc001141e00e456682592b9a35845a740398002283c019805b0e02217401c80d3113a29c45378d5f1a4a35cc67e843308ae19fc218879d0e6a19a43358f051f66182c7e18b810196085c1c040398002283c0708033007204d40d2824e84371eec3e440018066000412a8baf08ae22743608a710cd235cc3cd80918c16032c3564001814e000444e8a7719362e94019822d2ee62e9cd2c8570800300cc0008acd04b2115c44e86c11abe19a45a7879b2b99000604880a700b600cc15c8fab015e034c53b8a6f193633f41b1821b045a164416e831108f6000215cc89d14de33f45388d731a4a357c11684570cfe1e7439a86691e0a2d3c3cd9588845b1f8c41d822d0cfa08be9fe940d0d9e606a116c6ef1076629a10dcfb90d921e6a048c0e1006602441278039034b18ec1514091812200cc0d28135826a18ec55e8d61065d04d622b8aa916ce04d475841a58f361a143448533085e5242048c03300731dbc0df80390d0a1a2427c8090826b19a436040a780b600cc053820504e207fc36a8703069204c422689cf1522077c2418f490aaa39c468f8f13288e12f48e48429019608340c383271ef22bac3f193fd05f219ac1538fc0814f016c09a825505960964038889d14e229bc6b989bf19fa124487b80a70aaa3dfa09ac1350cd2415436041418d12332209ac0e1026a4c4c0a081b682db18d4127414182723a2a09ac05b00661c0442e814115622ebc1658ba51736120c44e8e0514e229bc53d80a50cd6349467e891b026a4a3a0a0c14104aa04e45ec414180b6050419d825900e214841a4889d14e229bc4df8cfd0b5608f487b84911e9219340ad8551126d050682a805b0066182c065879b25ca400c1bd8653134a26bc67e89bd06fa19143208d8707862f3c55c8573176103860e8803280b7050402d803301c20feca29803281c342e433984130c163f84d4580e112cd050602d80330dda1d5c0a086a50f1a08bc33991070cc50506cb19989045d023e6928a4102e204a4334808e827717d409d413585c247dc7e14063810e2e0a02dc03303a2016c10286d5039e080c1b0814100c604d4100823f030210a4371811d0f522a1a0a0c20503fe09c433987030692120c7eb8d1e80b700cc0e8805b17d6018ca94405b806607440a08063113a29dc64d813502da016c5d28b9f173a4c747158ba682db0964127824b0b2238ac16e405b826a0744031867307f6074444e870110ba6a2c3798869045a5ad4121805a828b2fc46e68bf280b729dc64d8a710782373402d8bf2826b19cc39f86ef0fc620ec24a8a1080c719cc0e8860b0d4a06940a2865f02da21a40318eed026a18aa0d2c67307361a942d3414180660744380885d034a227498981b702821e2c10d427d8c6a092a10dca7102622f3c02d8bc883e30fec0dfc41303366a2a0d2c6730066182c35280cb0f4a4b94801814502da066c0d28ba516fe56dc5cc41a58626415497289c483371dbc3bf416d8256066c99a41458ce6405c35293850c1505065388a770262326c5e78bc7179259d47158bd081ab410c575866b02e1034e38983a0817b093471c409b86c63a9479a86f1085e1e143b840918ede04ac299877f034900e649a8ae7305d00ce4798137000608141b086d503fe0704138885d106e1c0c04887290066084c1c381bf068e38e43fe8b4f1e2628ac7058215097200e40c0823f080e1c1432d8c3b139e13340f8403984e208143fe80cb0dea20d4c5393fc806702440018271040a07040ff86d506c2217441b870306c600cc13b82b90f76060437a88350f62629c04d877321324d8430480cb0d6e37d423d89a9169d)) (q (ReplayFast.packedGroup 6 0x2ba03bc0010042096c10e801704b24e5453b8c9b003a0b3c1a380a314e21b4c520833b084a000c03b844308a61154038863f0f2a0b7404a8ef90c02158c48087650b6d01de00e842500420b3c12c821d002e0d1c000939514de31b46bb8a7719360cec00189c51a86032c677824f00ee1e5434080951df202c46e04077803a109401082cf04b2087400b8347272a29bc6368d77014629c436989bf1ae60cec001878b0c7e01c4405847708e212e412887148043087400b801d004201f45dd40218172087400b8457003a1094001870101464e5403b86c114e229dc53d866d1a4a35cc52e8c9b123611442188021120a24ac0c5896501660334369837901ba0ccc2a584c5035e4e2c0ee40dd89e619ea066c891068e099cbd7872e8167007421280b30006087400b845701724e545388d731a4a10c43dd81b3004229ec48d86c1014601dc228818b25e629dc64d8a5d0cda1c0431f8899177a1b643468d3d0cf502e610e8017000200745df807d868e01f2059c01d25ca087400b807d88ae1094013c6c120fe2a3a00ec21d002e02e40668027003a0f141ed827707ba07ec03e849f06c6058c1de81f7021268a203ec0b9043a005c00e83dd03f60f6c13b80270f16028c06682010bf2073c0008209040a0d841388703069204c40928a590382172c101807d150e2a041e689bd13ae1b94373823d01664ac40f881c316a2156c18082f113221a544fd856c81671c0c0008209040a0d8440d88191f12102c4c5815b0ab60c84166847b26c202ca03ec0b9043a005c00e83dd03f6033410082050e06073c05183db04ee000410485f9069204940e085cb004e1bbc218867f0f7619a480b9a8b0166037412e822911c623849ef820b0f62140415e97872ea201ba00ec01d004f087405180b9019a08042fc81cf002e000411f86ff008a0c7437180d0803b087405180b9019a08042fc81cf00020824102836104e2005c00e849f06c600540e086db0f9e1d9c35a85cd06e609dc54389b3146a058c1e6911f08ba07dc1a6880d0bc1007610e80a30172033410085f9039e0004104820506c209c400b8703069204c44e78a09146a07e403e81fb003a009c09c8a8713520f341bd86e70ff62c0c7d4921a827302e40668201039e0004104820506c209c410e801701461144218867f08661f540c5890515d658a457789010a261b9c397407d817208140008209039e033410e80a3040217e43818017069204940e086ef06c204c44e781f914b2077c3c5827100fa2a1c54089a9079a26f466b86e50dce08f409c92b103e207f43dd87ed22c237ac9b081e32e0a09dcd45817d039202ca0f8c66b0cda2bac5a881f08273081440c8f890816262c0ad8feb2c3d01f609080b9040a000410481cf019a087405182010bf2005c1a48125038204c451a89cf06c209c422884310cfe10cc3ea818b0cd224145759629351625944c4847503ce2d44480855b1382270c4d483cd1346335c03e84f2824b1b6c87580d1874a2a02066c0b9043a005c06683db07ba09dc09281fa819b02e40e78001041208141b0821d002e028c9b386af0e063ee40fd813901ea08fc20e831d07aa1b8c40782ad151203340688a450ebd04e63578d15022a6394255409594ee326c12c821d002e00043ca86810cee1cb404a407d80fa0ccc3f040b9843a005c1ef80030146005405c813900e2092c9ca8443069217e453880d3070635cc3779a7b2236083439284ff02d904e605c821d002e0f7c0018015045a04e410e801708ae0f7c00180a3272a01dc3608a7114ee29ec3368d251ae604c404f8c9b1236114439a8bc9031624acb148267151e032c67788428173087400b83df0006005400080b904b201c49ca84430692271453b80cb19361abc314860d0a0a13e434080dd1b4504e609c8bce817308b410e801708ae0f7c001801500024e543608a710cd2349404f901b25e61abc68a87bb141e02e42179a29040d08b610e801707be000c0b4c01502d1062e7f2886103162412059c0b3351508760008136842f1abc507955a83fb08140ff8703089a0d2438081cf00020b8c6c78a87150208341e689bd0e421c9437384ff03a609e447f822102b625ac0f8c9890ab5070e3ea85e50ba506fe349808e837318dc0fd419b82722f220b4c00102722f4a0a6c2cd043a4d841bf92dd0e19050e249882e82832fd431a8be482770a5436b41358d4a000433985770c15045e0e1811682533db403b8e50824f09345388a6f03720e0c63688190e8e0ea2064c6390495024631d824e80471f5c43382d90239008601080231a622ad203ec5f900fa1a640ab856d05d101e639f83cf001d00fe3508493085900566e8804480030004212803f0e52005403c81ff0a520f6c1ee880d106a20f44208277052e07ec0c086d5289e127497f870280f3000400a8425007e0f141ef846d1eee0544017889706ce0d8c3b18265335a05a40c9832317363184c3d880d25fe553c3dd8e67075d00fe479800100f207fc38580790daa07fc102800107b60d8413b803f0192024433981be81931dbc3f186ef0e4e066cd488720807f01e40ff800107b609dc01f82010daa09c41028425038204a410180c9047e222c32d8a34819301e40e7803f0402000421281ff07b609dc09482030a1a070436d820506c21b541cc81270e060a142fc86970192) (q (ReplayFast.packedGroup 6 0x80414c8dc91d82014c0fd40278042005ca29800300861b542ac875d002a345401b805133a2003c11c804b13920442010c00303fe00541098347002e010c36a80a300020824102836103821f3c3b386b508d609dc5438a811516032c4d48e0b1236444410a80210e06009c10085f90e3e0f3437a884501fa1ddc36f851d11ce11eccef84bd304a16cc1958744804f000c010870303fe0004104820503821d9c13b801500861b5400b8d1505061abc01b82d727ee18a4085873d0e9208e495c40218006010c36a80a3040a000410481c10f9e0054109946502b607fc35a8a8713522a2c48d8db1036a0d840fc8a81137a08f423e853f1c1628ac1a3846b0ece005c394836d12ca25d40ee8f2b02460e8a00ac00300861b540138015000608141b08703000208240ff8131139e07e452c8027002e010c36a80a304e2514c1018021005e03d411f831d150e2a044d489bd19ae08f4106805b04ee037c1998ea90892204c26285e515de06d4482405ba8a61bb43ae826500ce3e52017c027002e514c001820506c2000410481ff0262273c0fc8a5900861b54394878b108a0a6cbbf87bb04ee0ccc2378ea9035e16ec59840278006000410481ff040a070435a8a81137a2a1c00b87290ece0a5c13b87cf00861b540518271004e08042fc871f08961bd4422911921ba435c22e83ff0f72162c32882a702de1c0c1a4961f027a0f32013c00300861b54010d2bf002d002e00180170dda1d746c1880d00161c0c02d80c08017000c0ff87a10409000e00b80010006002c2128f7702a2040c3ac400b8006005c000802f00162ebc5d482cb113a29dc5378a7b14ba33f448d877d00422dfc199807d011a009c5cf8783100a24b44b48dd1349e18e4052990e804f000c0008ba900422dfc199802f175e22745378cfd0efa29ec48d82cb1562184c03b9a4f014a4c3c20d82d3098606c4013408d800600bc5d7800117520b2c29c966b20aa234ca3740778002227453b8a5d000600845bf807d002e00bc0058baf17520b2c55880771ba22bb45cd407d8002000c5d4802f05964cbc8078dea80ef005c1eb8134804300040018ba9005e2ebc44e8a6f19fa005c00586ed05962ac40108077349e2e643658f4105a62cbc406900f0d262e6c99487f302364d843184077800600bc5d780172efe203473f966a8043005c0018001005e002c3ae8ba9175e22745378cfd0efa29ec48d82cb1562184c0109a4f1e820294987841b05a62034c78854d104650940d48027825224f2010c003005e2ebc00b977f011a2034b35400380420f7c001801728a6093c13e809500ee0f7c0018021002e01f412a8027014502560108077059e0d1c1ef800104b6000c00b889d14f6246c5378c6d14e226fc6b987010e5201c44058477088645cc6d79315041d01f600b802100ee0b3c1ef800104b6000c44e8a6f18da33f446884891bf60c448d78243101a0b7427b9471336e132203bc3df0042000c00b9453049e09f400b8043257e0952029c243351624fcc3d915726c100860298020804f18fc6dc852509f2452c2d18606804300841ef92e508ae009a029c3df0006005c22b8e7d068a0dac36089c509f219a4849402180fa005c1ef800328a6008402980152a55014e03b802107be000c00b945300fa066c0298a710c6a3eac1fd8cc117d5014e1ef8003002e514c22b8d250262027c9798bd90f760a6c5e8402187be000c00b94530042014c03e800102810236bbf8c491d9a4d0203ec3df0006010c03b8ce500023494098843125e601f400a8dd12ae901f600b8bd917a22c340af948280ef010c1ef8003000205a4616405388ae0f7c44e86c114e229bc53d866d1a4a35cc67e891b08a21cd438d877d0251010e00088d1026d008600b83df000639fc0518457000222743608a711abe35cc098809f0e6a2f4c5ec87d50fae1efc5a795e319122bdc1a286e8803b028c09b4017843a005c00e802104260d1c0e78001041209c41028425014601dc10085f900fa07040468a87151226a470589f11c0e0f3452e9111078e35dc8d886d90dca1b9c10680950406143431b804300a624dc3a2896f161e2ce4110872b2561010e101820d0382073c10482050f761f543eb87250162033c272897132d2178c49280430a81025636c91b1068e35dc138820509fe1c8c39287750f7609dc2378b0f103224da046c021043a005c00e8205000208240e78213068e028c03b82010bf201f40e0836104e2109422884310cfe10cc3dd80f50faa1bbc4958aeb12de0234101850d012a1b94373890701f202c471489a518da281c58586950c4902c6106822106321c8204ac3cd0bfa27440c5408d804208740518205002e000433f801d0412073c1098347040217e403e9463038101f636d80d10d6901de10e8017003a00841098347039e0004104820506c209c421280a300ee01f4207863f01ea08fc20e84310dc6203c54383cd06ea381c046860106623be489d87fb131901f610e8017003a008410982050e0604c44d98fb11b8d01de10e8017003a00841098347039e0004104820506c209c421280a30382345436d87cf0d6a03a45438a891c16381c88f83cd14ba609410a86010bfe5b74481884e804300742128003043a005c051800100420cec12c825b059e4e541a380770496034c2fc863534f61bbc093824f22d6) (ReplayFast.packedGroup 6 0x19b46928d331936246c947910303a22df45f58041017200fc7e189050b7a10d4577403f865a0b7c1444039800e00e401f8bcf177600040e88be10c6a18ec5b9913f171a0fe444e403f8072400c03e800700ae014c00087011aea227401f8a77156a2ab46998d2080af00e45d880572cea3a345e84057800200e45d88ab9200601f400386ef0fc635d4a4b806317062f1c53795b716b23fdc67e889111260d441a9839f105a15546e0403980fa001c01c8bcf000243bc5c692171c0a2fc4334879a8073000402b807d000e43bc01c8053913a120c5388a6f14f6014c6928cfd12364a3c69a90f723ee050c24882e10b3a60fa01cc07d157259d45e88063170629dc01c8c9b0f9a1f2ca47812c80af001c3c5885d00fa1c0444e8a7114de349467e90f70aaa1e744888a4b018202cc947805700b21f72060c0010fc61bbca4b8bc7220657b205cc4811b4d01f6000800705fa19cc912807d07f502ce241803e816348940d240958dde01da017c001325a46d4046802f03a50236280806d0dde1fac1a08085800256e4392823503a500be00084ff203600bc677407d8d4a005c33990170c1618a4426852c80ef3a14000402f9d0219a410d4007800e00bc0388255113a29bc67e8f491ce200cc349859100a30004339811b0b02631c305402f805e305444e8a711ada2f647028a6f18da19a4003805080cf0d5c480405b800200842fa83410dfa4ccc8a788730b7d01460008c1f0db62fec31a863917d62df459580e32e3a182409f9286805f00bc6058bcd159257a401fc7c3113a38145388a6f14f6014c6928cfd12364a3c8fb82e10b3a3f0a017c007005e2b345e7961917e222747028a7114de014c6928cfd089e4a3c8f887d915ed00be44e8a6f19fa1b6c53b8c9b0f6e2ca45388d6d1a4a02a46b58a7b123600bc0428051007e1c44029c4830149014622384830e360b22017c001113a29bc67e86db14ee326c5388d6d1a4a02a46b5800717921e0c388845b0d8219a491295708043218c000400ba1420472003c00b000e09640388255030602bc01082cf0aca581a010c0af00e2005400b80010546096436d8255067664b444e8a7114ee29bc64d8cfd09b21edc0a1893700423d247388693101a1644314862d1e3e1414399824716360e0c1ab8adb098e044c04886fd1fce0d02010ca6f19fa29dc64d825504b21e5c6c59a570635001e005889d14de31b4017971d005e002c44e8a711ada35ac5378c6d19fa29dc64d89bf1a4a184c801837d004201440038bbb2dea111c3228edc80430004343880d06fa1a4cc9686130ce6489430384e500a6008408d83cb2132672c43195b3100208ac16d405388362f3c5c18bcd17622da45948b5901de0b22017c001001622745388d6d1ad63494c968a0f002a005c0178c1f17b230545cb8b7d004e1b6c81f8c2d1c0a4a3c05d86690cda19ac3dd883b0c16181c49584e519e6084458d838306ae2c5426380890c762fac1a084fb26420af42c187b4805f005c005889d14e235b46b58a7b123629bc67e8d2500a2111c0178e0480a329c46b68d6b14de33f453b8c9b179e2e0c5e696cb165240fc09640178ce6005c305400b8016096412a81830db601c419d8613113a29c453b8a6f193633f463684910f6e0144167834f1642485422f838304a217da028c0010306227453b8c9b0db629bc67e87b700e2124453d891b325a010c13c966f088214840dd871b0f8612f4166913680870004118822726c22292013c6830f9e19a40cc40078286021487b8bb92c620d3c2479215000e1b4c075400b8016009c0018279113a29c45378d6d1a4a26fc6b58043183e305436d80a9088e34d4334866d0cd6181c27287090a920d543ef81eb0c920902021ca7b123629bc67e8a711a4a111c69a802fa51e120c25e84bf0cda19ac170890508e5002e13c800a804f09e400580010ce6181c27292250d4a22745388a6f14f635b467e891b004e307c59b92d10f9e046c61686b92131009e30984471e921c6c7388483097a171c181893c80430ebca6a95ef0e0a53bc2f340178d4a283ca818662802b00042f59762801720845e78ab917b22f3442e80ac80070dbc000c001002e1ca4001820503fe0d841048015078a10941ed83dd04ee07ec0c982010042069c79d86d508f60f4400581c10f9e1ad4c318a810d2e33f43398311079e2212010c0030e06000400b800303fe00541a1802101460f6c13b842507ba07ec0c98205041233040e087cf06921ad454389a914560d840a68a81137a08042fc8729052e09c41e6844b0e3e1b6436f88452232435c1ff87b90b160a9c5a8961e8043000c0ff820502622a4400a83db04ee109400b83dd03f6064c1008729052e00041a186d50906031c73891f10d26203444280ff02350056013801700421bb4380800303fe0054109834700861b540518001041208141b0827128a6080c01782010bf2014413b833300a610c4235846f150e2a2454589a91c160f3452e891b22223e948d881ef1d5213142dd85e5030e0922029c0170006010c36a80210dda009c0179453040a00043dd829b01e901460018021002e009c37681ff002a084c1a3820506c21d7415287bb31ee11acc25960c805f1abc70e95ca804f005c01080030e0607fc1028131139e00041048015042611f47ce82770eba26cc3769453004e))))) (q (q (q (ReplayFast.packedGroup 6 0x349494740e9800246ac30381670d0a138a028c0e9000e21140288065113a29c469285c30cd21bd43bb860681d3014409b40678cda19ac575806703e1014603280511d163814334807d07f5014600388f310ba01443c58729025e400c1f1889d14e229bc53d8d25137e33f4636891b01d22b845ec8c15172e2f1494784470fb6006c1a78f6f1322083c8e98245056103a6343837d0836155434981c50c5a0c3418180e907561a9c25e412f80ca001c096c001106a1bd401b992d141e3c7c3c485272c16059a094ccfb3371048e00086f5235638ec3d9828b26ca13da028c0510039035e161800080ab00047c08e4d04d635ec06b90e280a3000444e8a6f18da33f400380a3024604243398051244a1a4c1be8736807b000441a80551e3e1f9c07286790c1e3914c6984d7200e00f202ac001024620d437a87b10f66125486b9a0700aa00f404482632452401a091c001106a1bd40848b1d051613dcd2585810ec64d9462f4065800e514c03241118002028c3ad86ed108a11e476d932b0e96401c28f851b071101960888123075e01942cf889d00c61f245388ec50cd235b413441118002048c0328063088245ec09183af113a29c4692928f0222001c1419572824700040918111000e211437a806501fa167c44e8a711a4a26fc2e1866900420064d038129023a110416d89c704561ecc3dc85a5031904a63dd92d711761f3c3d9959b177e0a9c1a7820e82470424003411b825e051a08ac00107e20e4a088c065026d042eceb87cf0969042671d800081fb00043b486f5108a36b4411851b051501964798064814f000437697fc80cb000405385f5000e1d84a2999db340e019407580fd08420424024828f02d613ec54d818e8213000408182f505ee2d72081c00126c216e403740fd8002001c053806501d6514c1d785f50ec2676cd03900301fa0a3c274889881ff672c00040fd800217d43b099db340e03f4443884103c2040c07f86690f9103fe00080210dae08ac34980ff16b9040e00081e126c216e436b806f0d26072cb8280ff88820474c318a871abe14da07ec00101c617d43b099db340e5e049fe40ef800217d43b099db340e19ccc968021244a181c1a0822b051e09d427d82db24de1aac1779ac881d700042fa876133b6681c075877912a60bbc17682da81d70004c968f1e80cb000400385f50ec2676cd039453014e400c1ce832901ba0ebc06f80eb10be03bc406806526c208c419e888705d64e2415999b50111019600085f50ec2676cd0380210df2097c02a8d670c0e672c2a3806481df1a1c9a240eb95223494947957281bf00042fa876133b6681c1ce867304ea182cc9680210d560acc021834104be2104105833d05d61b3206ec0010bea1d84ced9a0701ba008404493612f024e243bc40dd80021bd4d03825f044e359c10582bd3395029e00380278002021c1ad85f50ec2009c024816b22a214ac04593610c0a5e049c488990e86221a045c00106b617d43b080210df209ac51699f90e3a1b5cade8d46810f000413283f102a5015e00085f50ec2676c1ad86f521ea029c13580210112155c9b08f1f2f021de2013c00128a60d6c3b0819501c60fcc2cb8aaa800f009c02b82a3000e032201fc51116062b6cb7c4007804e015c1518091004e015c151803f00e2096400380010d5e56cc68a91c70c5203a4c9685050a320d040368087103e33bc27f869101124fcc740829307660bac21f408783065d3c36d8a7714de326c636872f16923bec7a782ce80af009c02b824b02da0004013825901160164043889d2ec645ec538820d099635b432a84e50f1d015e01f800700ae034e00086af01c6345462092250c524ff426b8685340e285c016839d2712074c77640578002001c357802700ae56cc043c001073a0c4a017c6690fd1009e01f8007004e021c44e8a711a4a00bc1fd80cf80023454c96940d00da660c0608f530cd21c7420b40c1b5720002017c001004e44fc01f889d14e23494912802f0181033600082352eba031c2cd8750818319a47a940b38002345408a8607325a0a5420b4087804e00fc27f889d14e2349480d80010cd24d847f18f52804f00fc003889d14e229bc6928c6d0b8619a4013859f00fa03043e790eb007e2f3c85e866e804f009c003803f113a29c469285c30cd201f40438a711a4a0fec26a928e810f2da431d8bc6804f001c051803f113a29c469285c30cda19ac3348d6d14de31b453b8c9b14ba14c401081e7004e167c04380c121d602ca060cbd3190e42cc5df4087800213ac2e14027807e22745388d250b8619a401081e70a62001c051866d0cd635b453b8c9b14ba01f404380b30182032c01390eb1815009e44e8a711ada18e40138bee819743ac5b840c780020fc418a40c18d5e345408a86070c164cc415b40b3800635ac5e78bcd25ae1b6cb6e8d4f01521f042a4408797a64a3c26a99d680fb48940004063913a349c29740599362000202bc5b10001014e1a78f6f074e03bc55d403f91e6001a01cc001179a02845e840078072096412a8521000e1f0c12d4007800200e412a8007007e000488182a303a2024201fc2cf062635d42c88e8d05b900e609b800100fa001c01c8c1f17b200fc5e29003069e56dc5cb913f16fa0744b91403f8002111c570885d0e0243bc5cb80871c0a29c453b8a7b0cd6) (ReplayFast.packedGroup 6 0x9f2094c0010132043c011889d14de33f453b8c9b04aa001c09481650e2647c418882d30496203434980b5325a16147ac81aa81330004087809901de286444e8a711a4a001c071922500020d7433493610fd2118c9c49781057e4ccccf285d502ce1384b8a402d805a000204cc001021e05a40af80e300022864003835d113a29c4692860b0cd24d8434486850fd2118c15f843733ca026421e8e4f2e2a05dc2c14169800e0596000976322f60bcc2328102802300041ae801082bf04a400340118d8a0042094c00101c6489430686790cea13c40379237045605cc2a2410f8002001c1ae839c81c317cc36b407980020d74b7986c50f0e004600880790af24312065c001044e075a012c12915a9001e0008007078a043cb42811f004a08d4bae97b10b3606840dd82ef01c201563a88000804b0004003810f023e5a141e2816902be0d6c02a8025009604141fd863b325a13540b280b316d22ddc065804306164d84889838f2e96099405840258002000c003810f023e5a141e2816902be03ac02a8279014614c4281815101620c5409e95730216675c36d886300860d043349581059a170c24b8089150e2a245408025098e28ac43d89d707d62db42fc84b70fbe0d5c87383b082d3043c00383eb05450546000835b238e3d3c5a6940f0d860ef2087c001000e0544000810f000e2864bb1917b0f4601f2087c00101c60e7408793fd0c161834d03913322d1043e00080f9000e03f41d780e327fa182c30691690cd21394220810f150e28ac1e995ee82bf23cc02a4151878a148a0a6c3e91721051e01183e91479015602a813682870fac3a7413580025d8c8bd87a30c0d0406080985107da28f207cc2870001037e30b83d90e9d0216000975d0d22140443f808480ab001c02a80df200611a450c811f01fa1d8c000839d01c64894d0393fd0c1a19a48b484d7088268545844055800e0f1406f805501f201ce000835b0ec6021c132942b283a541496181cd303201cc99d405580020d6c06f8007078a044cb428fa7063e5414764810d1a560152089c001010e50aca0e80332a0a43c2080c0af07da0a8a06fc00701be400c00080fd08d2047c50c839d227e038cd03922527fa1834334916909ca1104899891d082a3c8cbb840fd87a60b3a06fc00701be03e6b4280ef8002038c8bd976305e64ff206fc00106b6001c06f83eb073a0a8a075c3eb16e1037e000800706b60e740588001000e0f1403890ef06b60e741fd84b5027a029c021877b0bea0d04334838f0b360cf4220829d110e5774121880d1c9502c61f58b72814b00041ad839d0149029e000835b073a0fec052c13d10c60d04021825d067a0a72038c00106b60e74507992d00860e3c0dd833d053a097413f402387d202ba00bcb9707da2df2003c0170046092c0b6807128a6001a011c0710046005c00380b1049e000437683f50ade345401b86af0f5a21a427c8a17006a08dc15a92e880e3005c038824f04fa005c03880a7113a29c46b6800700460004127863b054615bc07192250d5e139484c93fd006a15fc9c48dfc80e3008c00b8183014e096c44e8a7100e2001c05282cf069e028c058824b0bf20e0c33886df14de1f7c53d891b18da0cec31c80fd015e202c5a4946f066603ec07c84450476130a058c0070506008a053c8f300450296052824f04fa0004127815f1f020692052c003000201840c188d10e5214c428180af113a29dc53d8a5d12360a0c479825b0c4e0ccc75480a5097a1104000824b0c7245ec15140a58b76120423f89111662280c88792468047008c09b403380020fc4132941d032613dc02582610225008e00b8007006602941278023014e005c003827d000242e43ab83e51cfa68342c38f91340d029e01980070eae029c85c806f0cf204d2052c00728a600ce000801700e20954052889d14de33f47a48693000e02c401986290a4e46ac0b340b1802e093c00080170ce602c2052c0a5002e09542908071000e009c167834f016a092c28b867101bb037407540b580021d842fa99db340e067c19480b527b6108a052c007004e019606f80ee802f38d40528143028e005c03281710cd204040a6412382a20002080c001244a033a052c0030002050c00381470146005c37680650f76018421c80512b7e048cabb847d069e22742238e05014a29c45378a7b1a4a26fc636891b2082083c1728b491ede192408091d3074a2bac4c482d482a7000427e84391ce644fc30a85ad09f2012c0379a070d7e0bdc3c0415181c60d7cd45414da51e3a2a09cc1390001051e09b8143800e005c09fd0b90eae029c07f413db25a000209cd13f07e904d6000922507e904c69e1820e825f00047f19a9682471f543e58c2080a337f442287b302464d9486b911880471d5c0539023200e13d200bc051075e005c44e8a711a4a1f24334928f217a0c2200bc8f300a20ebc00b8063113a1f240c88a7114ee29bc6b68d2514ba33f4cdc856b1d8a5b144088de30c32008c43286431f41005e00b8051075e22743e48a7114de19b46b68d2519fa66e408e8ec5251e2f6412b845901a9005e0328017007300041fd802d8ce6489200bc00100a20ebc003802d113a1f245388669244a005c352828f025e00d401c402d80020194003876333a219cc91286a50c0e09d42f9802c825f01441d7889d14e2)) (q (ReplayFast.packedGroup 6 0x51b4056404f875e00740038215009e0f14076811f07d62db431a806b020903b600e8007009a047a04bc0ad028d01e600e84a680d74d84052404f800e0ebc10a818f01fe01ac027806b075e1eec3348341054a181c84c9276809f1b0422093fd00860774003818f02de0a82026c18f0292032c752885b0df60b0c1de829d0ffd008e03c8006803f063c10a807b0d8a06d4037971b0a79007600e8099000d0076026801d04b6043c057801f01fa227453d891b06760b3c0c18a6f14e2276453b8a5d012e189c75485bb024233f41998d5f1ada2034027824b01da001c05185f9004600fca378441031234cc0c782b5041a19841448593055500fe05188d1101a11ec242848711ce2cc449b86930dba199c1d24023803a007c02680fd113a357c5388d6d14de33f453d891b021e02bc04b825b14ee29747548627101a16ec027824b18da326c0c182cf06760934669802308223624108848706a600fa076c2550e261df43c1818901da130a027c01d009a096c199818301fa048400386130282013c35788e708f6677c011803704b1008e53692d10b26008a027c2550e261df40274141859e028c12a87130efa0da426181b11279025e00e810f015e013400f80fd113a29ec48d8a6f18da29dc64d8a7103060b3c12d833b000e1eec2bd87d10fa6008c23d8713090a121c0d682590db6093404b8e131b12092c40c85110576104204bc6db0e2e384a011c01d009a096c199833b000e103ca3781890375007e14b801d0306025c11e801f021e083433880231bb9025e14b804d0af6007e0038129003a063c071823d049e062c0c3802d00b209540878023034e025c44e8801038629bc4068aaf04950076077801d000e063c1358a190f9219a403e401d800e0264003804d003e00743dd857b0246610a00ec0ef02821f3c00e801f02f601340908007031e038c1358a19113a29bc6af8cfd0d161bd40a3814d2472203499493fc829b2e1c5da877d06661224027414797de1a5c2da41418f76007400f817b009a001c0c78bf504d6053444e8a6f19fa03bc5df8f8f185a048c2bd81278dda0912091c18f0dea211433e82b6818720643e04059831e04a4022849f077a08acd14935303ee58cc8e280c3032e05da00fc10f003e001c0718059052e28643e486690246182428081b480b3038c087801f009a001c0c780ef05b22864334889d0c1229c453b84e51a4a34cc08e8441056a08343308c0f181656645dc91791715009624487c2803f009400f817b009a01640e981270f7e5b1c1338868824f05ec0268140804b0a5400fc7bb009a001c0c7857b021e051c00f81291cae127c1de822b345219f48df86fb2c65007e0a388d1005a043c0bd804d0242286444e8a7114ee29bc53d8d6d1a66326c636891b004a0b6c3e787d72b322fbc5dc8c0b171617e431a8df3049a049c00f828106a224844b6819a85b735b40128d250af61e2c6078b9118322efc5fa83710fb61f6400d84110db6093452987330b8a1444418803106060c3c0c4892a828f00b4087804d0af61eec0bd8007031e1a3cc218697028e2274071857114de203467e867d0b5e04a40d341c9831e09aa0bdc007013205ea00ec04d003905ee0268007031e038c135802d0c1618349fe86690d0a062c11381ef049e271c16c857b0446081c26981c9080613c43d987b502f6160a16cca190f9100be071860b056600ba16bc6750cf207bc0b6806e809b23cc02640018b120002001c0030f550b5600183b085a717b40004035806a0002165ce8100010b26285800085430a8400042c39066000215ec78100010ae6254800080c3000c030417982f200020b3c16700010a2e1458000856f2b8c00042b596ba0002159d12900010ac66ba80008187030c000417b82f60002152cb2d00010a76c63800085371c3c00042999e62000214bd10300010a5689f800085273f8c000428785660002142d1ab000109fe8b4800084fb108c00042758a060002099c133000109ae1ce800084d3000c1ac426788f20002131c95300010986348800084bb1af4000424fa2f60002124d2070001091e46d8000848b3984000424189be0002044c089000108f6bb180008477681c0004239ab72000211bcf37000108d621c800084670fd4000423190aa0002117c0030a9108b6bae8000845752c40004229af020002113d3890001088e2a2800084435ffc000421fae7a000210ec5c100010286050800084375e0c0004215ade60002105d6fb0001081e7ba800083ff58bc00041fdab0200020f7d2370001078e16d800083c3503c00041dfa91200020eec38f0001075ea0e80008397310400041c5a85600020e1ce4d000106ee0018460836b49cc00041b3a4ea00020d7c003128906ae58e8000834f2aac00041a59c8200020d0ce7300010396072800081c7038c000419f86b600020cdc00304450666001821e832b0e540004193872200020c7c35d0001062e2318000830f1194000417d871a00020b7c38b000105b611b800082d308d4000415f844e00020a4c3f1000104a61f98000821b0ff4000404d800e013404cc00101c631044348501298d00463c38010809b000404c8183021e008c44e8a6f19fa29c46b68255000e038c094804d049e043438983110c16203462093fd0d0a139491b9293041a629c3388708821b00041f98149021a) (q (ReplayFast.packedGroup 6 0xfac12a8591113a15c453b86930d2e326c1258e950f8900260018259000a19c416e8183003a0a8c003840f014609542c883eb1d1a22742b8949b14e229dc5378d6d1482326c67e84d90f8a1edc8fb81bd160e0204268898b13ba25e489d8ff30c450016003818f1912000c479801d054609641f5889d14de33f400280af0192007415183eb04aa060c01d82cf0e260da41268b590d265aec763400591e6001412a8007042a4d84004824b036e1a5c2ed80208013001c10a936111e609542e887130c0e04f41888f1f101a19f400f4003800e063c001800900f601fc1d78045003a047c3e48669014f0004305407f8146063c37a8123108a0adc4018f650492128c332407b91e6002200bc6f5031e057c12f972e801304dc00e807f07f601fc00483af003a005cb4287c900f619ac44e8a711a4a04740c884411ada66e45378cfd0cd2000c003818f0c0e139479f809703c6083422c870d15d6095c60640978c160a1c09e8037003a001c507878913fa003c0f285271ff2220424d81670e62351a03fc07b00120ebc00e80172d0a22745388d25023a11045378cfd1ada1f2433480490006001c0c7816b055e14ac272808b1e7e078c0a3820d0cc101ee00483af003a005cb42889d14e2349408e84410f9219a40018007031e018c14780010325018e03b8285050e1bdc0b98364802f00241d78003003a005c02595fd00471d8cce8813d02ce010c12f882310f20a7a00bc01d000e063c043811f2a321f2453886691a4a008408e815f04be1be422081952d6a03941a04009800e063c6448002800b001c011804e80070014001801d000e063c0048017075e53540228f6300c622742208a7114ee35b452e81e3041a1c1c1924079831e0a82015c18f1132182c37d829c802f000c0048005003a5a1444e8a7114ee35b46928a5d1ad6005c0158b711716302c607863b018637aa015c007031e226436c8104802f001c00e818f0216226426a86fb0dfa3454147821a801323cc002c00300120ebca6a802b000a005c03187c9113a06445388a7714de35b46928a4114ba326c67e8d6b01521c14b69890515d611d403d95d90b2a18bc03c858d091a122c65e8719184101ee5cb8c1f185a247c6134017803a040400b407980fe095c60b402b80560024a6a83af00060074b428105015501360df8ef480570024a6a83af00060074b4281050ce612d4012c6b9099d002609b8007003a000c024804d00120a3c012866900f201ec3f282308013001c0268003009e0074b42889d14e235b44ec8049031e00243e486c10f76110403c807b26c20afc2ea84ef087a1b6437d86fd0586097441c814f017e08343da860d0abe13941788709005501e600e83fa80130e64003804d0006013c00e9685113a01e45388d6d1ad6002203fc5550e2101ee2fa80210cfa21cc2ec40098cda19ac3348d251ada0074003840f07f612d429880210db6079c054892b13c62c6c1c181af001213b496887090f76083433e807f10f9013e0c7807b0d8a06d411b89c7054101360038003031e04f478f803b04e60094334860b0c0e007c37e887d058e46240be99e48077419c1644025800600741479685000e063c3e486c10f7611041618f0733ca271c0f1401f854a008403782bf09a5000e00f80a30006013c13c801d000e0094a6a8045023e54643e48a7114de35b46928a41096a19b43358707015208bc0f681eb074a17e432382ff17e5009600f8003009e00740038025096a007408f81050db6129a012c18f0292032c03b849f02c61bec1de81f7007668a200fc003009e09e400e8025009a007c3a786390d1d0136a6a801d023e54643e48a7114ee29bc6b68d25193633f46b5811d03220134b6980a90e0e08bc0f481ed074a1cec2fc814517f5013660580fd1829007e00180070292082c00f4025826e000c0278279003a21740118025023e54643e48a7114de19ac3368d6d1a4a33f403c8d6b023a025c22c8c1517f62f1449586db0bf225bc5358382804b001c10a80030292007e9b080a68007013c001801f003a001c022811f0f9219a435788f30c16143c9b5401f800e063c44c801d009a1bec08f829d206e1f22001c04f003a007c00194d502860414002cc0f181630540028c0c8007007c00e8007009a185c06f8003181e302c0128c148007001c027801d003e013406f87c90cd222745388d25023a06446b68d6b04f202c433580028163349408e84410cd2001c3098279031e1724076971b058a1b64b1087b902f21974319401f809e007400f94d501fe02ac058811f020902c60a480b08157535400e8c15181a53bc07580aa81630074003818f020a0a4418580b1014228d45488dcd1fa247da082c7c9113a19a431e40ffa9aa184c0278279003a0e6ca8c811f14e229bc3e48d6d19fa35ac0768c0b166e03f626d8c0c81db349408e81911ada1c1c05496d3045e243c30181ed0705007e0278279003a001c026801f2a32047c5388a6f0f9235b46928cfd0cd619b408e80ed1816305487b85550f3a579a076c7c90cda19ac3348003a17a000a027c01d009e2174085804f0f9e302c42e83af003a001c02680ed0c2e037c0129842809f0ebc00e804f11e6675c076c007003a063c26a8899015b1bec14e93fd1a2a01ae8838222809f0ebc00e804f1832303cc2199d715aa007413c8007009a) (ReplayFast.packedGroup 6 0x629c15f8207049e01c201dc0030402063c36a821504d64d840fd801f24722a4c7058e072546080c01080cb02be21f4109811f070e090c8e6401f80f2007cb6b880d105620b4027803b02e1013e03c808d0cda19ac01d8905009d007e00182010d2e2a0467e85db003d013e001807903f6080434b8aef062e12340ec80f1152e618c4a083fb0882053ca52802080771eec33e801f80420fea005c0790006023401480150402103c0e781c10db61b5401681fb001609dc0278c4f0f5e0f9c11f8181085200ec3498ef5003e2a4c7948a2b0e7602aa01dc079000619cc2148181047e073c36d808f0cc628d4b58888b2632080a00fcef500be2a4c4c88e0719b20202005c00300f2023400a82010052063c0e781c10db61b540028673047e0604214801f070e12b41f7988f1522163c69296d70015007e00180790292029410192a3014228d200ac0790006070436a81cf00b609dc3d78c4f00a60054014818f027a00ec1098083101a10a47ac801f04fa022437d98a68077000c03c808d081e073c0e086db0daa00ec11f8181085202fc336866b01622bac34e898900bd02fe0018079047e070436a81cf0fd202ac54386931c0e593a058c079011a19b4335890515d62bbc4c4869b00bd016e0018079011a014c00a8029039e070436d86d500b6084c1c380b1047e060421491f707de623c5498a910cda191c1e68d2510120d4cb6b85628163085400f405b827a010c0a48a0f04164b2c0d981e526c24c9c070401fa6c204f43038f1f00de168493b801e80a701e400186130052073c0e086db0daa1a940028053047e0604214848d0916023c51a8a911dea1edc49e40158052016c0018277031e070436a81cf005a038c03e801527fa1a14109818b044e07bc04189c7101a10a46ca85d500e31ed4727830480b707240144053800601e40e786a5000a08fc0c0842923ee023c5484029800601e404681cf03821b6c36a87030906014c13b8c4f0f5e01c40fd80290402016c34b91f125da4bac5498a990fb219b470385d7120a5bb4577405b800600a4029807100921c0c056867301620f3c2fa914f027a3c7c441805a8053000c03881cf00a609dc38180290159019e03c9695251d00a60018079011a07ec1f381c10daa1ebc3c587030906111c36d802500ce10149758d350f7a20ac349869d150e2a2c0ed862915de28ac703891b0052141425e870704f61cca033c08d00f20f9c3d78c4f0906111c36d86690cda19ac3038aeb125613942f88a9315222a5c54c8a2b137e246c67980b90422344458d822500cd01c600180530e06070436a812101de01e400181cf04ee1ebc241844704260edc1e480831366382c41589bf13a2438476e405380f2000c38180ad0daa02bc05f8053040217e434b92eb081219a40a480a507f5014e001808d00f202fc38180ad015e07ec3c586d50906111c0e781c10db604f478f80710426103408f80c30406094c02987ef0d3a1a6c57780290cda076c3de4053800602340e781c104261b5438184830db60df4204841f152618042ff8e0b00a5030e001808d00f2103410986d50e06120c22385f50ef60d04166833d110e203420286870c362a4412889bf0da6019a038c14900e102fe0018703015a02bc33980b103560082058c3fb004b19cc01240af81c609ac03e93fd04761834899827e815b000c03c86d5030210a497f40ab800601e436a823f08524bda046c00304e101e60018204803b19a414280208023063cb8d81a51aaa198a003c0e504c204ac11c4003803a000c11980070022000c00e818f00f2011444c808d04c20af2046c003000e062c04b40798022000c00e8007031e1bbc479809101520af4072808d00de05b403c40a9831e127c77982b6812306d40c3808c810b063c04b818b02da06541308a0f012201b499085872d4e0314213401180220f14001801d000e063c04282992d0902160548011078a000c00e80072d0a047c0b48133045a06cc072808481530044001801d000e01ecb424011800600741198011026d015633a85750cbd004602a8011113a29dc64d8003003a001c03d80a9051e024405595a3113a29bc67e8003000e192c349869726c21fe2055cbf12eea4aea054c00300aa074415c405580060074003805500f60a3c0488097827a5032048c06d02da06ca03dc1690ede0b4c3fa812b01ca07ba02ac003000e04f43cd812b281a1a140b681ef0c0a0b2a01bcdd1051e09cc11080368023007400182b1000e0044147827304421f8c01bc24701ca01540b6940c80233744003400985ae183a002c0110316063c36283ad0021000e001801d0546001c00283eb113a29c46b6807b001201fc2bf84e50192028c14180e8801301ec001800504b6007415183eb113a29bc67e8a7714ba095401b82dd0af61e648d780090c4d01ee00280030306001c12c813700f600dc2bd80450c4101ee0018183000a04dc12c825b003a0a8c1f5889d14ee326c52e8a71148235b4003840f04f200dc16e857b0f2a0114be08c7b03e6334c167825122765d6c0cc40378006001409b801d05460324003801d031e22649b380ac800b23cc00e8003054603240018255003a0a8c1f5889d000a29bc67e8037016a024201bc037000e6b3450780971082003c9b0826d09360ce2004c47b038a1c4a002c005001223cc00e80030546)))) (q (q (ReplayFast.packedGroup 6 0x10ec17c8015151100b603c800b000600040e087cf000e084c0e7802b047e203cbea8277066e007c0c7850f04d61abc68a936b220e088c9fe402b8016000c00f818f039e070436d8007042600ac100802d04ee0edc199824d005e08340f181b50316061c342834100fa06e4101402f80f2002c3e787071afe0a02016c02b015e0fec00f818f027a0d04021818b054100ae0018001066e007c0c7800700562c440d58d1526c20a7450b806a803f000400180790016023419b80a303821f3c0038213039e1c0c20690eb088e11f4a328125150e2a2454085cd1456381c52e89bd19a65b7410781eb15e5001e00080070046007c02286ef012202a200fc0790016000c00f8203000e073c016823f052e00bc10080cd221209da017c007004634542178076805b02540034029a192002a011c001026d007e00580790006007c003819f039e04cc13b83330052368c2a98a591a4a011401140298006000403c8da301e9007e000800b00f2000c0e786d5102e001c40f82fd09fe09dc00f91d11bd6080452c8607012e3494334829311860214381401f8006000403c84ff01ea0a4c13140078002000c19b8007003e0fec012c0a300b2087403e401f800201e4005800303820cdc003801f04ee1f3c357936701a61c0c0fd8447212e0f9c3f8880d08f6239a00fc00100060cdc00f8007038e067c135804b0482085c1fd4023a51e1c0a003c0010006002c03c800704ee00940fd83e700920ccc0ce8531039e070436d87cf066e008c3818045093e00a45438a89151628ac7038a5d12361c14b6e8ea9224e164c84a40298006002c03c81c10f9e04740b884410cd23bcc010402380f2002c3e790eb0046019a012c00100f2002c00183370146073c0e087cf00b21c0c8758a871456334c106823c80472a242728a5d322a1572003c00100f2000c0058337000e03e406381fb014608042fc8149039e070436d87cf033e04f40108341008619a40ff820b03fa05c425b84410e0602245438a8915160d5c1aa85cd0bae131c7038a5d2dba102a00fc4a503c100660e98267012d003627f812e801700040018208800b000c03c84070e06103406880ba8003000409f8004800323cc04680790006002c0fd81c1000a1ca436a801f004a084c08f83870052079c00082010d2e17e40798f8f15262a441fd80e71c16282c5208761232a0eac3128353048614140068753101a20d465e823e800301e4001802903ce006401283870016047c109801f0002063c36a81c1000a02d40118af504060a3c11f8181080e187c0508a91083212b41b4855511260d4c4148693081618a42b484e70a0a2c944af8a2e8053000c04680250426007c36a800b03f60014394802904021a5c2fc80f31f1e2a4c54883fb01ce382c50589d900424654312866906a60d4405e4029804a002c00280b51b9e059a012c00b004a0fec0128005003e00040c7812d004d00960018079003e00040c786d5001607040028761010e6b342fa805700920804295855d047e1a5c045866926c2181497b8229044e37a200fc0010016001400f802500ca0fea008c003070e1b540148173002100a603c8441036a618c34980550f3d009e07480a7350e226200fc109048a0a1403182870dee19d433c8173044601ba000c00300f2023436a800b03f60704381801f04ee111c24183e70002084c2068027040237244d98e0b1a4a26fc549928f2dae34d476e91f10fb2061457b4027800601e41098483088e001405a84191a4a26fc94780bb1a6a083c3dd88350cd20a9c06d40018016001401383fb000607040028027033e1c0c0968181080e019c27280010c19007e00180790e061b5400581fb000a007c2418213004608046e489b31c16349454980bb23e2037401e4023800a002c194804b0045007e0028149022601ca005c8f300f2000c00581c1000a072c01782b309ca2a1c11f818130d5002e0018079011a00b400586d503821c0c223848301de084c20683b7003e080434b85171f1e4bac97686dd0dbe1b8454887db137e07c200fc079090601f4c8f84188017000c03c80050ec600b4057826b00fa06042038345047619a4ce8814a801301e4223848102b20b92002c8f30009001e0a48150800b000c002800b0daa073c003823f08521b8c0e882030f4e002c00f807b031e025c036818b0fee05b40f781e3059618143cd4007803e002c03d87e3013200da002c00300f2007c014820100161b540e78039000a08fc0c086e3000e080c6d28a3519362a5402640078eda13fc0038008800b001400f403980061b54014800b08521bbc3f19497007100a600186d50016007c0028429047e073c03d8277013612b4a898212803f000c38180ad00f2000c36a87030906111c00581cf0dde1f8c158809504ee084c1db840d0792093430d89b3101a26fc0984015948a0a9c0ae400b800601e4046801504021b5400586970052103c0e781c10db6007c11f818108523bd45488d252dae006c4c8805e803f023400182010daa1a5c2fc840f03821b6c3c5803b04ee1ebc00f923901062a4c5488a970426381c1e689d91b4a4274b14872f2dda080c13480b702ca055c07b848d03f607644a0401f8006070410086d50d2e17e4406804f003e19a49b0818b0fce0afc11b8d95029e11ec180926323e1013e0c780e300fa4d84342818b044e) (ReplayFast.packedGroup 6 0x174c29d8496800b0024001801500f2003c008800b002e08042fc8019080e0704336866b000a004c1e683e105a2296c00e4005800600140c7801b002e007c13b826b07f500160048003002a005c10085f9000a008c0058079001e001c0088003002a0024381801b080e005c1018201003207040129097088e43ac03381fb04ee02745448a811516139c0e282a9055a29144de85d708f601d200dc0090006003c00a80790022002c00b82010bf2006420381c10036004c1e684b707c20b4452d866d0cd600760f59829045d006e0118003001201e4008800b011a003c00a80170036011410985310402006420381c106a200743f48a8715122a045158a5d13ae242cc1497c10d460b540cc896f1f51007600e8006803f008c0048003002a01e4007800b00220234335866d008a084c1a98351081e00640e08deb0666296c52c84b11456290422c87c71649006e00a800f001601e40018023000e002400b82010bf20064381909704ee09d40024017802a00240038023002e006a00cc00b00f2003c0088009004602340018015102a204c20381c10032080c00f82010bf200845438a2b14160f344858b25041a07b42738027008a084c01887451f5214d431240278012000c00a82010bf2001411e83fa8043002c008800100f200240118003002a023400c801f040217e410188151026101c0e090eb1d5a14bc381866d0cd6110422c818f008a2bac495821312661a6407d8021144e281c1d286250a0e00c2010c00300f200440e0890b041a0ad41fd401f80120054011800700371abc01a80268033002c00a801100f20024046800d0046000c0038813101a101c0e08017040217e400c8a8715122a045458a2b079a29144eb891b12160d1410681ed0036103c0228213007e0d4c014801f059a08649b0827700421da441140298046002403c800300160234022805d02fe116c01481fb023e0e12014c2b50316040a00fc0090006002c008808d00f2003c00a81c1164a17e440a8813080e158c2a787c715de5b4c34c861c80370024011800700060054008800f001601e404681c1002e00645438a2b121608345928a8b12362a2452e82010bf220544098703000a08f413a81fb04ee0f9c2eb84dd06663aa457791270b26241200cc00b0002000c004808d00f200540088023000e2054409880d038243ac756852f0e0619a4336844108b2063c022802101aa1be449981a9076a024c28f8dad0eaa4edc0f1401780460a0c00340158146008a008c009000608fa007c00900f2000400180f48013001c1598007000601e4006800b001e004413b878b0e06008c46880a30222080c00a8017042610341db8e2f13a2273c4e98e0b137e29740048ea91bd6178c2a140178006001c03c8023002a003c00b884528d2067c3818447002209dc37a8297056e07ec08c8d4708f600a404f89ce802f002c003800300f2004413b8333002a008c38192bf04260edc9b94015800e003c011811100221bd43dd806100a1003e003800100221bd4011800f002a677c00b911930f6147c0d1401780f2002c003800300020704011801104ee005423d800f093e0edc3f884410946128442280a30dea4d9413787b3046e200c3324015800e008c007818f1039003e000800b00f2000c0038023108a070400882770dea1c0c00781a30e9a43ac545891b1c5e084c95f816127b9003e03c800300160034381802311a207043e7801104ee1e2c8758447212e2a245458a5d12363aa471785df0b76084c00781fb07ce02e40fc8b30801f002c0018007108a51a40cf801104ee0ccc09493f903ea1acc007847b0a3e17742be84c12232376c0ea83b91171004600386f50022211400a875d0342153441184d7051500560008007002201fc0018703001601e400180070382004437a8077042602bc0fd90eb150e382c6e482010d5e00d444c4011800e04e400882b3000d004600187030022070436a8015002e084c20680790016023497f946525da05640ad82c10fdd005e003819f022a075c0e28265029207343a099b32a0a12bc019954f026a4cf2008c0070566000c36a801100f2000c1098703002a4bb4a328693029e201a008c0070022075c0e281cd336600cc06b4011800e000c36a8015022a0e1c00c8017000e055404481730022088c3c34019801601e400180070002045408d820104261da40e080150dea1c0c20690eb088e4bfc5438a81101a382c4de9195041e07ec1538047021a087c3dc810719021ecc0ef857901b209fc0c64015801601e400380030f761f3c11a81c0801b1ca4003c00100060054006801904ee0a3414a82e70006002c00080790046073c006823f002a006413b828d052a203c07a80070d5e345431491070a0a38b451a8d251482193c78780cf054e110411b401980f20004001800b047e03d400385090425003600080150036006400680148037000c00a86ef052a07ecd1c8203003618dc100401b812e01a406040158006002c03c801f031e07043e780070426073c015823f101e5f5413b802d04d60b9c000800b000601e404681c10f9e001c10981cf005608fc40797d504ee00b42988337014608042fc86db027a010c1a082cd002a35b4692838314d6006c4b840158002000c0058079011a007c0c581c10f9e073c015823f101e05d436d8a3514b25b742a990e9064e)) (q (ReplayFast.packedGroup 2 0x4a3c1998a871516366448d8e2f04260a5c0fd85d707ce010481640178012003c00380010006002c03c8017002600140a98277003224241094019800e4afc01140178046000400980050cd201f43578d150166405c303829b022e04ea009c00728a60016004800300f2003c00581c1080e006400d8203000a) (q (ReplayFast.packedGroup 1 0x340098703000a054c13b800f00f2425c005400d80061c0c0088001000e0024007800b00f2000c00a800d002600140a98277102a204c00b82010406) (ReplayFast.packedGroup 0 0x38005024e002400080070006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477756 : (runProg 6 (evenMask 217) (s2477756,get4 s2477756 0) p2477756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h105 h106 h112 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477756 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2800,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),Z3690,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1417,Z4135,Z1417,Z1417⟩,(R u57 Z2083 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 Z2902 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z973 u52 52),Z3873,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u32 Z1537 32),Z2363⟩,⟨⟨Z500,Z3318,Z500,Z500⟩,⟨(R u7 Z1118 7),Z3956,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u106 Z1736 106),Z2541⟩,⟨⟨(R u6 Z635 6),Z3510,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1295 u58 58),Z4033,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1895,Z2695⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2817,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z868,Z3756,Z868,Z868⟩,⟨Z1454,Z4158,Z1454,Z1454⟩,Z2185⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1001,Z3899,Z1001,Z1001⟩,Z1575,Z2401⟩,⟨⟨Z527,Z3352,Z527,Z527⟩,⟨(R u71 Z1155 71),Z3976,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1780,(R Z2589 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3559,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1339,Z4054,Z1339,Z1339⟩,(R u70 Z1938 70),Z2727⟩⟩,⟨⟨⟨Z161,Z2839,Z161,Z161⟩,⟨Z897,Z3803,Z897,Z897⟩,Z1481,Z2277⟩,⟨⟨(R u65 Z402 65),(R (R Z3181 u58 58) u64 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1041,Z3919,Z1041,Z1041⟩,(R (R u32 Z1611 32) u64 64),Z2425⟩,⟨⟨Z565,Z3405,Z565,Z565⟩,⟨(R Z1213 u96 96),Z3996,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R Z1822 u52 52),Z2630⟩,⟨⟨(R u71 Z714 71),Z3593,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1373 u123 123),Z4074,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1974 7),Z2756⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2863,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z929,Z3832,Z929,Z929⟩,Z1506,(R Z2324 u105 105)⟩,⟨⟨(R u106 Z460 106),(R u128 Z3246 128),(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u6 Z1077 6),Z3937,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1685 65),(R u57 Z2497 57)⟩,⟨⟨Z607,Z3467,Z607,Z607⟩,⟨(R u121 Z1252 121),Z4014,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1857,Z2679⟩,⟨⟨(R u112 Z772 112),Z3633,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1389,Z4107,Z1389,Z1389⟩,Z2014,Z2778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2804,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z837 65),Z3718,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1424 u96 96),Z4139,(R Z1424 u96 96),(R Z1424 u96 96)⟩,(R (R u106 (R Z2165 u105 105) 106) u108 108)⟩,⟨⟨(R u71 Z308 71),(R u57 Z2923 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z977 u52 52),Z3877,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u32 Z1541 32),(R u112 (R u106 Z2368 106) 112)⟩,⟨⟨Z506,Z3322,Z506,Z506⟩,⟨(R u7 Z1126 7),Z3962,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1749,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u6 Z647 6),Z3517,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1307,Z4039,Z1307,Z1307⟩,(R Z1903 u69 69),Z2699⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2821,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z875,Z3776,Z875,Z875⟩,⟨Z1460,Z4162,Z1460,Z1460⟩,(R (R (R Z2217 u105 105) u108 108) u123 123)⟩,⟨⟨Z368,(R u57 Z3112 57),Z368,Z368⟩,⟨Z1013,Z3903,Z1013,Z1013⟩,(R Z1581 u96 96),(R u112 Z2411 112)⟩,⟨⟨(R u44 Z534 44),Z3373,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u32 Z1168 32),Z3980,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1789,Z2594⟩,⟨⟨Z686,Z3566,Z686,Z686⟩,⟨(R Z1346 u59 59),Z4059,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1947 70),Z2738⟩⟩,⟨⟨⟨Z188,Z2845,Z188,Z188⟩,⟨Z903,Z3816,Z903,Z903⟩,Z1486,Z2283⟩,⟨⟨(R Z417 u105 105),(R u128 Z3198 128),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R Z1051 u69 69),Z3925,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R Z577 u108 108),Z3415,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1223 57),Z4002,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1831,Z2639⟩,⟨⟨(R u71 Z726 71),Z3606,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1377,Z4080,Z1377,Z1377⟩,(R u71 Z1988 71),Z2760⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2882 u52 52),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z937,Z3839,Z937,Z937⟩,Z1516,Z2329⟩,⟨⟨Z474,(R u128 Z3291 128),Z474,Z474⟩,⟨(R u70 Z1091 70),Z3942,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1699,(R u57 Z2505 57)⟩,⟨⟨Z613,Z3472,Z613,Z613⟩,⟨(R u121 Z1260 121),Z4018,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1869,Z2683⟩,⟨⟨(R u1 Z795 1),Z3642,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u32 Z1393 32),Z4111,(R u32 Z1393 32),(R u32 Z1393 32)⟩,Z2038,Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2808,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z849,Z3725,Z849,Z849⟩,⟨Z1430,Z4150,Z1430,Z1430⟩,(R (R (R u106 Z2169 106) u108 108) u122 122)⟩,⟨⟨(R u71 Z312 71),(R u57 Z2927 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z983,Z3882,Z983,Z983⟩,Z1549,(R u106 Z2374 106)⟩,⟨⟨Z513,Z3328,Z513,Z513⟩,⟨(R u71 Z1139 71),Z3968,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1760,Z2570⟩,⟨⟨(R u6 Z653 6),Z3524,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1318 u122 122),Z4044,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1915 6),Z2712⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z3783,Z882,Z882⟩,⟨Z1468,Z4166,Z1468,Z1468⟩,(R (R Z2221 u108 108) u123 123)⟩,⟨⟨(R u1 Z377 1),(R u57 Z3122 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1027 u5 5),Z3907,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1585 u96 96),(R u112 Z2415 112)⟩,⟨⟨(R u44 Z543 44),Z3380,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u32 Z1178 32),Z3984,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1799,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 Z695 7),Z3572,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1354,Z4063,Z1354,Z1354⟩,Z1952,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2850,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z913,Z3823,Z913,Z913⟩,Z1491,Z2299⟩,⟨⟨Z433,Z3211,Z433,Z433⟩,⟨(R u6 Z1063 6),Z3929,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1653 1),(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨Z583,Z3434,Z583,Z583⟩,⟨(R u57 Z1231 57),Z4006,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1838,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z732 71),Z3616,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u32 Z1381 32),Z4085,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u71 Z1997 71),Z2765⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u128 Z2887 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z947,Z3859,Z947,Z947⟩,(R Z1528 u96 96),(R (R Z2355 u42 42) u48 48)⟩,⟨⟨Z481,(R u128 (R u112 Z3296 112) 128),Z481,Z481⟩,⟨(R u70 Z1099 70),Z3946,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u106 Z1721 106),(R u121 Z2522 121)⟩,⟨⟨Z622,Z3495,Z622,Z622⟩,⟨Z1270,Z4025,Z1270,Z1270⟩,Z1880,Z2687⟩,⟨⟨(R u1 Z804 1),Z3654,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1403,Z4126,Z1403,Z1403⟩,(R u112 Z2048 112),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2812,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z858,Z3743,Z858,Z858⟩,⟨Z1450,Z4154,Z1450,Z1450⟩,(R u44 Z2177 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z993,Z3886,Z993,Z993⟩,Z1560,Z2395⟩,⟨⟨Z522,Z3337,Z522,Z522⟩,⟨(R u71 Z1148 71),Z3972,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1774,Z2579⟩,⟨⟨(R u70 Z668 70),Z3547,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1322,Z4048,Z1322,Z1322⟩,(R u6 Z1923 6),Z2723⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2835,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z892,Z3789,Z892,Z892⟩,(R Z1477 u125 125),(R u44 Z2233 44)⟩,⟨⟨(R u1 Z386 1),Z3168,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1034,Z3911,Z1034,Z1034⟩,(R u32 Z1601 32),Z2420⟩,⟨⟨Z556,Z3386,Z556,Z556⟩,⟨Z1193,Z3988,Z1193,Z1193⟩,(R u44 Z1804 44),Z2623⟩,⟨⟨(R u7 Z703 7),Z3579,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1365,Z4070,Z1365,Z1365⟩,(R u7 Z1967 7),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2856,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z924,Z3827,Z924,Z924⟩,(R u32 Z1496 32),Z2306⟩,⟨⟨(R u106 Z451 106),(R (R Z3234 u59 59) u64 64),(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u6 Z1071 6),Z3933,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),Z2488⟩,⟨⟨Z596,Z3445,Z596,Z596⟩,⟨Z1237,Z4010,Z1237,Z1237⟩,(R Z1849 u108 108),Z2675⟩,⟨⟨(R u32 Z745 32),Z3623,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨Z1385,Z4089,Z1385,Z1385⟩,(R u71 Z2003 71),Z2770⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u128 Z2894 128),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z951,Z3863,Z951,Z951⟩,(R Z1533 u96 96),(R u112 Z2359 112)⟩,⟨⟨Z490,(R u128 (R u112 Z3304 112) 128),Z490,Z490⟩,⟨Z1105,Z3950,Z1105,Z1105⟩,(R u106 Z1727 106),(R u121 Z2529 121)⟩,⟨⟨(R Z630 u69 69),Z3505,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1291 u58 58),Z4029,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1886,Z2691⟩,⟨⟨(R u65 Z821 65),Z3663,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1410,Z4130,Z1410,Z1410⟩,(R u57 Z2076 57),Z2793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2801,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z832 65),Z3696,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1421,Z4136,Z1421,Z1421⟩,(R Z2086 u42 42)⟩,⟨⟨(R u71 Z301 71),(R u128 Z2903 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z974 u52 52),Z3874,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u32 Z1538 32),Z2365⟩,⟨⟨Z501,Z3319,Z501,Z501⟩,⟨(R u7 Z1120 7),Z3959,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1742,Z2548⟩,⟨⟨(R u6 Z638 6),Z3512,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1298,Z4034,Z1298,Z1298⟩,(R Z1900 u69 69),Z2696⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2818,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z870,Z3757,Z870,Z870⟩,⟨Z1456,Z4159,Z1456,Z1456⟩,Z2188⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z3106 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1002,Z3900,Z1002,Z1002⟩,Z1576,(R Z2404 u48 48)⟩,⟨⟨Z528,Z3353,Z528,Z528⟩,⟨(R u71 Z1156 71),Z3977,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1783,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z677 70),Z3560,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1343,Z4056,Z1343,Z1343⟩,(R u70 Z1940 70),Z2729⟩⟩,⟨⟨⟨Z162,Z2840,Z162,Z162⟩,⟨Z898,Z3805,Z898,Z898⟩,(R u32 Z1482 32),Z2278⟩,⟨⟨(R u65 Z405 65),(R Z3182 u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1043,Z3920,Z1043,Z1043⟩,(R (R u32 Z1612 32) u64 64),Z2427⟩,⟨⟨Z567,Z3408,Z567,Z567⟩,⟨(R Z1214 u96 96),Z3997,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1826,Z2632⟩,⟨⟨(R u71 Z717 71),Z3595,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1374 u123 123),Z4075,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1976 7),Z2757⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2869,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z931,Z3833,Z931,Z931⟩,Z1512,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u106 Z463 106),(R u128 Z3247 128),(R u106 Z463 106),(R u106 Z463 106)⟩,⟨Z1079,Z3938,Z1079,Z1079⟩,(R Z1687 u105 105),(R u57 Z2499 57)⟩,⟨⟨Z609,Z3469,Z609,Z609⟩,⟨(R u121 Z1255 121),Z4015,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1860,Z2680⟩,⟨⟨(R u112 Z778 112),Z3635,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1390,Z4108,Z1390,Z1390⟩,Z2017,Z2780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2805,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z840,Z3719,Z840,Z840⟩,⟨(R Z1426 u96 96),Z4147,(R Z1426 u96 96),(R Z1426 u96 96)⟩,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122)⟩,⟨⟨(R u71 Z309 71),(R u57 Z2924 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z979,Z3879,Z979,Z979⟩,(R u32 Z1543 32),(R u112 Z2369 112)⟩,⟨⟨Z507,Z3323,Z507,Z507⟩,⟨(R u7 Z1127 7),Z3965,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1752,(R Z2566 u58 58)⟩,⟨⟨(R u6 Z648 6),Z3519,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1309,Z4041,Z1309,Z1309⟩,Z1905,Z2700⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2823,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z876,Z3778,Z876,Z876⟩,⟨Z1462,Z4163,Z1462,Z1462⟩,(R (R Z2218 u105 105) u108 108)⟩,⟨⟨(R u1 Z370 1),(R u57 Z3116 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1019,Z3904,Z1019,Z1019⟩,(R Z1582 u96 96),(R u112 Z2412 112)⟩,⟨⟨(R u44 Z537 44),Z3375,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R u32 Z1172 32),Z3981,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1794,Z2607⟩,⟨⟨(R u7 Z688 7),Z3568,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1347 u59 59),Z4060,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1949 70),Z2739⟩⟩,⟨⟨⟨Z189,Z2846,Z189,Z189⟩,⟨Z905,Z3817,Z905,Z905⟩,Z1487,Z2287⟩,⟨⟨Z421,(R u128 Z3199 128),Z421,Z421⟩,⟨(R Z1053 u69 69),Z3926,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1647 1),(R u112 Z2465 112)⟩,⟨⟨(R Z578 u108 108),Z3417,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1225 57),Z4003,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1832,(R Z2641 u123 123)⟩,⟨⟨(R u71 Z727 71),Z3613,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1378,Z4081,Z1378,Z1378⟩,(R u71 Z1991 71),Z2761⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2883 u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z939,Z3841,Z939,Z939⟩,Z1517,Z2337⟩,⟨⟨Z477,(R u128 Z3292 128),Z477,Z477⟩,⟨(R u70 Z1093 70),Z3943,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1705,(R u57 Z2506 57)⟩,⟨⟨Z616,Z3488,Z616,Z616⟩,⟨(R u121 Z1261 121),Z4020,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1874 u5 5),Z2684⟩,⟨⟨(R u1 Z798 1),Z3644,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u32 Z1394 32),Z4112,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u112 Z2042 112),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2809,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z852,Z3733,Z852,Z852⟩,⟨Z1440,Z4151,Z1440,Z1440⟩,Z2170⟩,⟨⟨(R u71 Z313 71),(R u57 Z2928 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z985,Z3883,Z985,Z985⟩,Z1550,Z2382⟩,⟨⟨Z516,Z3331,Z516,Z516⟩,⟨(R u71 Z1142 71),Z3969,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1763,Z2571⟩,⟨⟨(R u70 Z661 70),Z3534,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1319 u122 122),Z4045,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1918 6),Z2713⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2832,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z884,Z3784,Z884,Z884⟩,⟨Z1471,Z4167,Z1471,Z1471⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u1 Z379 1),(R u57 Z3123 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1030 u5 5),Z3908,(R Z1030 u5 5),(R Z1030 u5 5)⟩,(R u32 Z1589 32),(R u112 Z2416 112)⟩,⟨⟨Z548,Z3382,Z548,Z548⟩,⟨(R u32 Z1181 32),Z3985,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1800,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 Z697 7),Z3574,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1356,Z4065,Z1356,Z1356⟩,Z1958,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2853,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z916,Z3824,Z916,Z916⟩,(R u32 Z1492 32),Z2301⟩,⟨⟨(R Z443 u42 42),Z3231,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u6 Z1065 6),Z3930,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1655 1),(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨Z587,Z3437,Z587,Z587⟩,⟨(R u57 Z1232 57),Z4007,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1841,(R Z2645 u123 123)⟩,⟨⟨Z735,Z3617,Z735,Z735⟩,⟨(R u32 Z1382 32),Z4086,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u71 Z1999 71),Z2766⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u128 Z2890 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z948,Z3860,Z948,Z948⟩,(R Z1529 u96 96),(R u112 (R u106 Z2356 106) 112)⟩,⟨⟨Z484,(R u128 (R u112 Z3298 112) 128),Z484,Z484⟩,⟨(R u70 Z1100 70),Z3947,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1722,(R u121 Z2523 121)⟩,⟨⟨Z625,Z3498,Z625,Z625⟩,⟨Z1274,Z4026,Z1274,Z1274⟩,Z1881,Z2688⟩,⟨⟨(R u1 Z806 1),Z3656,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1404,Z4127,Z1404,Z1404⟩,(R u112 Z2051 112),Z2790⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2813,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z860,Z3746,Z860,Z860⟩,⟨Z1451,Z4155,Z1451,Z1451⟩,(R u44 Z2179 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3052,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z998,Z3895,Z998,Z998⟩,Z1571,Z2396⟩,⟨⟨Z524,Z3339,Z524,Z524⟩,⟨(R u71 Z1150 71),Z3973,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1775,Z2583⟩,⟨⟨(R u70 Z670 70),Z3550,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1327,Z4049,Z1327,Z1327⟩,(R u6 Z1924 6),Z2724⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2836,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z894,Z3791,Z894,Z894⟩,(R Z1478 u125 125),(R u44 Z2243 44)⟩,⟨⟨Z391,Z3178,Z391,Z391⟩,⟨Z1035,Z3912,Z1035,Z1035⟩,(R u32 Z1604 32),Z2421⟩,⟨⟨Z559,Z3388,Z559,Z559⟩,⟨Z1196,Z3991,Z1196,Z1196⟩,(R u44 Z1810 44),Z2624⟩,⟨⟨(R u7 Z704 7),Z3581,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1370 u123 123),Z4071,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1968 7),Z2753⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2857,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z925,Z3828,Z925,Z925⟩,(R u32 Z1497 32),Z2311⟩,⟨⟨(R u106 Z454 106),(R (R Z3236 u59 59) u64 64),(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u6 Z1073 6),Z3934,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1676 65),(R u57 Z2490 57)⟩,⟨⟨Z599,Z3446,Z599,Z599⟩,⟨(R u121 Z1246 121),Z4011,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1850 u108 108),Z2676⟩,⟨⟨(R u32 Z751 32),Z3625,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨(R u32 Z1386 32),Z4103,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u71 Z2004 71),Z2771⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u128 Z2896 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z952,Z3864,Z952,Z952⟩,Z1534,(R u106 Z2360 106)⟩,⟨⟨Z493,(R u128 (R u112 Z3307 112) 128),Z493,Z493⟩,⟨Z1110,Z3951,Z1110,Z1110⟩,(R u106 Z1730 106),(R u121 Z2531 121)⟩,⟨⟨(R Z631 u69 69),Z3506,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1292 u58 58),Z4030,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1889,Z2692⟩,⟨⟨(R u65 Z824 65),Z3668,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1411,Z4131,Z1411,Z1411⟩,(R u57 Z2078 57),Z2794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2802,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z834 65),Z3703,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1422 u96 96),Z4137,(R Z1422 u96 96),(R Z1422 u96 96)⟩,(R u106 Z2161 106)⟩,⟨⟨(R u71 Z302 71),(R u128 Z2905 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z975 u52 52),Z3875,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u32 Z1539 32),(R u112 (R u106 Z2366 106) 112)⟩,⟨⟨Z503,Z3320,Z503,Z503⟩,⟨(R u7 Z1122 7),Z3960,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1746,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u6 Z642 6),Z3514,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1301,Z4036,Z1301,Z1301⟩,(R Z1901 u69 69),Z2697⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2819,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z872,Z3763,Z872,Z872⟩,⟨Z1457,Z4160,Z1457,Z1457⟩,(R Z2196 u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z3110 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1003,Z3901,Z1003,Z1003⟩,Z1578,(R u112 Z2409 112)⟩,⟨⟨(R u44 Z531 44),Z3357,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1158,Z3978,Z1158,Z1158⟩,Z1784,(R Z2592 u122 122)⟩,⟨⟨(R u70 Z679 70),Z3563,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1344 u59 59),Z4057,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1941 70),Z2730⟩⟩,⟨⟨⟨Z163,Z2843,Z163,Z163⟩,⟨Z900,Z3806,Z900,Z900⟩,(R u32 Z1484 32),Z2280⟩,⟨⟨(R u65 Z408 65),(R Z3183 u58 58),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1045,Z3921,Z1045,Z1045⟩,(R (R u32 Z1613 32) u64 64),Z2434⟩,⟨⟨(R Z575 u108 108),Z3410,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1216,Z3998,Z1216,Z1216⟩,Z1828,Z2633⟩,⟨⟨(R u71 Z720 71),Z3596,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1375,Z4076,Z1375,Z1375⟩,(R u7 Z1977 7),Z2758⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z2880 u52 52) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z933,Z3835,Z933,Z933⟩,Z1513,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u106 Z466 106),Z3257,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u70 Z1086 70),Z3940,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1693,(R u57 Z2502 57)⟩,⟨⟨Z610,Z3470,Z610,Z610⟩,⟨(R u121 Z1257 121),Z4016,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1863,Z2681⟩,⟨⟨(R Z786 u96 96),Z3639,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨Z1391,Z4109,Z1391,Z1391⟩,Z2023,Z2782⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2806,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3721,Z845,Z845⟩,⟨(R Z1427 u96 96),Z4148,(R Z1427 u96 96),(R Z1427 u96 96)⟩,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122)⟩,⟨⟨(R u71 Z310 71),(R u57 Z2925 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z980,Z3880,Z980,Z980⟩,(R u32 Z1544 32),(R u112 Z2371 112)⟩,⟨⟨Z510,Z3325,Z510,Z510⟩,⟨(R u7 Z1129 7),Z3966,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1754,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u6 Z650 6),Z3521,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1312,Z4042,Z1312,Z1312⟩,(R u6 Z1912 6),Z2704⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2824,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z878,Z3780,Z878,Z878⟩,⟨Z1465,Z4164,Z1465,Z1465⟩,(R (R (R Z2219 u105 105) u108 108) u123 123)⟩,⟨⟨(R u1 Z373 1),(R u57 Z3117 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1022,Z3905,Z1022,Z1022⟩,(R Z1583 u96 96),(R u112 Z2413 112)⟩,⟨⟨Z538,Z3376,Z538,Z538⟩,⟨(R u32 Z1174 32),Z3982,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1795,Z2610⟩,⟨⟨(R u7 Z691 7),Z3569,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1351,Z4061,Z1351,Z1351⟩,(R u70 Z1950 70),Z2742⟩⟩,⟨⟨⟨Z190,Z2847,Z190,Z190⟩,⟨Z907,Z3818,Z907,Z907⟩,Z1488,Z2289⟩,⟨⟨Z424,(R u128 Z3200 128),Z424,Z424⟩,⟨Z1057,Z3927,Z1057,Z1057⟩,(R u1 Z1649 1),(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨(R Z579 u108 108),Z3422,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1226 57),Z4004,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1835,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z729 71),Z3614,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1379,Z4083,Z1379,Z1379⟩,(R u71 Z1993 71),Z2762⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z2884 u52 52) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z942,Z3854,Z942,Z942⟩,Z1525,Z2339⟩,⟨⟨Z478,(R u128 (R u112 Z3293 112) 128),Z478,Z478⟩,⟨(R u70 Z1095 70),Z3944,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1715 u42 42),(R u121 Z2516 121)⟩,⟨⟨Z618,Z3489,Z618,Z618⟩,⟨Z1263,Z4022,Z1263,Z1263⟩,(R Z1875 u5 5),Z2685⟩,⟨⟨(R u1 Z800 1),Z3645,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1395,Z4123,Z1395,Z1395⟩,Z2043,Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2810,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z854,Z3735,Z854,Z854⟩,⟨Z1445,Z4152,Z1445,Z1445⟩,(R u44 Z2171 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z986,Z3884,Z986,Z986⟩,Z1552,Z2393⟩,⟨⟨Z519,Z3333,Z519,Z519⟩,⟨(R u71 Z1144 71),Z3970,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1768,Z2573⟩,⟨⟨(R u70 Z664 70),Z3545,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1320 u122 122),Z4046,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1920 6),Z2721⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z886,Z3786,Z886,Z886⟩,Z1475,(R u44 Z2231 44)⟩,⟨⟨(R u1 Z383 1),(R u57 Z3124 57),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1031,Z3909,Z1031,Z1031⟩,(R u32 Z1592 32),(R u112 Z2418 112)⟩,⟨⟨Z554,Z3384,Z554,Z554⟩,⟨Z1186,Z3986,Z1186,Z1186⟩,(R u44 Z1801 44),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 Z700 7),Z3575,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1359,Z4067,Z1359,Z1359⟩,(R u7 Z1962 7),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2854,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z919,Z3825,Z919,Z919⟩,(R u32 Z1493 32),Z2302⟩,⟨⟨Z448,(R (R Z3232 u59 59) u64 64),Z448,Z448⟩,⟨(R u6 Z1067 6),Z3931,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1661,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨Z590,Z3441,Z590,Z590⟩,⟨(R u57 Z1234 57),Z4008,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1846 u108 108),(R Z2646 u123 123)⟩,⟨⟨Z739,Z3619,Z739,Z739⟩,⟨Z1383,Z4087,Z1383,Z1383⟩,(R u71 Z2000 71),Z2767⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2892,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z949,Z3861,Z949,Z949⟩,(R Z1530 u96 96),(R u112 Z2357 112)⟩,⟨⟨Z486,(R u128 Z3301 128),Z486,Z486⟩,⟨(R u70 Z1102 70),Z3948,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u106 Z1724 106),(R u121 Z2525 121)⟩,⟨⟨(R Z627 u69 69),Z3500,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1277,Z4027,Z1277,Z1277⟩,Z1883,Z2689⟩,⟨⟨(R u1 Z809 1),Z3658,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1405,Z4128,Z1405,Z1405⟩,(R u112 Z2054 112),Z2791⟩⟩⟩,⟨⟨⟨⟨Z35,Z2814,Z35,Z35⟩,⟨Z863,Z3749,Z863,Z863⟩,⟨Z1452,Z4156,Z1452,Z1452⟩,Z2181⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z999,Z3896,Z999,Z999⟩,Z1572,Z2398⟩,⟨⟨Z525,Z3341,Z525,Z525⟩,⟨(R u71 Z1152 71),Z3974,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1777,Z2586⟩,⟨⟨(R u70 Z673 70),Z3553,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1330,Z4051,Z1330,Z1330⟩,(R u6 Z1925 6),Z2725⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2837,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z895,Z3792,Z895,Z895⟩,(R Z1479 u125 125),(R (R u44 (R Z2246 u42 42) 44) u48 48)⟩,⟨⟨(R u65 Z396 65),(R (R Z3179 u58 58) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,Z3915,Z1037,Z1037⟩,(R (R u32 Z1609 32) u64 64),Z2422⟩,⟨⟨Z561,Z3390,Z561,Z561⟩,⟨Z1202,Z3992,Z1202,Z1202⟩,Z1812,Z2626⟩,⟨⟨(R u7 Z706 7),Z3589,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1371 u123 123),Z4072,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1971 7),Z2754⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2859,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z926,Z3829,Z926,Z926⟩,Z1499,Z2317⟩,⟨⟨(R u106 Z457 106),(R Z3237 u59 59),(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R u6 Z1074 6),Z3935,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1679 65),(R u57 Z2493 57)⟩,⟨⟨(R Z601 u5 5),Z3462,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1249 121),Z4012,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1851 u108 108),Z2677⟩,⟨⟨(R Z761 u48 48),Z3629,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨(R u32 Z1387 32),Z4104,(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2005,Z2776⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u128 Z2899 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z956,Z3866,Z956,Z956⟩,(R u32 Z1535 32),(R u106 Z2361 106)⟩,⟨⟨Z496,(R u128 (R Z3312 u96 96) 128),Z496,Z496⟩,⟨(R u7 Z1113 7),Z3952,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1731,(R u121 Z2532 121)⟩,⟨⟨(R Z632 u69 69),Z3508,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1293 u58 58),Z4031,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1890,Z2693⟩,⟨⟨(R u65 Z826 65),Z3670,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1415,Z4133,Z1415,Z1415⟩,(R u57 Z2080 57),Z2796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2803,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z835 65),Z3716,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R Z1423 u96 96),Z4138,(R Z1423 u96 96),(R Z1423 u96 96)⟩,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122)⟩,⟨⟨(R u71 Z303 71),Z2908,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z976 u52 52),Z3876,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u32 Z1540 32),(R u112 (R u106 Z2367 106) 112)⟩,⟨⟨Z504,Z3321,Z504,Z504⟩,⟨(R u7 Z1124 7),Z3961,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1748,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u6 Z644 6),Z3515,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1306,Z4038,Z1306,Z1306⟩,(R Z1902 u69 69),Z2698⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2820,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z873,Z3775,Z873,Z873⟩,⟨Z1459,Z4161,Z1459,Z1459⟩,Z2214⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z3111 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1004,Z3902,Z1004,Z1004⟩,Z1579,(R u112 Z2410 112)⟩,⟨⟨Z532,Z3372,Z532,Z532⟩,⟨Z1163,Z3979,Z1163,Z1163⟩,Z1786,(R Z2593 u122 122)⟩,⟨⟨Z682,Z3564,Z682,Z682⟩,⟨(R Z1345 u59 59),Z4058,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1944 70),Z2736⟩⟩,⟨⟨⟨Z187,Z2844,Z187,Z187⟩,⟨Z902,Z3811,Z902,Z902⟩,(R u32 Z1485 32),Z2281⟩,⟨⟨(R u65 Z411 65),(R (R Z3184 u58 58) u64 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1048,Z3922,Z1048,Z1048⟩,Z1640,(R u112 Z2463 112)⟩,⟨⟨(R Z576 u108 108),Z3413,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1220 57),Z4001,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1829,Z2636⟩,⟨⟨(R u71 Z723 71),Z3602,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u32 Z1376 32),Z4078,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u7 Z1978 7),Z2759⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z2881 u52 52) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z935,Z3837,Z935,Z935⟩,Z1514,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z468,(R (R Z3263 u123 123) u125 125),Z468,Z468⟩,⟨(R u70 Z1089 70),Z3941,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1696,(R u57 Z2503 57)⟩,⟨⟨Z612,Z3471,Z612,Z612⟩,⟨(R u121 Z1258 121),Z4017,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1866,Z2682⟩,⟨⟨Z792,Z3641,Z792,Z792⟩,⟨(R u32 Z1392 32),Z4110,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R Z2033 u48 48),Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2807,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z847,Z3722,Z847,Z847⟩,⟨Z1428,Z4149,Z1428,Z1428⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122)⟩,⟨⟨(R u71 Z311 71),(R u57 Z2926 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z981,Z3881,Z981,Z981⟩,Z1547,(R u106 Z2372 106)⟩,⟨⟨Z512,Z3327,Z512,Z512⟩,⟨(R u7 Z1130 7),Z3967,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1758,Z2568⟩,⟨⟨(R u6 Z651 6),Z3522,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1317 u122 122),Z4043,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1914 6),Z2707⟩⟩,⟨⟨⟨Z88,Z2829,Z88,Z88⟩,⟨Z880,Z3782,Z880,Z880⟩,⟨Z1466,Z4165,Z1466,Z1466⟩,(R (R (R Z2220 u105 105) u108 108) u123 123)⟩,⟨⟨(R u1 Z376 1),(R u57 Z3118 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1025 u5 5),Z3906,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1584 u96 96),(R u112 Z2414 112)⟩,⟨⟨(R u44 Z540 44),Z3378,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1176,Z3983,Z1176,Z1176⟩,Z1798,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 Z694 7),Z3570,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1353,Z4062,Z1353,Z1353⟩,(R u70 Z1951 70),Z2745⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2849,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z911,Z3820,Z911,Z911⟩,Z1490,Z2297⟩,⟨⟨Z427,(R (R Z3209 u122 122) u125 125),Z427,Z427⟩,⟨(R u6 Z1060 6),Z3928,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1650 1),(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z580,Z3425,Z580,Z580⟩,⟨(R u57 Z1229 57),Z4005,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1837,Z2643⟩,⟨⟨(R u71 Z730 71),Z3615,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u32 Z1380 32),Z4084,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u71 Z1994 71),Z2764⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z2885 u52 52) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z945,Z3858,Z945,Z945⟩,Z1526,(R (R Z2351 u42 42) u48 48)⟩,⟨⟨Z480,(R u128 Z3295 128),Z480,Z480⟩,⟨(R u70 Z1097 70),Z3945,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1720,(R u121 Z2519 121)⟩,⟨⟨Z619,Z3491,Z619,Z619⟩,⟨Z1269,Z4023,Z1269,Z1269⟩,Z1879,Z2686⟩,⟨⟨(R u1 Z802 1),Z3651,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1399,Z4125,Z1399,Z1399⟩,(R u112 Z2045 112),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2811,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z856,Z3739,Z856,Z856⟩,⟨Z1449,Z4153,Z1449,Z1449⟩,(R u44 Z2175 44)⟩,⟨⟨Z315,(R u121 Z2943 121),Z315,Z315⟩,⟨Z992,Z3885,Z992,Z992⟩,Z1553,Z2394⟩,⟨⟨Z521,Z3335,Z521,Z521⟩,⟨(R u71 Z1146 71),Z3971,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1769,Z2577⟩,⟨⟨(R u70 Z667 70),Z3546,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1321 u122 122),Z4047,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1921 6),Z2722⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2834,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z889,Z3787,Z889,Z889⟩,(R Z1476 u125 125),(R u44 Z2232 44)⟩,⟨⟨(R u1 Z385 1),Z3158,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1032,Z3910,Z1032,Z1032⟩,(R u32 Z1598 32),Z2419⟩,⟨⟨Z555,Z3385,Z555,Z555⟩,⟨Z1190,Z3987,Z1190,Z1190⟩,Z1803,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z701 7),Z3577,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1360,Z4068,Z1360,Z1360⟩,(R u7 Z1965 7),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2855,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z921,Z3826,Z921,Z921⟩,(R u32 Z1494 32),Z2304⟩,⟨⟨Z450,(R (R Z3233 u59 59) u64 64),Z450,Z450⟩,⟨(R u6 Z1069 6),Z3932,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z593,Z3443,Z593,Z593⟩,⟨(R u57 Z1235 57),Z4009,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1847 u108 108),Z2674⟩,⟨⟨(R u32 Z742 32),Z3620,(R u32 Z742 32),(R u32 Z742 32)⟩,⟨Z1384,Z4088,Z1384,Z1384⟩,(R u71 Z2002 71),Z2768⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u128 Z2893 128),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z950,Z3862,Z950,Z950⟩,(R Z1531 u96 96),(R u112 Z2358 112)⟩,⟨⟨Z487,(R u128 (R u112 Z3302 112) 128),Z487,Z487⟩,⟨(R u70 Z1103 70),Z3949,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1725,(R u121 Z2528 121)⟩,⟨⟨(R Z628 u69 69),Z3501,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1280,Z4028,Z1280,Z1280⟩,Z1884,Z2690⟩,⟨⟨(R u1 Z811 1),Z3661,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1409,Z4129,Z1409,Z1409⟩,Z2060,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2815,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z866,Z3754,Z866,Z866⟩,⟨Z1453,Z4157,Z1453,Z1453⟩,Z2183⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u128 Z3096 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1000,Z3897,Z1000,Z1000⟩,Z1573,Z2399⟩,⟨⟨Z526,Z3351,Z526,Z526⟩,⟨(R u71 Z1153 71),Z3975,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1778,(R Z2588 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3557,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1336,Z4053,Z1336,Z1336⟩,(R u70 Z1935 70),Z2726⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2838,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z896,Z3801,Z896,Z896⟩,(R Z1480 u125 125),Z2276⟩,⟨⟨(R u65 Z399 65),(R (R Z3180 u58 58) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,Z3916,Z1039,Z1039⟩,(R (R u32 Z1610 32) u64 64),Z2424⟩,⟨⟨Z564,Z3403,Z564,Z564⟩,⟨(R Z1210 u96 96),Z3995,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u44 Z1817 44),Z2627⟩,⟨⟨Z709,Z3591,Z709,Z709⟩,⟨(R Z1372 u123 123),Z4073,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1973 7),Z2755⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2862,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z928,Z3830,Z928,Z928⟩,Z1500,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z459,(R u128 Z3245 128),Z459,Z459⟩,⟨(R u6 Z1076 6),Z3936,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1682 65),(R u57 Z2496 57)⟩,⟨⟨(R Z602 u5 5),Z3465,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1251 121),Z4013,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1852,Z2678⟩,⟨⟨(R u112 Z769 112),Z3632,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨(R u32 Z1388 32),Z4106,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2011,Z2777⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u128 Z2900 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z972,Z3868,Z972,Z972⟩,(R u32 Z1536 32),(R u106 Z2362 106)⟩,⟨⟨Z498,Z3317,Z498,Z498⟩,⟨(R u7 Z1116 7),Z3955,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u106 Z1733 106),Z2537⟩,⟨⟨Z633,Z3509,Z633,Z633⟩,⟨(R Z1294 u58 58),Z4032,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1892,Z2694⟩,⟨⟨(R u65 Z828 65),Z3689,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1416,Z4134,Z1416,Z1416⟩,(R u57 Z2081 57),Z2797⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477756 ok2477756)
