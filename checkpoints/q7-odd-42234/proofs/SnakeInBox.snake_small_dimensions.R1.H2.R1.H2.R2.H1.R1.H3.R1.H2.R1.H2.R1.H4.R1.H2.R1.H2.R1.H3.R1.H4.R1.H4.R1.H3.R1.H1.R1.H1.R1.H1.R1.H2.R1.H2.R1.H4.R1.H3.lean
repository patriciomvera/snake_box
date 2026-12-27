import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2464817 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16980484285) (lf 155653) (lf 155653)) (node (lf 125905424130211) (lf 109964048269376) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138605) (lf 1117012018962530504)) (node (node (lf 1695889) (lf 3244337) (lf 1695889) (lf 1695889)) (lf 1053944579064430763) (lf 3615931174303144902723) (lf 59930162274341)) (node (node (lf 118207768879251) (lf 14362001413) (lf 118207768879251) (lf 118207768879251)) (lf 132503030833321) (lf 7969930299079227113608) (lf 61030076801099)) (node (node (lf 1548445) (lf 14630469649) (lf 1548445) (lf 1548445)) (lf 66524279021593) (lf 62127843434573) (lf 7449960495))) (node (node (node (lf 873787397950718084) (lf 3162371) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 335911) (lf 131954818023496) (lf 335911) (lf 335911)) (lf 4362592303) (lf 16980336853)) (node (node (lf 1712273) (lf 3162443) (lf 1712273) (lf 1712273)) (lf 12684992683) (lf 112713432342723) (lf 7449944135)) (node (node (lf 84122774184073) (lf 1187847) (lf 84122774184073) (lf 84122774184073)) (lf 1482805) (lf 129207314784459) (lf 62129722712141)) (node (node (lf 10671579287) (lf 102264782405656) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 1080978823225868432) (lf 508967238281003056))) (node (node (node (lf 1237127) (lf 3293453) (lf 1237127) (lf 1237127)) (node (lf 3837174995301750325256) (lf 136353804124246) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738221944865) (lf 53332690001951)) (node (node (lf 29138736029715) (lf 3342687) (lf 29138736029715) (lf 29138736029715)) (lf 7449468971) (lf 4899528771) (lf 8121098345)) (node (node (lf 1269787) (lf 14228185172) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 13758980293) (lf 110016824881924623227781164)) (node (node (lf 87046201075363972919820304) (lf 116559507521576) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 855787295844155546) (lf 46734747664404) (lf 9445818464107210014928))) (node (node (node (lf 630829) (lf 3162395) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 138553766936676) (lf 1400875) (lf 1400875)) (lf 141300197695665) (lf 53332622835744)) (node (node (lf 117110136283283) (lf 1089553) (lf 117110136283283) (lf 117110136283283)) (lf 1450033) (lf 44535120453701) (lf 132506789388489)) (node (node (lf 1286173) (lf 16912539772) (lf 1286173) (lf 1286173)) (lf 8120639541) (lf 7449731147) (lf 139104127590573)) (node (node (lf 11476983971) (lf 125356405981236) (lf 11476983971) (lf 11476983971)) (lf 68723839311917) (lf 14564384967) (lf 16712016089)))) (node (node (node (node (lf 548883) (lf 901182) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 12885688384) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472861) (lf 1794139)) (node (node (lf 1433759) (lf 3195197) (lf 1433759) (lf 1433759)) (lf 3288703019) (lf 111063963566275) (lf 486444291670442020)) (node (node (lf 963857191877664902) (lf 786437) (lf 963857191877664902) (lf 963857191877664902)) (lf 8855234388183685070992) (lf 8560262142083443753096) (lf 486447590205374506)) (node (node (lf 4228128799) (lf 15301640209) (lf 4228128799) (lf 4228128799)) (lf 101716973658265) (lf 53331750395977) (lf 909359))) (node (node (node (lf 303109) (lf 3227907) (lf 303109) (lf 303109)) (node (lf 96218610196643) (lf 119860995244116) (lf 96218610196643) (lf 96218610196643)) (lf 4228341791) (lf 16980287693)) (node (node (lf 3422724115) (lf 3293515) (lf 3422724115) (lf 3422724115)) (lf 15906250925) (lf 125907840311491) (lf 6644359207)) (node (node (lf 101715094462601) (lf 10201653272) (lf 101715094462601) (lf 101715094462601)) (lf 33538661720085) (lf 129207314768067) (lf 59930565189677)) (node (node (lf 14966579351) (lf 117657945423896) (lf 14966579351) (lf 14966579351)) (lf 34638576115755) (lf 5704933395) (lf 141303419363565))) (node (node (node (lf 40134926082057) (lf 3244303) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222821) (lf 128657491050586) (lf 101716705222821) (lf 101716705222821)) (lf 292766964886405152) (lf 6376087631)) (node (node (lf 29139004497941) (lf 3309933) (lf 29139004497941) (lf 29139004497941)) (lf 4058562945784431853606) (lf 5839052867) (lf 8121032745)) (node (node (lf 102815008792731) (lf 14630838362) (lf 102815008792731) (lf 102815008792731)) (lf 4228276247) (lf 1712333) (lf 132507057873069)) (node (node (lf 725166411895472272) (lf 125355600674856) (lf 725166411895472272) (lf 725166411895472272)) (lf 35738222026805) (lf 14295802005) (lf 9445818464106941382832))) (node (node (node (lf 1679505) (lf 3178785) (lf 1679505) (lf 1679505)) (node (lf 10994736874783114616866) (lf 136355548954736) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595545760) (lf 7181475939)) (node (node (lf 117110136348821) (lf 11274616837) (lf 117110136348821) (lf 117110136348821)) (lf 62125695672361) (lf 468418346611163204) (lf 128108474212521)) (node (node (lf 2214830101) (lf 12080021521) (lf 2214830101) (lf 2214830101)) (lf 3825541145) (lf 14027448523) (lf 9298240007368015970476)) (node (node (lf 29139809902627) (lf 138550545711156) (lf 29139809902627) (lf 29139809902627)) (lf 95507501207548606221221916) (lf 14430036119) (lf 141303956185273)))) (node (node (node (node (lf 1335429) (lf 141304224751857) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 136352327729216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401632412) (lf 51683154018330)) (node (node (lf 1187857) (lf 3178821) (lf 1187857) (lf 1187857)) (lf 3288703013) (lf 46734412128323) (lf 128108474179749)) (node (node (lf 18143619768329) (lf 15704342533) (lf 18143619768329) (lf 18143619768329)) (lf 3959857203) (lf 12175256455500821782594) (lf 130857723322570)) (node (node (lf 6375596059) (lf 16107044881) (lf 6375596059) (lf 6375596059)) (lf 136902151184553) (lf 101553310987325458780586000) (lf 131957436268718))) (node (node (node (lf 1351813) (lf 3178761) (lf 1351813) (lf 1351813)) (node (lf 95668720124038) (lf 131955623329876) (lf 95668720124038) (lf 95668720124038)) (lf 106115691405471) (lf 138553096568988)) (node (node (lf 5570224147) (lf 3342673) (lf 5570224147) (lf 5570224147)) (lf 8707709976289488486564) (lf 125908377215173) (lf 57181181886502)) (node (node (lf 101715094446217) (lf 12080701492) (lf 101715094446217) (lf 101715094446217)) (lf 270245118056103956) (lf 1679437) (lf 62129722662989)) (node (node (lf 35736342749209) (lf 128653061865496) (lf 35736342749209) (lf 35736342749209)) (lf 270248416591036442) (lf 6107586627) (lf 141303419347177))) (node (node (node (lf 110512261243017) (lf 3178773) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447385737) (lf 15301640288) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744825) (lf 105784551419033653416149022)) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040468655) (lf 118210990497987) (lf 62129454227497)) (node (node (lf 102815008776339) (lf 15301927012) (lf 102815008776339) (lf 102815008776339)) (lf 34088618967062) (lf 1941709) (lf 139104127639757)) (node (node (lf 2885984291) (lf 138549740404776) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 52232641470487) (lf 679987))) (node (node (node (lf 1679533) (lf 3195173) (lf 1679533) (lf 1679533)) (lf 129204227498147) (lf 1597507) (lf 811075)) (node (node (lf 1237015) (lf 12482723845) (lf 1237015) (lf 1237015)) (lf 91882494582086001678942224) (lf 128106595147973) (lf 136904835670185)) (node (node (lf 10537361557) (lf 12885426193) (lf 10537361557) (lf 10537361557)) (lf 35737953542169) (lf 13893198023) (lf 7584211051)) (node (node (lf 55528357437477) (lf 117660227125306) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187757) (lf 119311441764505) (lf 2072701)))) (node (node (node (node (lf 1597575) (lf 141304157634800) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 119860189937736) (lf 1368103) (lf 1368103)) (lf 4362592315) (lf 14967070875)) (node (node (lf 663569) (lf 3342661) (lf 663569) (lf 663569)) (lf 7315234853) (lf 55531042054213) (lf 127558718357668)) (node (node (lf 252215324504653832) (lf 16643981317) (lf 252215324504653832) (lf 252215324504653832)) (lf 417827) (lf 120410416455883) (lf 130857655943338)) (node (node (lf 10805829787) (lf 16912449553) (lf 10805829787) (lf 10805829787)) (lf 1116998273120764072) (lf 132505178595529) (lf 62129856946281))) (node (node (node (lf 188423) (lf 3178765) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 14362083414) (lf 26940786663433) (lf 26940786663433)) (lf 105015844126878) (lf 53332690034775)) (node (node (lf 10403094675) (lf 3277139) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 8412670172895966150788) (lf 7584161893)) (node (node (lf 7969822190145161576596) (lf 12886007872) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366442524836) (lf 5436448837) (lf 68726792429645)) (node (node (lf 53330676293661) (lf 98967321215016) (lf 53330676293661) (lf 53330676293661)) (lf 103916399583387) (lf 46734814781461) (lf 141303419314385))) (node (node (node (lf 237573) (lf 3162391) (lf 237573) (lf 237573)) (node (lf 8560081976655523119240) (lf 16912449632) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728441) (lf 122609909481630)) (node (node (lf 99516071190675) (lf 1089543) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 963880284776317062) (lf 66528037642313)) (node (node (lf 837756402579759250) (lf 16107233392) (lf 837756402579759250) (lf 837756402579759250)) (lf 1515577) (lf 6376005711) (lf 132507057823917)) (node (node (lf 6644129827) (lf 116560312827956) (lf 6644129827) (lf 6644129827)) (lf 68723570860061) (lf 51682885648406) (lf 2039929))) (node (node (node (lf 647199) (lf 3260715) (lf 647199) (lf 647199)) (lf 129205167055019) (lf 6644342851) (lf 1876069)) (node (node (lf 5838659603) (lf 13422362629) (lf 5838659603) (lf 5838659603)) (lf 106114751783085) (lf 114912455598217) (lf 1117020815994978472)) (node (node (lf 12684894365) (lf 14227767313) (lf 12684894365) (lf 12684894365)) (lf 66524279119897) (lf 16040714439) (lf 7584210991)) (node (node (lf 88255274378863047984037892) (lf 128655343566906) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665309) (lf 136903762026697) (lf 8389492796))))) (node (node (node (node (node (lf 286725) (lf 140754468831420) (lf 286725) (lf 286725)) (node (lf 99517413499043) (lf 116561118134336) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138589) (lf 977398781112287384)) (node (node (lf 1302663) (lf 3260721) (lf 1302663) (lf 1302663)) (lf 1053944578930204834) (lf 13356277955) (lf 486445941139456068)) (node (node (lf 118208171548823) (lf 14362386518) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607917) (lf 8560226109437932765320) (lf 61030076801067)) (node (node (lf 1302559) (lf 14630920282) (lf 1302559) (lf 1302559)) (lf 106115288703145) (lf 53331750412361) (lf 7449960527))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 3154436131) (lf 136352864600136) (lf 3154436131) (lf 3154436131)) (lf 4362592287) (lf 14698586269)) (node (node (lf 1204243) (lf 3195211) (lf 1204243) (lf 1204243)) (lf 15906218155) (lf 117111478853827) (lf 7449944103)) (node (node (lf 119307280507029) (lf 1105937) (lf 119307280507029) (lf 119307280507029)) (lf 33538661834773) (lf 120410416439491) (lf 62129722712109)) (node (node (lf 12819095707) (lf 105563317338136) (lf 12819095707) (lf 12819095707)) (lf 34638710399019) (lf 5839167571) (lf 508967238280806448))) (node (node (node (lf 1368199) (lf 3326221) (lf 1368199) (lf 1368199)) (node (lf 3837174995301750308872) (lf 138552827412566) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292768064666533936) (lf 6510338127)) (node (node (lf 46730922074131) (lf 3178861) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 47834058006599) (lf 7584161865)) (node (node (lf 50031738740763) (lf 14362001415) (lf 50031738740763) (lf 50031738740763)) (lf 4228325415) (lf 1679563) (lf 132507057873125)) (node (node (lf 106113677910173) (lf 117659019165736) (lf 106113677910173) (lf 106113677910173)) (lf 103366643761306) (lf 5704810516) (lf 9445818464107210014896))) (node (node (node (lf 9887797121271134814212) (lf 3195163) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 25841543503907) (lf 131957099724906) (lf 25841543503907) (lf 25841543503907)) (lf 141300197630113) (lf 53332622835744)) (node (node (lf 99516339658901) (lf 1187973) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622121) (lf 40136939708425) (lf 132506789388457)) (node (node (lf 2214830107) (lf 10201735192) (lf 2214830107) (lf 2214830107)) (lf 4362543145) (lf 6375989319) (lf 9298240007368016167116)) (node (node (lf 93469629776035) (lf 128654940913716) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311901) (lf 14564384919) (lf 16712016057)))) (node (node (node (node (lf 548899) (lf 770110) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 125357211287616) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971885) (lf 52232909905947)) (node (node (lf 1695903) (lf 3277117) (lf 1695903) (lf 1695903)) (lf 3020251173) (lf 1613893) (lf 486445941139210276)) (node (node (lf 963857191810515078) (lf 1089632) (lf 963857191810515078) (lf 963857191810515078)) (lf 8855301943827497320592) (lf 1663051) (lf 495454789460115498)) (node (node (lf 6375612447) (lf 15302008932) (lf 6375612447) (lf 6375612447)) (lf 136901614280873) (lf 62127843418185) (lf 132507192090831))) (node (node (node (lf 565253) (lf 3260675) (lf 565253) (lf 565253)) (node (lf 783718705347707014) (lf 14227865684) (lf 783718705347707014) (lf 783718705347707014)) (lf 516143) (lf 16980287645)) (node (node (lf 5570207763) (lf 3342667) (lf 5570207763) (lf 5570207763)) (lf 12684992677) (lf 125908377182403) (lf 7449665575)) (node (node (lf 88520954912905) (lf 11274616839) (lf 88520954912905) (lf 88520954912905)) (lf 270246767524986916) (lf 981897982156300482) (lf 68726792478797)) (node (node (lf 14966841503) (lf 119856968712216) (lf 14966841503) (lf 14966841503)) (lf 34638576115739) (lf 6107619411) (lf 141303419363561))) (node (node (node (lf 79790579942186610048679940) (lf 3260687) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121808009) (lf 131956025983066) (lf 97318121808009) (lf 97318121808009)) (lf 106115691421881) (lf 6376087583)) (node (node (lf 46731190542357) (lf 3342701) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 5839118407) (lf 7047028777)) (node (node (lf 102814874558611) (lf 786439) (lf 102814874558611) (lf 102814874558611)) (lf 3422871575) (lf 15906513101) (lf 139104127639781)) (node (node (lf 864779649745649808) (lf 128654135607336) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738222026797) (lf 118761551593620) (lf 9445818463007429755056))) (node (node (node (lf 1417349) (lf 3211553) (lf 1417349) (lf 1417349)) (node (lf 102816082665643) (lf 138554572243056) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595480224) (lf 6778806339)) (node (node (lf 6641530511650192507012) (lf 11275378728) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62126769446957) (lf 468414498119122952) (lf 136905372803273)) (node (node (lf 4093911069) (lf 12080783412) (lf 4093911069) (lf 4093911069)) (lf 8120639529) (lf 14027448519) (lf 9298240007367613317292)) (node (node (lf 55528088969251) (lf 105565599039546) (lf 55528088969251) (lf 55528088969251)) (lf 95509714830349899919622172) (lf 999917878962077846) (lf 141303956054201)))) (node (node (node (node (lf 1597573) (lf 141304224751809) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 138551351017536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808193998979228) (lf 50033282596890)) (node (node (lf 139273) (lf 3195205) (lf 139273) (lf 139273)) (lf 4094042157) (lf 55531042021443) (lf 129757943210180)) (node (node (lf 31338296188951) (lf 15704563818) (lf 31338296188951) (lf 31338296188951)) (lf 3557187619) (lf 12175328513094859710530) (lf 130857723322538)) (node (node (lf 4228112407) (lf 16107315312) (lf 4228112407) (lf 4228112407)) (lf 136902151184537) (lf 101553901283135817486237712) (lf 131957436039342))) (node (node (node (lf 1613957) (lf 3211529) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 136353669906516) (lf 1384489) (lf 1384489)) (lf 105565935583406) (lf 138553096503452)) (node (node (lf 3422773267) (lf 3162451) (lf 3422773267) (lf 3422773267)) (lf 1433647) (lf 125908377247941) (lf 60480119423014)) (node (node (lf 119309428007061) (lf 12482723847) (lf 119309428007061) (lf 119309428007061)) (lf 270246767524872212) (lf 5436448843) (lf 62129722662957)) (node (node (lf 53328528793625) (lf 131951596797976) (lf 53328528793625) (lf 53328528793625)) (lf 279255615845777434) (lf 6107586579) (lf 132507057856689))) (node (node (node (lf 6198790635083801870468) (lf 3195157) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521225897) (lf 15704342624) (lf 128105521225897) (lf 128105521225897)) (lf 106115691323553) (lf 122610245099727)) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11745452199) (lf 118211393167559) (lf 66527500738633)) (node (node (lf 120407194820755) (lf 15704342535) (lf 120407194820755) (lf 120407194820755)) (lf 30789681332246) (lf 1695823) (lf 139104127639725)) (node (node (lf 6644080675) (lf 102266661453876) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 47834326425623) (lf 6577340466))) (node (node (node (lf 918828892453732484) (lf 3227941) (lf 918828892453732484) (lf 918828892453732484)) (lf 129205167038635) (lf 4765294659) (lf 811043)) (node (node (lf 1677910035) (lf 12483338298) (lf 1677910035) (lf 1677910035)) (lf 91882494649641645491191824) (lf 110514274869385) (lf 1117024664621449416)) (node (node (lf 12684861595) (lf 12886089792) (lf 12684861595) (lf 12684861595)) (lf 66524816023605) (lf 14966972619) (lf 62129856929871)) (node (node (lf 55528894308389) (lf 119859250413626) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187741) (lf 136903762043081) (lf 1024108)))) (node (node (node (node (lf 1335443) (lf 141304157634752) (lf 1335443) (lf 1335443)) (node (lf 2751782947) (lf 13422559304) (lf 2751782947) (lf 2751782947)) (lf 4362592303) (lf 14698504347)) (node (node (lf 1187977) (lf 3211591) (lf 1187977) (lf 1187977)) (lf 7315365933) (lf 55531042086981) (lf 129757741613220)) (node (node (lf 252219172996694024) (lf 16644087928) (lf 252219172996694024) (lf 252219172996694024)) (lf 417811) (lf 129206509478091) (lf 1941613)) (node (node (lf 10805829783) (lf 16912621692) (lf 10805829783) (lf 10805829783)) (lf 1116998273120764056) (lf 132505178579145) (lf 62129856946257))) (node (node (node (lf 319495) (lf 3195149) (lf 319495) (lf 319495)) (node (lf 2066251531580122365960) (lf 125358687682646) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 1581121) (lf 6510338139)) (node (node (lf 10403111059) (lf 3342675) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 8412670172896167501956) (lf 8121032805)) (node (node (lf 7969822186296669536392) (lf 13422362631) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366442524820) (lf 7315529805) (lf 68726792429613)) (node (node (lf 53330676293657) (lf 102265856147496) (lf 53330676293657) (lf 53330676293657)) (lf 105015911211163) (lf 5704925252) (lf 141303419314353))) (node (node (node (lf 368645) (lf 3211543) (lf 368645) (lf 368645)) (node (lf 8560118005452542083208) (lf 128658162139236) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557105825) (lf 53332689952801)) (node (node (lf 117108257235091) (lf 1106053) (lf 117108257235091) (lf 117108257235091)) (lf 16040452263) (lf 963883583378350214) (lf 66528037642281)) (node (node (lf 981871590655615122) (lf 16643981319) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362543157) (lf 7449747535) (lf 139104396091597)) (node (node (lf 3615787041520735256611) (lf 117659824472116) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738221977645) (lf 47834259308566) (lf 17249018089))) (node (node (node (lf 9961593105864873607174) (lf 3309867) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167022243) (lf 5033746499) (lf 59930162520133)) (node (node (lf 5838725143) (lf 13422862408) (lf 5838725143) (lf 5838725143)) (lf 106114751783081) (lf 128107668906181) (lf 1117024664621220008)) (node (node (lf 1319069) (lf 14228267092) (lf 1319069) (lf 1319069)) (lf 35737953443865) (lf 16040845519) (lf 7584211023)) (node (node (lf 88255274414894044026257412) (lf 131953878499386) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100906021045) (lf 119311307448473) (lf 17249050861))))) (node (node (node (node (node (lf 548871) (lf 7449862207) (lf 548871) (lf 548871)) (node (lf 125905692565667) (lf 117660629778496) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472885) (lf 1117012018962530456)) (node (node (lf 1433735) (lf 3309873) (lf 1433735) (lf 1433735)) (lf 1053944579064422562) (lf 13624713411) (lf 486445941139456036)) (node (node (lf 118208171532435) (lf 14630469637) (lf 118208171532435) (lf 118208171532435)) (lf 132504104607913) (lf 8560262138234951729288) (lf 495455339820105802)) (node (node (lf 2214846491) (lf 786449) (lf 2214846491) (lf 2214846491)) (lf 106115288703129) (lf 62127843434569) (lf 7449960495))) (node (node (node (lf 73733) (lf 3195139) (lf 73733) (lf 73733)) (node (lf 319523) (lf 138551887888456) (lf 319523) (lf 319523)) (lf 516155) (lf 16980336845)) (node (node (lf 1543675923) (lf 3244363) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 125907571876035) (lf 7449894983)) (node (node (lf 88520954929289) (lf 1187975) (lf 88520954929289) (lf 88520954929289)) (lf 29140480991253) (lf 129206509461699) (lf 68726792478821)) (node (node (lf 14966579355) (lf 109961363914776) (lf 14966579355) (lf 14966579355)) (lf 34638710399003) (lf 6107603027) (lf 508967238012370992))) (node (node (node (lf 1630343) (lf 3162383) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 14630518874) (lf 97318121824421) (lf 97318121824421)) (lf 292768064666533920) (lf 6510338079)) (node (node (lf 46731190509587) (lf 3195245) (lf 46731190509587) (lf 46731190509587)) (lf 7449468967) (lf 5302198343) (lf 7584161833)) (node (node (lf 10404224882845128286226) (lf 14362402902) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228325399) (lf 15906480331) (lf 139104396091627)) (node (node (lf 106113677910169) (lf 119858042454056) (lf 106113677910169) (lf 106113677910169)) (lf 104466155389082) (lf 14564368581) (lf 8892402629997261095088))) (node (node (node (lf 1286289) (lf 3244315) (lf 1286289) (lf 1286289)) (node (lf 58827831861283) (lf 136355146301546) (lf 58827831861283) (lf 58827831861283)) (lf 7121298999747529801888) (lf 6510215200)) (node (node (lf 117108525703317) (lf 10200743941) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688745) (lf 44535120453641) (lf 136904835899593)) (node (node (lf 1946378261) (lf 11274616849) (lf 1946378261) (lf 1946378261)) (lf 4362543129) (lf 7449731143) (lf 9298240007368016167084)) (node (node (lf 1351717) (lf 131953475846196) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 14967038151) (lf 16711884985)))) (node (node (node (node (lf 9518817198302440767492) (lf 7382745150) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 128655746220096) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971869) (lf 51683154083914)) (node (node (lf 1695919) (lf 3309885) (lf 1695919) (lf 1695919)) (lf 4094009387) (lf 46734143692867) (lf 130307766132933)) (node (node (lf 1253401) (lf 15301640197) (lf 1253401) (lf 1253401)) (lf 8855301943827497287824) (lf 58829979623499) (lf 130307900137643)) (node (node (lf 2080595991) (lf 15704342545) (lf 2080595991) (lf 2080595991)) (lf 136901614280857) (lf 62128917192781) (lf 132507192090799))) (node (node (node (lf 1122437) (lf 3326211) (lf 1122437) (lf 1122437)) (node (lf 92370185240710) (lf 125358553464916) (lf 92370185240710) (lf 92370185240710)) (lf 516127) (lf 138553096569036)) (node (node (lf 1812127763) (lf 3178833) (lf 1812127763) (lf 1812127763)) (lf 15906218149) (lf 117111747322053) (lf 60480119652422)) (node (node (lf 101715631349909) (lf 11275395112) (lf 101715631349909) (lf 101715631349909)) (lf 270246767524986900) (lf 1053955576194228418) (lf 68726792478765)) (node (node (lf 8191210140627843104918) (lf 10201333784) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205636650) (lf 5839151171) (lf 132507192074417))) (node (node (node (lf 79791760533807327459983364) (lf 3293455) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104984289445) (lf 136354072559706) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744829) (lf 6376054863)) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 98530627489893313900199942) (lf 66528037642341)) (node (node (lf 120407060603027) (lf 1106016) (lf 120407060603027) (lf 120407060603027)) (lf 4228177943) (lf 1679557) (lf 130307900350669)) (node (node (lf 1335331) (lf 131952670539816) (lf 1335331) (lf 1335331)) (lf 35738222026781) (lf 1761367) (lf 811091))) (node (node (node (lf 1417373) (lf 3277089) (lf 1417373) (lf 1417373)) (node (lf 129204361732267) (lf 138555109113976) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933327044768) (lf 6778806307)) (node (node (lf 7822122132367603810436) (lf 12080021509) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62126769446953) (lf 468418346611163144) (lf 136905372803241)) (node (node (lf 4093878293) (lf 12482723857) (lf 4093878293) (lf 4093878293)) (lf 8120639513) (lf 14966989007) (lf 1957999)) (node (node (lf 55528894275619) (lf 109963645616186) (lf 55528894275619) (lf 55528894275619)) (lf 95509714816837451367415836) (lf 119311441764553) (lf 136904835801273)))) (node (node (node (node (lf 1204359) (lf 141304224686273) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 116561655005256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1564735) (lf 423388398255423514)) (node (node (lf 270353) (lf 3227973) (lf 270353) (lf 270353)) (lf 7315267629) (lf 46734412161093) (lf 129757943210148)) (node (node (lf 18143619751945) (lf 16107044869) (lf 18143619751945) (lf 18143619751945)) (lf 3557187603) (lf 12175328519692063703115) (lf 1071986469458493610)) (node (node (lf 6375596055) (lf 16643981329) (lf 6375596055) (lf 6375596055)) (lf 136901614182553) (lf 114912858317001) (lf 131407344681134))) (node (node (node (lf 1105927) (lf 3227913) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 138552693194836) (lf 26940786663461) (lf 26940786663461)) (lf 105565935583390) (lf 138552693850268)) (node (node (lf 3025491222364862709779) (lf 3195219) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288719403) (lf 7822338331541218279556) (lf 60479716769830)) (node (node (lf 6789122479188201341064) (lf 12483354682) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 5167996997) (lf 68727060930637)) (node (node (lf 53330676293663) (lf 136349643374616) (lf 53330676293663) (lf 53330676293663)) (lf 105016045559979) (lf 102157552558725185994768402) (lf 141303419347121))) (node (node (node (lf 7379382255801213173892) (lf 3227925) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 16107044960) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744817) (lf 122610245099679)) (node (node (lf 83418980840616371454885892) (lf 57349) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819226795) (lf 118211393151171) (lf 66527500738601)) (node (node (lf 120409073901723) (lf 15704580202) (lf 120409073901723) (lf 120409073901723)) (lf 34088618868758) (lf 5436465227) (lf 139104396091621)) (node (node (lf 2886000675) (lf 105565196386356) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 52232641372183) (lf 2040023))) (node (node (node (lf 385031) (lf 3309861) (lf 385031) (lf 385031)) (lf 102816082649251) (lf 5033730115) (lf 7181459523)) (node (node (lf 2080579607) (lf 12885426181) (lf 2080579607) (lf 2080579607)) (lf 91882494649641645356941328) (lf 119311039013061) (lf 1117024664621449384)) (node (node (lf 1286299) (lf 13422362641) (lf 1286299) (lf 1286299)) (lf 31339638497305) (lf 16040714443) (lf 925807)) (node (node (lf 55528894341157) (lf 12483035194) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472891) (lf 119311441666201) (lf 8389492796)))) (node (node (node (node (lf 1597587) (lf 141304157569216) (lf 1597587) (lf 1597587)) (node (lf 2751782947) (lf 125357748158536) (lf 2751782947) (lf 2751782947)) (lf 4362592287) (lf 122060489179290)) (node (node (lf 1319057) (lf 3227975) (lf 1319057) (lf 1319057)) (lf 11879686315) (lf 97926090784102505085681668) (lf 1062977070777794724)) (node (node (lf 252219172996677640) (lf 16912449541) (lf 252219172996677640) (lf 252219172996677640)) (lf 3959840803) (lf 120410282221763) (lf 62129722712165)) (node (node (lf 12819112095) (lf 92369177608216) (lf 12819112095) (lf 12819112095)) (lf 1116994424494424216) (lf 941365585509941392) (lf 62129856716849))) (node (node (node (lf 581639) (lf 3244301) (lf 581639) (lf 581639)) (node (lf 3837174995301750325284) (lf 128657222615126) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 35738356162593) (lf 53332690001999)) (node (node (lf 84672462880915) (lf 3277151) (lf 84672462880915) (lf 84672462880915)) (lf 3154468903) (lf 1630279) (lf 7047258185)) (node (node (lf 7969822190145161576584) (lf 13422878792) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167217803412) (lf 7315497029) (lf 110016382146554406048989228)) (node (node (lf 87045020344130017658339344) (lf 105564391079976) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 104466222637226) (lf 5704925204) (lf 132506789224625))) (node (node (node (lf 368669) (lf 3227927) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 131956697071716) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728433) (lf 6510329936)) (node (node (lf 99516339626131) (lf 139269) (lf 99516339626131) (lf 99516339626131)) (lf 16040583343) (lf 963883583311200390) (lf 66527500509225)) (node (node (lf 981886983952629915) (lf 16644104312) (lf 981886983952629915) (lf 981886983952629915)) (lf 3825639465) (lf 5302214727) (lf 139104396091565)) (node (node (lf 11208532131) (lf 119858847760436) (lf 11208532131) (lf 11208532131)) (lf 35738221977629) (lf 51682885550102) (lf 17249018073))) (node (node (node (lf 1302673) (lf 3178801) (lf 1302673) (lf 1302673)) (lf 837765199746654370) (lf 5570617411) (lf 55531981545509)) (node (node (lf 84023517438318590189256710) (lf 14227767301) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132504104607919) (lf 128106595131529) (lf 1925227)) (node (node (lf 12684861589) (lf 14362001425) (lf 12684861589) (lf 12684861589)) (lf 66524816023593) (lf 8781650092566125297862) (lf 7584210991)) (node (node (lf 95119098552483) (lf 136351925076026) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021037) (lf 136903762026649) (lf 141304224653501))))) (node (node (node (node (node (lf 286739) (lf 901214) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 119859653066816) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472877) (lf 1117012018828214424)) (node (node (lf 1695879) (lf 3178813) (lf 1695879) (lf 1695879)) (lf 1417261) (lf 13624729795) (lf 468429893160960036)) (node (node (lf 711652314142883974) (lf 14630821978) (lf 711652314142883974) (lf 711652314142883974)) (lf 7084346957107568115856) (lf 8560262142083443769480) (lf 495455339820105770)) (node (node (lf 2214846487) (lf 1187936) (lf 2214846487) (lf 2214846487)) (lf 136902151184565) (lf 62128917192783) (lf 909391))) (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (node (lf 385063) (lf 117661971955796) (lf 385063) (lf 385063)) (lf 4228341807) (lf 16980336797)) (node (node (lf 1812111379) (lf 3260747) (lf 1812111379) (lf 1812111379)) (lf 12685025453) (lf 117111747289283) (lf 7449894951)) (node (node (lf 119307817394327) (lf 10200743943) (lf 119307817394327) (lf 119307817394327)) (lf 31339638464533) (lf 129207314800843) (lf 59930565189709)) (node (node (lf 12819095703) (lf 116558433779736) (lf 12819095703) (lf 12819095703)) (lf 33539064487963) (lf 5704933443) (lf 508966138500743216))) (node (node (node (lf 1122313) (lf 3211535) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 125358956118106) (lf 128104447402149) (lf 128104447402149)) (lf 292768064398032928) (lf 6376087639)) (node (node (lf 46732801122323) (lf 3244397) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 5839069255) (lf 8121032777)) (node (node (lf 10404368998033204142098) (lf 14630469639) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228276263) (lf 14027432133) (lf 132507057873101)) (node (node (lf 106113677893785) (lf 11275075624) (lf 106113677893785) (lf 106113677893785)) (lf 1548349) (lf 14564368533) (lf 9445818464107209818288))) (node (node (node (lf 1417361) (lf 3277083) (lf 1417361) (lf 1417361)) (node (lf 10994520702001000833058) (lf 138554169589866) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545776) (lf 827491)) (node (node (lf 117110136316053) (lf 10201636888) (lf 117110136316053) (lf 117110136316053)) (lf 35737416605737) (lf 44535120437257) (lf 136904835899561)) (node (node (lf 4093878299) (lf 11275477032) (lf 4093878299) (lf 4093878299)) (lf 8120705081) (lf 7449862223) (lf 8855504637150434525356)) (node (node (lf 24741763391523) (lf 136351522422836) (lf 24741763391523) (lf 24741763391523)) (lf 68723570810909) (lf 14967038103) (lf 141303956185305)))) (node (node (node (node (lf 1204357) (lf 7382745150) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 131954281152576) (lf 125906229502117) (lf 125906229502117)) (lf 7084401006900703232156) (lf 51683154083866)) (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315234859) (lf 55530236715075) (lf 130307766132901)) (node (node (lf 18143619768341) (lf 15301910628) (lf 18143619768341) (lf 18143619768341)) (lf 434227) (lf 58829979607107) (lf 131407411765419)) (node (node (lf 4228112411) (lf 15704662122) (lf 4228112411) (lf 4228112411)) (lf 106115288604825) (lf 62128917192777) (lf 131957436268750))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 95668787273862) (lf 128657088397396) (lf 95668787273862) (lf 95668787273862)) (lf 106115691405487) (lf 119860996178076)) (node (node (lf 3422740499) (lf 3211601) (lf 3422740499) (lf 3422740499)) (lf 15906349229) (lf 125907840344261) (lf 60480119652390)) (node (node (lf 119307817394325) (lf 12080021511) (lf 119307817394325) (lf 119307817394325)) (lf 252230719546621972) (lf 1053962173398221003) (lf 68727060930661)) (node (node (lf 1318945) (lf 125354526933016) (lf 1318945) (lf 1318945)) (lf 279256166205636634) (lf 5839151123) (lf 141303419363537))) (node (node (node (lf 79791760605864921497911300) (lf 3326223) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160357) (lf 138553095848026) (lf 128105521160357) (lf 128105521160357)) (lf 106115691389105) (lf 6376054815)) (node (node (lf 46732801187861) (lf 3252619) (lf 46732801187861) (lf 46732801187861)) (lf 12819243183) (lf 113812943986883) (lf 62129454227529)) (node (node (lf 120409073885339) (lf 15301640199) (lf 120409073885339) (lf 120409073885339)) (lf 34088618967078) (lf 15906480325) (lf 130307900350637)) (node (node (lf 2617548835) (lf 136350717116456) (lf 2617548835) (lf 2617548835)) (lf 68723839311931) (lf 52232641470535) (lf 811059))) (node (node (node (lf 1679517) (lf 3178789) (lf 1679517) (lf 1679517)) (lf 102815948431523) (lf 9445602263833815416992) (lf 876643)) (node (node (lf 7822230220957683957892) (lf 12080685108) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 91880723694654925561987088) (lf 468418346611146760) (lf 132506789159081)) (node (node (lf 10805813403) (lf 12483436602) (lf 10805813403) (lf 10805813403)) (lf 35737953542185) (lf 16040730831) (lf 7584211051)) (node (node (lf 29140078370853) (lf 116560715481146) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187765) (lf 136903762043093) (lf 1153058409375531192)))) (node (node (node (node (lf 1335431) (lf 141303956250817) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 117661166649416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4362592315) (lf 14967070923)) (node (node (lf 401425) (lf 3293509) (lf 401425) (lf 401425)) (lf 4094009381) (lf 55530505183301) (lf 1062977070777794724)) (node (node (lf 252219172996694036) (lf 16107217008) (lf 252219172996694036) (lf 252219172996694036)) (lf 483379) (lf 113813212455107) (lf 129758144315562)) (node (node (lf 6375858207) (lf 16644186232) (lf 6375858207) (lf 6375858207)) (lf 864792845361676440) (lf 132505178595533) (lf 1974385))) (node (node (node (lf 73735) (lf 3326217) (lf 73735) (lf 73735)) (node (lf 31338833174565) (lf 119861129461846) (lf 31338833174565) (lf 31338833174565)) (lf 105565935485086) (lf 1826911)) (node (node (lf 10134659219) (lf 3227987) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 8412634141899923931268) (lf 1908841)) (node (node (lf 7969714099905612644488) (lf 12885426183) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996881045) (lf 7315497035) (lf 68727060930605)) (node (node (lf 53328528777241) (lf 138548666662936) (lf 53328528777241) (lf 53328528777241)) (lf 105016045559963) (lf 1744981) (lf 132507057660081))) (node (node (node (lf 7379454313395251101828) (lf 3277077) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 16643981408) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744801) (lf 122610177917086)) (node (node (lf 86321931657363) (lf 1105925) (lf 86321931657363) (lf 86321931657363)) (lf 16040452267) (lf 927851487757353094) (lf 57731139051561)) (node (node (lf 120409073868947) (lf 16107044871) (lf 120409073868947) (lf 120409073868947)) (lf 34088216215574) (lf 5436465223) (lf 132507057823949)) (node (node (lf 3422871587) (lf 109963242962996) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 51682885648454) (lf 2031830))) (node (node (node (lf 647175) (lf 3195179) (lf 647175) (lf 647175)) (lf 129204361715875) (lf 5570601027) (lf 7181459491)) (node (node (lf 5838675991) (lf 12885991488) (lf 5838675991) (lf 5838675991)) (lf 97318524526761) (lf 128107132035269) (lf 1080992018976014504)) (node (node (lf 10805813397) (lf 13422960712) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 14966972615) (lf 7584211023)) (node (node (lf 88253503491431971867082756) (lf 125356808634426) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665325) (lf 136903762043033) (lf 1024060)))) (node (node (node (node (lf 1597603) (lf 141303889133760) (lf 1597603) (lf 1597603)) (node (lf 3154452519) (lf 128656283091016) (lf 3154452519) (lf 3154452519)) (lf 532543) (lf 14698586317)) (node (node (lf 1450129) (lf 3342663) (lf 1450129) (lf 1450129)) (lf 11611234469) (lf 97926681079912863791333380) (lf 7047241767)) (node (node (lf 88520954929301) (lf 16912523388) (lf 88520954929301) (lf 88520954929301)) (lf 3959840787) (lf 129206375243971) (lf 68727060930667)) (node (node (lf 14966595743) (lf 98966247473176) (lf 14966595743) (lf 14966595743)) (lf 1116998273120665752) (lf 1080978823360118928) (lf 508967238281003088))) (node (node (node (lf 1122439) (lf 3260685) (lf 1122439) (lf 1122439)) (node (lf 3837174991453258285064) (lf 131955757547606) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738222010401) (lf 6510338135)) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (lf 4228243499) (lf 47833655337027) (lf 7047258153)) (node (node (lf 7969822190145161560200) (lf 14227767303) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366241058964) (lf 14027432139) (lf 110016824881924623630434348)) (node (node (lf 87046200935750735069642768) (lf 109962437656616) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 104466222637210) (lf 46734747664404) (lf 141303419117745))) (node (node (node (lf 630813) (lf 3277079) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 136354743648356) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728417) (lf 6510329888)) (node (node (lf 117108525670547) (lf 1187845) (lf 117108525670547) (lf 117108525670547)) (lf 8781505959783715651750) (lf 1646665) (lf 136905372803301)) (node (node (lf 981886983818403986) (lf 16912449543) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825639449) (lf 6375989323) (lf 139104127590605)) (node (node (lf 11476967587) (lf 12080382004) (lf 11476967587) (lf 11476967587)) (lf 68723839311925) (lf 423386199232135190) (lf 17249018041))) (node (node (node (lf 1433745) (lf 3211569) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 6644359235) (lf 59930430971973)) (node (node (lf 87421443301523) (lf 14228168788) (lf 87421443301523) (lf 87421443301523)) (lf 106114751766697) (lf 8560262142083443769540) (lf 59930565173323)) (node (node (lf 1286293) (lf 14362484822) (lf 1286293) (lf 1286293)) (lf 66524816023577) (lf 1712209) (lf 909419)) (node (node (lf 99517145063587) (lf 138550948364346) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021021) (lf 136903761928345) (lf 17249050813))))))
set_option maxRecDepth 524288 in
private def p2464817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f8607b85da97bf03dc1a94bdd8b1e1e7a5edc30f06a12f6638587070a6e14425ebc77f17052f5639287f297a703241964bd1879211125e7c37306220f2419548399072018a5e6c71f0fe52f2e2d18bc9819a16f25e3c6d317752a06540883a978b0c544114aa1882a0ef2411c82315412f0e20a83c708d52f0626385d6977f0f7c3fb4bbd819a0cb25ddc4990d05228646888a0977312142a084b8976f20545da8629162d2ed6401862b160d2c5e2048b169767152c2a386929763150c2954baf8a9a12d25d6c54d09712eae35c8a3a97532e8c5d3c76115592e965d1875d15592e8e401840715592e86024811c973f1af435f89be973b066c0d3846a955b189c5564b9b89aa12225ccc40506752e5e31b880a972b12ac0104b9382f62c1a5c8c30508cd2e3e16d825c971b08a412d4b8b8e361a4a5c4c42516852e1e488872512192e1615580729707107c4044b818eea20325bfcb331201044e08989190faa24041a28b4312112df61de825f04ba077c1698230822724640898b2911d92dee31f8b53883e202a575c20d04b5044e089800111ca0e345bd8aeb16a52dee2fe8b5295d7237c01180e715d60cec5bcc2ab06792dde35b86df00b1000607b800096eb08643594b73841a1b8c34a488991a622225b5c75d0816200a58dc40d08162c6a5a5c66f0d822cee26386ac800300045b5891906f22ca2460c20d0dc61d0c34a40038ab22d2a000cb6b123223b400088c111ea0db446f8027004a008c00188e9023a0e0c0d78b3b123a1014401846f0676154417f817f00e52cee0d78b6b12320db400188e911ea2cec4048775122a2c945b6c3c70fed2c961c18b24967700a40128415069a109447883ef08d611a4170838316752c6e3ad807280032dac48c890101e200ac0138b6d11ea000448e8815121224543ba86c116260d3435786b3100e2c6c3e684bd0c6e23e42df85eb0bda23f258dc02b004a1b645b24b198056009c2e148dd87de0ce2001c221163500065b5891906da23d407a88ed0002000c1a68425163623c447483ef07060ce458c820d00b32c2c486400380b60164001880911ba1e243bf8845108e208c413888710ee09a43fb83e9062e0eca5b8c383060a11925b6cb6b16d92dbe20f8b1296db2464460c36d004e009408e81bb1211213e460882f80f620bc4274b6b81ee044a5b4c1570c392d9e3c3880696cb163c2774b638eae01ca5b0c6431019000607b800096bf12c43494b5d8eb61f2a583c75b160d2d6e3ba8b598cce1ab25abc4c716ab199c3584b53966623f2595c029004e2caa58cc6bb16312d4616c808e969f12f43564001800224025a6c6430cc62d2e2ad8806960f1d74039400180022d2c1b68b068d6b1dfc35a486191a221825a5c027004a04725a4c1ab086d2d1e405856710112d1603d8147108e218e4698862968718fc4054b418c7e2cfe3ba8806967b1dec4034b3b847623a259cc3fb077d2cce015802716652cde33786ae966b12cc0394b338b4616fa598c3cf0fed2cbe32985270c392cb63b0807296332c4448641138faa2402000c0010226107c47a8415028200a40138349084a23c45468b1895ef00ac0138af696570c441974b298052009c587c30f065d00065878113031a0002593c63b10152c6e3648029004a08fa000c05900020d3c18b814510c6209c42388dd91ba235440588090ace2c6a592c30508dd2c8e1c18338964314a430e4b1b8f1201ea587cb0f069a2c6a58fc391163b0c1412e4b1b8d46202258cc32f11d92c5e2038072962b00a4013832e961f0884089834b069a23a40148027161e2c2c589890d122a20243bf89110e861a54197820d11d92c3e5858b0f16271dd44044b0b8cce2c2a588c20d06712c3e48a86e312192c36397890c961700ac0148686961313143564b078faa2462582c4b10a112c0e3a58802960300a4012824295ff132c2eb85670d592bf6424889d919e227257dc77f10112be626585d695ef16942df4af5880a11ba579c40510052bc64338879919a21e2577c31107aa0caa576c30f06ba0cba575c5cb06760604574c54d00e52b9e24c868695cb199c3424ae38e6a1cdc0314ae1880201ca56fc5a50fa52b7615a826695b72284468889095b31a6434a854f0eb201ca56bc6990d2a153c25a4ad584f61c62569c6690e3a1c1a28cc14f02ae0554569802104de09d40398519011d2b4e0a781550a3a148c039826b011d2b46294827b00412b3e334870a959b08843574acb81f603e45634ac9935a03344ef4ac7844a089c541ca8300192b161dd861c958702fc2de4ac182920efa55fc1e50d352af605f832e957706041df4ab981ee0d4255bc4990b752ad6110834e956715443884ab1904a0032557c69b0d261b9c1084a99801a07d454c4aad8c4a01ca555c7130e320abc2a280729553211c553c063154b209c41d4aa38ede1aba550c82100192a7e2948716953b033c54dc00d1533018c41088d110712a5e366868495272a4c4224a95897a1222549c8d111592a4615183bc951f1d4c3a88072951b0fbc1df4a8b884a2022544c3df0fe92a1e24c8a1a950b133c2918488950701ec41288d3108d2a064138a7f908e01ea53ec4850e2129ee07085ca94f307fc19e4a7781ce172a53ac6c113c929ce3608a3094e30d841b389d494df29bc52f86b914d129be35d86c114b9) (q (ReplayFast.packedGroup 6 0x1b94373897712ce131c11086b2987b1fcc38d872f19b12b464bf8ad118912e560f98aec95eb199c35f8c6095a325fc57a899b1786264c56880a1013e02743f987f70e360f1c3e3876d1012105420f8c6e960b10546464ad193362f0c4c9806500d22b4420a841f084a25cc4b78635160a1fcc3fb83c70e36316c04f809d013601fc03388e3124a0efc1de861b02ae2e544c586670e4a263c388827b0eda1eac11886af0442259c5b8821704b12e5603f88e3124a020461e87950f5609ec5ca8692987b028404f87c50e221b8c4c78967186f19bc3bf8acc95a331f4078899b00ca01a431a8bc31326316c61e80a1013e24940408b050fe61fdc404871b078e1db43bf87c5131e1c44389861b0a522b442e385eb097a135c3778c3f186d2b4629488e3124a02f4568802112de077c642833f12d531f64cd87d918b60194471892500d218d440d8c7d0fe61fdc404835506a21c6c1e3876d0efe08841878317131e259c4b5896f0e221c4c1c18ad101c20cea57ac97f1786264c62d807f00fa18844bd8af517fe25cc21b841f17ae263c3a28cdd0ffe33941a88809061e0c5c3b6896b12de1c4430d8b3899cb316c490809111be20243b687870e221c4c30d8261077e25bc18b83b310160d3c0c880ad0d4e2b1c2d387d299bb2ffc4b9841f19b92ffe40a8bff19b92bd604f809d06b20d9c1b0897312d6205457a4cdd99a6202266cc693131530d60788bda960b1aec363898b12ee17b45824bc398b633644c38c350bda25dc2c786210be2258c33281bb12e6266c3cb87d9013e027440c87750fee2f0c4044cd98f2e01fc040897b19ba261c3c9877519ca263c4048c5b082a109420f896f12e62ffc1fa87fb19b133963ba86c11242024446f866f183e1abc40481970c860d1c3e985a70b522b1a671c0cd0b8533863b6871299bf0e3c2324c35986a33764cd879700fe02043c9877518b62f343f987f710122a2c4c7871b078e10544b78cd98e22186c1df4c358d82316c61e8921013a026c04888df0c42261c4bd8c350bd612f43ba86ad0d661f343388809167e16f42168643017e2b1c09b80c312c530d6078809f013a1dd466e8809082a109420f896f12e6337c1fa896b08ca3364187838f186a0d4a66fc09f013a0fec232838519b1337604f809d06b20d9c1b0897312d610142328cdb882a202266cc07d124a335e0838cd581760efa664c76f131d316e4c1898718b632ec4c94cc38142026c49280810a0e142425184dc98b733244c3898318b633244c38983102a330a62dc63b10162d4c5ff89729887028404f807f0102316c62187ca99a7028404f876d0f8e1d143bf898e97ff027c04e8bfe99a30c3c667c5ab199b199c3e94ccb8d722d6a664c06500d218ca663c049047d2c1635b86c7160933163b68808960b2c144bb4cc392e6330631d8b52997f16ac31c85d6960b028404d8b04997b18ec6254cbb8eea32b265bc48b096232dc4bb4cb9983e264a65bc6c3196b131c659c58f09d132c63ed8802995f1b845af4cad8c76201a655c419101132a620a8b12994f16ac3238c26994b027c04e838715e9328e1e38802994319a43424c9f869a1aca424c84900f532761d587010fa5326e2d58639178132662d58639184d325e3718966992b16ac2ec4c938b5618e42ec4c0b803a055c6054c918a0225da647c7f313353236078835099171cbc3414c898e361a52642c3d50fed315e1108352987f1b84333898a987b30fc61e8c57133618dc6428c87967e264a642c0a1013e201c3f9876d0e361f1a63bc0a1013e31da641c72f0fe532063e786ae987b30f46244c7f8f261c4261ec08100fa195c30c8c570c6e1f6440d8c7f08a211644058425187931fe62b899b0c6e027c04e880b0fee10541e3846498fb027404d835906c20db44b589630be231ee073813e98f3027c04e8c4508d931de3e58c758e361fca62bcc57010201f4310865698e71dbc638c66f0d5931be235897298db0c3c1954c6b8e36200a634c4bd1841317e05f8c5e98cf038419f4c65873e0cf2631c39901ce0e7a62fc48b0b9531760f98ae498af310431b806900ca18bc30b8c57132631743a280a1013e317c62c87c698c307cc3434c5f98be1d143d5871098bf316462d4c5d981a263a62dc0a1013e1f243fd87c498b31db44034c578c6e2cfa62ac71b0d05314e2668afd00f531466168972989f03341974c4d8cce2b32625c58f0cb931263ea8996988f07cc1954c45882a202a621c7450f29310603480650c6930fe040807d0cb130f61df896e98770f241d74c39897a175a61bc6b1186b08844b34c338b462f02618c5a3184d30be05f8c04985b06ec32f4c2b897a1402614c5a30bb1309e07b85d8984b1db43e24c238b4616ea610c76d0d59307e3b88806983b19a438e8684983712642df4c198da62b9a60bc63f181930560d9866298270c5c608c5a30fa5303e31d8c0d8efe201a605c52d0c3930263bf86ac980f18fc4034c058b4616f25b2c49916c9300e07b8c01862e0d425ffc415084a11ac5fec3f512dd2fee3bf86ae97f3039c19f4bf7892e1a0a5fac31f0fa52fce11086b097e302fc2e14bef8b4e16a454d4bed8cd21c9c24d868297d712642e14be98e4a1fd25f3c3170fa52f9620f834e956319a438e86cd0d0520964698824904f209c2498ab097c706e4554caa900f5) (ReplayFast.packedGroup 6 0x28d2699c3610eea34ac1878809085a10ac69d4d2b844a19cc3574d1d8dd217d402881c71a3a1422691c97b11fe0f1c1fa83f307e20cac6998a3498d71f544bd88ff18d60c1417f8a310eea348c40c4c6b8dd234144ec830f0faa28cc1b08c6b12f623fc6958a3119aa0f1c1f983f106561d9403981e51a6b12bc34b4d2b8faa25ec6958797103134ce03981e5095e1fd438d869698d717d4028813b027a02fc231832f03ca097a440c97b11fe28b44408c6b14620c1437784671a630f1c1fa83f307e228d4039859b0fea1c6c3e54c6b8eea34d451a83f508ce0b8463587a09a4f347c1df4881910234846938d3114620c145188815146a25ec5b68cd49527164c549807a9a6328b4333897b11fe1dd467c82191a620b8417f87a10e5e28d4691cd23145534c6516897b04ae0794342872f146a34ae1fa8cd49a4f25ec47f86ef14621dd4515881907ea335417f8d23955a32b45144cd784f60ef266ac3bf1a3e11925bec637100d22065168abd144e23fc2fa8051027a07144408d2b146a349c69948818bea014409e894108c6117c44086ef16f922062fa8051027a118c21d897911fa28c43ba866709be08cc69187310e6633e45ad8219044e12f412a81e50d0e122c239849d0a0222542bf88cf0f4a22041774abd944e08cc4a0897911fa24fc4bd88ff01e2335c33c86e91a0a276418787d514662af41b0835106a610b42158219044a33544d38d37146a34c41708d3b060a28c269dc7750f421e9439b800300f6211c4698d39907621c457181f901920cba698c46704ae34a61e38d0983ca0caa66ac6e9020617d4028810104ba096c17d8201011e00842698d08957b1ba468289d9061e03c455e89a706be0d4c10c8d291282335408381a1077d2af668289d90dd217d402887d514660d8418783530432097412d846303ca2af409f4d2f894a1a4a694c3c708ba34ba66bc94112f628b43338d211466335c69489a706da34dc51a8d3914620c14698846703360fcc0e44d398eea34d269bc3f508d233540cd81069a6b1cbc3d087f505c20f1c2334d3394620c14377846704be09741f783f103ba085a695c0510bea25044bd88ff07ea119c23482fb05fe071c047807309a6165428084a11759335e5168d211466199c4a08d29134e0db46958a3119ae34c637783051a1a11943b683c707de1abc40489d904320d1c697c32b03ca095a66bc19b08be335a695c7751a5634b66418a349a5728ac1fa894112f623fc66a81070336201c232863b05fe2ab45144d29945a199c513894111fe17d402881011a5228c418286ef04be09740f281dd00421344282848b0d0d34a6513810100a2040c516897b11fe349c51a83f5077a0efc694871d145e05d41398aad02b534a63ba8d229a4f1dd43978d229a4b07841184d238cce1a143d086af03ca0b8410c82549a431f545134d1f833205bc0e44d1d895e01ca687c4c71a1d346e1308ad29a1f343c3564d19891615fc2804d178f42079417082549a2b0f1c3fa4d138a4a1222688c5ab1451343e3e685da9a1b25ec47f846d08ca20541e383f307e228d43fa80730e36166c3e24d0b8eca1f2a684c4a50a09341e4ec8d05841a2372681c51b0a4a01cc01083f31a03052c1df4cff895e1a4a67ec3c5077a05cc5554b6386b20d844ec83ef08c91d963ac8b628ec71d8c038876499f70bbc03d8aff10f933e633387750d5d33de18b8cf5884a0eba21ac06f00da1d9a219c435011210ca679c4c70bb933c607b85dc99df1fdc676c16b0cbd33ae2168ce98c9e202a673c9c714aa27d417684190885339616b827e99bb18ac314807299b301bc038840e996f163c3b786c30e3e1e7a648c6bb0d6131f619e833902fa03b263cc66f0fa531de4fc83cf14192b5e56b80330d3131862a5859c98a3199c5dd4c43862e105c1a74c4184021a525a8c04316a12ffe01780330b952c6e2d28ab68d3b1b7c34e4aff91a22112410c4850a591fb64878b1b13c1098e5688c5b0c4225ec2d187e7132e262c490809111be1aec33382630b76124c3f6426395a212f462d86210fce17344cb898715fe1804302898b12f6168c050809b17fe25cc2dd848b0936140c2de899713161324265810d0cce1aec490809111be18fc2ec865d0cbe02940da81b904c6264c3ba8acb0d5d098e26f86671242024446f87970dde164c4b388ad115e23444698821108a20ec429800d00f6018c068821d03da0c4c13181da97ff316c31087e715a217344cb898715fe1804302897b0b46028404e809b0c7e16ec2ec848b01e2140c2de80bf026a0e3c5ff86f4987b0c441954aff931625ec33386bb0b46248404888df0b76122c2498c490fdb2bfc3588acb0bb51f9e3f389930eea261c6038ad08fcf316c3f3862112f620445688987188618fc3758c3312ed1f9e61e89931882261c5688c610bfa258c63b87ed0fce18fc63c8c5098ef266c31f8c77102e3142630cc3d13262b44620898718c21b7c050809f18fa1f14646c76d180d31f63a18c17131d31864cd85cd131631843338c8d12ee131c63e86ac991b1bac6614c618d6e1af46304c7d8eda028404f8c7d18ea1f1263ec76d0142027c63a87db0f8d31be10c86b098c3330c4bb4c498142026c25e84c7192130fe35c8682987b2b444cd8c41130e1dd461e87f30e5e32dc4c54c3d987a1adc3f9872f1316))) (q (q (ReplayFast.packedGroup 6 0x1ca064c249142a21141c7838313b20d6423082330eea03245154d5585260a441954d53951e200a698c273077921164228a2a95031fdc51a4845908a28cc230897911fa24fc4bd88ff150228c4182846708da0f1c1f783f507e60fc40d789d9146a01cc18783611ac20cac3fa8531053234fc6a08809169a355257fcaff00f52a064228a3304922854230897911fa24fc2c78d5313b20c3c1b08d310f3e1e941708d2508ce11b41fa81af146a198c3218a809a63092450a858f1aa62764230897911fa24fc4bd88ff0eda1df43bd8771145e34c417082ff0f4e1c6c3888a81146a0fd4234817b0a862ab43174a819a7e35045404d319a6211b26a9c461128225ec47f83ef08ce11a417082fb05fe1e943d38a8d0eda1dc438d819902de28bc04780730a361c4269cc467071e34e2571c2a304fd032618789a7087625e447e858f0f3e1e9438d82951a4a0bbc43f88d31076354c0648ae298e3131c6384d038e8e14843884461849228542308a31060a205451a8a2b1a060d641c78383134e27642adc7f31a820c3c69f823312f223f449f855b1012201c215864300f6211c469883b10e2357c3fb83e500c614ec29e866509de044408a8353065e073c0fc455b9a7e359c321855b0cb9359e1878d570eda1c6c6a08a3112f223f449f807b108e234c41d8d5f145a1fdc37183e50f8a018c2bf853d0cba13a440286ab069d358e14b8ae49a0711845188a2b102a28d469f830512f223f449f8d631012201c215864300f6211c469883b1a0627646a087f30fee0f9403183c70a76350a6b2c2990655340e4a0897b07de2dc46828d03151a0ef451682d703321fcc392808f0f1628ba6b1c845146611845188a2b102a28d4182876d1a0627646b081af16da11926b0cd41061e0d846ab876d1a7e25e447e893f169a01ec42388d310761fcc38d8d5f145a1b8c3e2857f0cc9357e39c873b00c5355e16382c5069d34fe2168d238c8a202a681c305128225ec47f83ef16e2341451687f30e361c9451783bd19aa09cc13d8279038a023c681871095032a045714461908a092450a8d23071e269c22c84611a7d032606483e7065934fe3cb897911fa24fc4bd88ff145620642c78775195a1e943cf8a29052a1c6c69f8a2d155a312c332820b0562062c32181b704e628bc40487211aab10ac5544d099a121a5a691c249142a348c51a83f51456163c3ba87a505c2350e2328d31835e1992691c797108a1fc440c484180c622fc4204c898f9a1a0a5adc71b0d35225e38f87f4908b25ec47f83910faa3224691884514620c1423383f307e201cc1828a270a961db455e454b8f86152c3e4484592f21f5451388ff12f60e446448897146a1dd41248a15098e201c326893f101210ac675807b108a234443e884711a620ec21d823311fa2d6c5168d0513b234c45718d4187ce1fda698c7a10fea0f941774d238faa289c1248a150dce1bb45168a31098e2d6a644c7d51a82289a57ec30f01ee0d7c1a9489787ea200c2338469055215440bd8072910303c41a9424991020e3c57e824914620c14377897b1a6234e2124cd430466137c4408359071e0e0c4ec8afd061e25ec6918897145a1ba469c82e10492322244bc66716b633e46aa82270d0611cc44b4d3192f623fc6984d458cce28b2691c3c707ea28d43fa872f145a1ba46914d4395fa1db43bf8775145e28c418286ef0f861c6c3a28d44904b20940064d399a4e11aa44bc43b12f223f46aa8ae50d0607d43d0879f05de14e4442849d117e225a699c1890cbd02d606080b495fb2bf451686e911020d641c8838313b21164230838f134e10ec119897b11fe350c1df83bd1a7234cc5188a2b195a28a40a787650d2612bc31a4d3992f623fc5158cad14521fec556829f0d2934ce5198d2b061e25e447e893f146a34cc40482b91a8a1cdc69c82ef11a621fa6a2c7f3146934e639b8d389a871dd4518876d128225ec47f877f145e1d0c560c71304e61f1413c859b0b3201cc560808e95fb22041c88d4511020e0c4ec830f09be25e449f86671a861abc1138a2b100e1914321807b15fa355a6a1c88108b211843ba8a310dde20546a18a349a5b34b45184aa585de018c552887e9aaf199c35687d308fa13326a1c76d128225e447e893f12f623fc3c387890efe28bc3f9871b0e721cec3e2859b0b320ef413c8273011e01cc0c181611551225646788949a7f32b4514897b11fe1c7451783bd04e62ab2692c2b9056e0d3a440c8811a4a0c1469f4d259a4a355c3748d4312f623fc233846d07e60fc403984af0d261a6468f81c90e9a08041e2808904fd35761e383bc9ab70f1c05f832c9a4b22046928d449127234c4494d259aae350c440894112f623fc3788a2b1a4a0c145a08a309ab3349c2344d2588ce11b41f783f307e2347c0e483c50112352469282569aaf22042e68d431a9e1f5a6aac71b0e5e354e51a8d5187ea200a6a7c6f11a9b17fc3f74c8999121e826a5c0b902e203ba6a4c1df042d351e02881349a8722046a18d458b9a1f5a6a1c8811a83205c69fca311a7b2d045154d3b83c20ef269bc0f7134d347668a846498d70a7c1de4abd980e28aa440ca27046625e447e893f12f623fc55e88810cf21ba468287d513b228cc187836118d6348c233846905c20c1417f8a310eea1e843d2871b0afe34744d38d331006) (ReplayFast.packedGroup 6 0x54047402192b2008249ac945004124c64a08020925b24e4010492992c20082492c94d0041248e4ae802091af255401048d3927a0082468c9310041233e4948020919b254401048c5925a008245fc935004122ee4a480209173249401048b792460082042c0850041020e0418020808b011401040438086008201fc03f004100d601a8020911f235c0104087810e0082020c0410041018e4478062801b223c0064837911e20da03dc8bf00f522a645f88a8907f233441f482d919a20b2415c8cd1055229e46688a6910723344414843919e210a414c8cf105121ce467887290bb233c42e4855919e215241ac8cf106922ce46988b2916b234c46248a391a6228a43bc8d310ed21c6469887090a7234c429484d91a2213242cc8d110b116d645c85b4916722d42da484d916616d2425c8bb0b69210e45b85b480f7213403d483f909601ea031c84300c520f641e8062905b20fc031400d905a0032415c82b001920a6414800c9adf15440394c518d7a3142565c03915952b1e01d8ac6972702745c94ba5902a2e92648c66719211fb63aa87ec96971dbc5a546b58cde1ad26a7c3951a9d33e635c8cf898bb1afc62e4d6d86c22ca207ec03901f90bce04b82f285e3025c17842f5812e0bd20dec0950379070604a81c0837f02540df40d3804e034a06ac02701a90bbe04b82ee83f700a40fd41f7805207da0fcc02903f1133601e84cc893f00ac24f449d805612722c8c0990b210136012804c8097009402545938132164a027c025009d034601380d09a930a7c6a44d6b902635426b0c38711b90c2e04f830a9a0b0e0c6824ca590263292630c0a118c12ebe0198bae975b00cc5d644dd808a137226cc04509b1136e02284da89af011426b4057807e015a2d0c0a10b411676050859c8b3f02842cf40eb805e03aa076c02f01d903be01780ee8613027c1844307813e0c1a186c09f0619014e01f805280ab00fc02a4add85122b720e4c09d0391041e020810682130104084422f808608ba085c041021512d601984b4839702740e5422d808608b2118c043046108ae021822a897300cc25c44b7806612da25dc0330975085e0188216842700c4109421580620852108c0310421347e04e8d1e9a9700bc6a548218a8220825dcc033177135660ff820904fd0c2e14e830a9a7b06ec1b884449a73060431a80710825341e40a8d06908f014409e40c9819225044bd842f0862023c515841510121db43bf8847145d349e3b888089a1b10545a14d0b8a4e1c5a684c5950a01341e1fa8b9308dd340631f880c99ab1d144014be98a4e1c425b1c1c708dd211e20a8b431016289c31d8846912f1f0c2b787ca908f28a42938b2f07761c623d4c5270af91e663228cfa83870d7c55c40c98386285406486b712f623fc36186c70d7a28c45198a2d060a0e4440b846707e60fc4039876517661f2a28cc42b10111166028813e8387032435b897b11fe070c22c83c707ea0fcc1f88a3500e614645198a730d760c142cd8d0b1459146635b8cd514620c142cd87cb0eae1d1c5168be9145d11660e180c912f611645198a73060a34e222cc39116c6119a0e1c1c301921adc4bd88ff1a4e28cc53986bb0f5228b422c8519078e0fbc1f983f113b201cc18784af1a1114660648d2714661aec51681c314e61ea435b894112f623fc34986950a3212bc10580728387070c3cc8a1501921adc4bd88ff0d861b1c35e8a31146628b418287c307221d941f984668f33225c3cc83f112f623fc1f980730386032435b854b108d33563ea8d3d144d1e660e1879916c70c14064897b14e628cc1c88d4f1ab11e660e187990192119c1c88a3308d61adc53986bb0f8628b43a18a2f0cde33520e1c1c3112f0c14423c799019229cc51987d510772d8c51545198d261a5425282011a0200820e1c0c91a4e28cc0e186c7142911661ac83611a0d070e69380c90d6e25ec47f81c307ea0fcc22c845f07e201cc6868a33146a0f1c35b8a310d9a28b44228897145d13e610586948387349c5198799019225044bc88fd127e25ec47f8a73102a28d451581c3070627646a08809100e34fc21586430c7601ec514884711a620ec3f9871b0fee0f94031872b145e0ef43888519077d070e06486bb145a119453987990d6e25044bd88ff038628bc3378cd50f8a166c27c4cd592f623fc38d876502de0f04130870689f311943e284f90416335403944f984be13e434b41c38e860ef438887c504f209cc2b4859b011e070c0394d2794561e643ea8b63980e289a3ccc799060a2b063ba8a308f330324560876d0d6e2d8c1f9897b11fe0fc4039854b14621e646b04b639582119c1c7846b12f6349a560c76d01921adc4bd88ff0eea28c4182881714662b041e383ef07e6116422f83f113b22d8c039830f1ad628543698a2d0eca1f142a38d089ad71db46864d699a821e0c03d884711a620ec6b487f2958303243ba8a31102e28cc3638ac09ad31cb43958062958328545608d678efe28ba560c7751462205451a83050eda032435b894112f623fc63a8ac099ab071c66a4d61878e0fd43fa8a34908b1d3438885410d25156e0ba83be88c306941df42498b56289a064c46112f623fc0648a31060a35841248a15108a0d641c789a7070627640648a31060a156c5154d61946a0fd42358b939726200a6afc7470e92)) (q (ReplayFast.packedGroup 6 0x169c2d4882903d22f3c1978c3d019e03341e881bd154e19942bf85890a66163450c804d14960bcc370823b1c1238740ea8a490eda1c2a002ce2d074a201c0028dcd148e293c3b68e071be537361bb87d9062207cc36a8dd31b770cbc03bc7cd0b721a1a002c80b0832109c2148de5100e0c442d28e3d1b761f4c30685bb0b7a197c00280770e0214d40678dcc874b38b45148a351016201c72283a5145939163b68e071acd0e961bb81f30daa30f41e383a510061c6c30787cd0d0937a66f48e449c931dd45454e47884e20243b687851c0e2922722c3a10faa366a71ec5a5179138e62d385a9104538b618889d1138227142d2863b100e1db471689c91c0e31e44e54e2d8c76202c21384290b4a24ac47489651b6d21366de8e2d109a252c52c8909130a242c4c389c7148a29444ef81f306221f5452b83770daa255461e8a0907a60f446f08a530cd237bc62f86850c92192c2f885ed0e4e26b450d883d1072368c71c82b715fd213642688ef12d627a44ee863b1c7a278c6f08e0313a938f631d8e0313aa25ac4778c1f176e27924c1ce310fa6241e2d98828909b38b44268e3d120e29844c5890f148e296c31d8de11c06282a483c9551b0e18ec4838983149e29246f08a069c871a1c53f853d154d39060f9866718ba1dd4343853d1bca38fe39f8063119538f642689d112ce23ac4e289cb0c76378471dce03137921364268c0f138938e633483110fa638c42d9882903da09940ed484d9c5a36f44268a4f14c218ec71d86d51c7138ee48e899912be37bc71cc7d514d937be0f9866906ee1a146f78c3c9bd318ec3ea8a4c909b213471c87d514be35ec4aa86d7144617b45ff8de89c73213471c81f3183a25543ea891b1bd3265c6f48a109c731f5452f484d862216dc2e683771b0e18ec5238905130219a40f986d50fa61a14343832b065e02ac393872908ee0f4c42688389c6f07cc62fc68718be0cba716ce131b0e38dc4a58a59121226144858987138e291452b89df176219243258e2d14a538de6c3863b120e260c5278bb11c6b2924719c77f151538b63648e2c9c6319d42d887d29c5f06f43324e2d862219bc3e985b30b6238ac3578781109220a413281e903b538ae10f821d150538a60dc865e9c4f30345294e258b121972711c1af08d538860f286949c3f1a6434982ad042138763aa87c09c372ecc2ce4e1985da110a70bc3d11c2b07bc1954e138faa36f25d8cbb119b93846531858f143d2ec63b0880305560a8434d87130e2e12ac2ba8bb09c1f168c63c4e0d8afe1972352c5a30d49382e5e48dba9c0f1d2c38888030a86381a704c74b10061a4c2a68e07830218ba702c0bf0b95380e20c880a9c03109455a4dff85da0dbc2214dfd87261fba6fdc42506a137e636f86948d4b1a943e94df78ee232b26fac77f14791a9640387cd0d4a175a6f9c77f149137c617287a49bdf202c40387830e4e1ca41e98ded8852109c5544deb8b561f4a6f4cbb714d1379e20c8b429bcb026404a86629bc719a43e94de18c5618a46efca8f162e200a6eeca51147618e45234ddb9306006400a80171175374e48289471302271452681f306ee372a270c47f0b7a16ec06384e10a72374a6ecc3110fa5375e6d8880a9bab1ca449e4dd3893e224433988229ba321744244dcf905a21b26e6c1bd0a26229c4364dcb86221f4c1978c3d0cd619b406780c707a2208c41c8dc9893616ea6e3c5a51b85371636a8c4c9b870c446664dc1945218e45134dbf8b4633326decdb11b0d36ee2d2865d0cbe000c41f886d037a058c3074db9878e30f26dbc7d30b7a183c306866b0cda19740538555150536d66da837d06e626e26dac9bd06ee27526d9c36b06c226e24aac3c912a936c66d78a450c8e28e26d7c63b0c7e28da6d6c317069d15de2b685770a0d36ae13d8cfc9b5316342c38aa89b4f03a4201833a9b4b0db41b5899c9b470e0402482429b43067c0e44d9f8eca01cc259869a9b3b0b5c16d81e29b37361c4fe4d9984f6357c3894d979abe1c422b9c08d0ae61c644a6827c9b2b15dc2b984889b2706a40844d919b0e27e25fdc66f17f5363e6c38d8a9b1b199c39286829b172d4c4f54d8991ae233433486829aef35dc531872514b9361e212880a9b0b15ec3c980890cb1360e018802f0679360604380830cb135fe3d587b10e2135f63b78a529af71b4436d8a5e80af026c02b4d7986c60d944ce4d778e3e1cbc52d4d7582fe172a6b9c29d0e25352624284a71a91257600d895c9ae332143f9872f13c1174e2e983529a931c444a6876a988f1c4c4b0c69b128b077c4a2495d81c2256619e833b0556084a4aac31106de311a4a8c5290911253638882a30e3125260dd837b0891251614f821092830c5c20b8363156924f60f88ae492731aec5854021922e008249ac903126924c647f8930925b23dc4964929923e24a2492c90b1249248e48d892291af244c46b48d391f6234a468c8ef11a1233e47388ce919b243c46648c591d6231245fc8f3117d22ee48388ba811f238c04748b991c622e245bc8e1116d00fe016803e806b236401a488f8046223a46dc0311a910c2e165830a80af00b402b4053805a014a02ac02d00a90136049804c8097024c025404f8126013a026c0370099012e01b804a809f00dc027408f91b6023a00cc019011d005e00b808e802b) (ReplayFast.packedGroup 6 0x21244148491107114ce0668375123a26644af83110c122134299832f03d239c2734c1e104f921e64e8835d0c12274443c8db714d921e64cc895f10f2284c20c8e479b962f3a43cc91d133210ec4af810d1cf61a76299884d03d2372c7238429084e201472641d38756074c00243d1879234f20e9c69d03a60f446d989ce87a30d740e9c69d0c1221e421d83d11ce6074c7348e6d1cde39ee212823a9c9b39340de865e84770c4419780cd018e14cc4268b151012202c32286431cf6334c57f8a7f106221a443e883910c606f40a38665076616242c681d5009a0bcc11d4e7b85760b04162823b076608f40a386dd10ca20d40264e6986222c5436a8e791cd200dc01d823e9cf3024c04b82429cef265c48d8ba51ceb1dd453441d39ce6074a344c4990dae16ec3e68ae683a70c440e9832e8b730aec162823c83a71a244ca895b132e246c48c85b903a539ce304802903e607a40f7884d1cda39bc738ce471b962014214842716ce334a737c8d912422ea44a74dcb9016190c3228809109a07a401483111b9539b64708091175226225a2c6091689372e7338dcb0b4e16ec70bc4790fa5372e415882910ce21240a38e6c8d13246c4cb8ba914bd0f46188896512ce23a4475892b175227241e8832f1b9616e63e685b90d121c6c5d143d192ce23ac5d489c9125623a44b283d103da385c7234e6d85820eca735caff1072126c2e14e47909a201c40486450c86109c669caff109220e42488e67105121e634e860919a6391c322864310f228444b98971126e23d454588051cd2395c5a24e69862207cc36a8dbb1b952d16426831110060f1c1d783ad168a399e2d480c70b7912462d384910b7521e61e48c3d19a6391c3228419101207bc43c4e6386220cb4063895b132a37461a88d571ba203f243cc1e9079210641888609109a0cb406383af075a051c160886710f21dfc1344e618b76397e245869a9c8f0c444058429084e10644b98971126e213432f8e4d037a391c72f4e4d90d22bfc716c0030cb9334e188860912ca24ac4de84190792202440586450c86213419683af075a031c5a2469d9c5a0d747168a8b0d3a1f9c6698e570e3631726dcc4990d15334e6dc88028d3b07940f98e4d19a6200c20387e7155a00cc487869d0eea245a726c1f31cc21f9c7268e579cb62e9c72d8627160e395a726c1f303ca0e844018627081e39345058e5d0d293936402863f10060a9c1e381f30eda39347318e191cc92bc60a38af104d139963ea8a3e9cc71b7c3e14e618742363a72fc803078e2ef272eca0b0dbe39663ba8a0e99a7396c72c898b19a61d2c66489929cb7243c3a5875512261dc448b4e598c4e2ea45d28e57951e395652e877114b5394e5068771141d39463348a3c9c9f1f544814e4d8faa28ea725c7d514090b963d0879f05ca36a2723c71b0c4e23dc5568a8f160e1d845068a0f141619a40f986d10d0938b67168e458c7e1f544e14e4384e21c4a716c8071c76385e4758967174a27343b88e1687a30f444758967062207d414589c9075a2ea420c89bc9c2f050c4e5484d86220f4c1d8c0cf06590eae002884d07560ec26f7c019002a010a1d8c3b106222a2c40289d114da0ddc55a491f8e0e14dc38543b193a229b46f78a610d9228d44e883771016109c21488071ba6182470b899912be0c4448f8e2d06560cb40f48e430efe0ec45b38a7e8763218c43b82690762029c0a34e439016109c21488071332257c0b281690efe0ec43308269000621dc53f4e2d9016109c21483c707a638b248fc76d1336247c3bf8a67128a1c6438985210e9e188c0394e2d901610544038b67142624744cc895f14fe2bfc55388690efe299c716869b0e361d0c32f8a6b035e163423582e10f4d38b67168a349c831d3c34d4e2d891612c432f8a25037a162470ec04909dd37be5368377100e374c48e899912be1b547038def07a6390270bc3771332257c20c88091016159c3228162875718841d58a329c271cc4704c58d0f3d1c060f9866718ba1e2472143ab93820ddc49f897911fe25ec1d586450c862ab40b18a03080e2ea44018a2d0e361d4c0f986d50e01058e18884190792058a65cccb9131d381e0f98c3c9bbf07cc345484d800a21346dbcd870c7e1f545214d298eea29aa426c621109a27025a2c2c11689058e19683af088634f422280a702c60b8c0698855109121361d5863f1a411c066508a2e875723fc4bd83ab145a2ea47018a02875723fc4bd81f312aa280c5d28a310da2307451781438c4a189c6ef4005909a00144ec89df11da24bc4b489e913ba050c4f089d913be27742d2863b0c1e1834405880707561db43e98e070e02278a0a1c5a50c76183c4058143084e0eac6db4005909a001452c8e131a52295a6e3c76d16f934a65158a450b4a361c2de8a450c96192451589c71b8e29441bb85a5018e34a26f9c6710ce62a0a694c9851212252c18887d30b76122c23c8df314a61d2c5818d290d3537ce33b882514fe109c6f4c785101137363b88a8a9b7b1b7c1d2c77514a9074e0f98dca800b0c444268dbd1c5a37a4002863b0c8a190c5148905128e26045278dcd148e391c53f884915fe21a443e83a50fa6374c5e485bb0b7a11e406780c7154e20a429c81d30cca2f3c0de4dd386ee14ce1888e16874b20d45148981128e24141bb83110f9a)))) (q (q (ReplayFast.packedGroup 6 0x37442d48ec5814a16f2757c0051d5d3b0e39987a09d8319cc10e86ae9d7f12142a084b69d7b10647534eb98376034a73bc65d0316199273ac58d0a7a1e7a731c6770fa539362d285ba897f12fc71d4abf957e0cba673c0a501f92cae16182b9048101d62d886710fa5001600280751b6e271c6738a591656205c504836f07aa1fd438d895515de29440f28df8965736dc002807519ce296452a842510121dc4529876d07aa1fd438d872f14a21c4c6de8b2a99cf271c1d08813102228241e4836f19cd391634a869b0dca12d26dbcc851b6d38ee2d685d69c170ba439b87a09b5302646d44db780ea36dc7228db7000a01d44e888131c7536de03a80051c1636da725c5a30bad391e59f8a6a9c17204c4088e0b167e18fc72584191bfd382e5078419168639926ffc3c91bfd374e3a1869280eb321403a4dcf8d36372e4a287169657251434a48bd94ca19a452f47218cbe19740c381bd0b1a373a1e8c41907a101d603a88bd138d162e2c587210f3d22f67238a5680eb01d46c34163837a20fc436407580ea058c536863b0c422932299c79f0f4a0a5417741d994022054510416380ea18ec0b18e471389058e3108e4713a101d6002807514b2295c0b1880b100e106450488150749058e515800502c629144e385a506ee0c443e9842510121a9c1a741638c12271c1bb8a2b130a24244a583111d72374c73381631412205452a842510122d1c3be85331cda29fc41f8863117a051c32883b30b4607643e9423b8ce61f4a0b1ce671ba63ae4188841907922f3c4048b47075a0ebc0f482c1032239b203ac00502c601d44058429084e106411d8965125627144e085a51c1508ee4058419084e10a411d8375165628d447e8979127e28cc50188151ba628c45e98da90cb92cae71e8b2b149908ee40584191c9a28d45018815167e28c203ac63b0c8a190c4828947130227145278a29149a01d46e98eb90476109c20c883f140e21b440a81bd149636a43324b2b9016109c2148de516ce39d20b1c0051b0e0c4432286430c7e058c4b288e91256273c4e08db3084a2a2c7338dd11b5a355c0668bc914fe0cbc0e78e7082c7190c322860906222cac1ba8dcb146a25e449f8a331ba61094545816314062f4c1a88dad1aae2054079821b14fe28c443188770ee2051c13483b29b97182434e807514da10946e58a8a80eb190c3228e75084e01d2595cb2b1466391e1bb8eac96571a7431f86430c8a18245958a6d084a0d745458e63079239dc5084b2b8622109411d803900760d5a11dc3771656391c11d4ebb83d20cba739c74b0d352f4e18883d317a5372e1e88a11102a29a43be86090d3a01d4322864312b60dd4066869d14fe2464188832f03d239ca03ac0cd06ea190c32283111cea01d46e5832e9ceb03341ba83111ba62cac19781e91cf600e401b81189c9b3794403880b083239345368a11102a39d2726c80b0832109c21483771ba63ae45958e4d0cbe19744af8937037a205443589570b1a2a9a34ec099012a199211dc3770d3a08ea75cc37710990a3e1eb87f5051e0eb26f8c77d1be13ad6214842714fd130e2c184c309d9001600288271d693ade39d893c9bf70c5c6fd4ea988323aa2413c8271b0d3ad60028eae9d67202c21384290fee1fcc32e81d307ae14ec5544eb1844236b2757c9e7137236cc756c3171c013aae29f859c9d530f3c753c1bb08893a964b580150032005c4684827904e277a751c1d315fe3a44434853b1c5d3a863ea8db09d3f12c42e54e9d82f604fa0c6c18d015a051a74dc6670d7e1a1a74cc863028d3a5e00b88c49d2b005c4914e93814a16bc2ec4e91954e074c53f4e8f90d629fc0de85830cc53a362f785fd13510096013802500020462745c4b10d2d3a2643381469d0f001c00585b4800b321400247038e0609a2742c7d512852be63268af89c5b15942eb4cd98c9a2d9a18ec73b0e722a6a0e9c6431c59001600281d313d20c7431089d8863b277c18e89e7084a3362741c66913c53a063ba89e49cff278c3b889e499b3209c4054ba7974e200a413c63f0faa276a18ec9e912d224bc47689df13720e8473f8cd90daa202440585670c8a209c4ea8db5063a07ac0f88789018b2bfc53f8e710b7a16ec24d849310720314412431d92d224bc47685b915fe29fc41886891d02267c0dd8445079a0f2c73580c300ee0c72740c10d009a088411f4827937239fc4f486d5101225ac47788270f0a050c4f14827901619144134e579ce216ea66cc96b11de26e44f08ba913aa36d4404876d1cae200c1e38cd9155a110c15082a705da27943e187c70dc216742b4877f0e2a278a73fc9e912d623bc2148427083227545d489e10daa209a73dcaff14fe39ec73ece710b7939ee06580c310721244412482792d623bc5d489e112d224bc3048ba3174a050c38d89e513c619a43b88ab117da1c1460f84930abe14444518a7e863b381c3e98687063a209a703c66d0cd6209243cc63f1851074e00281d314b221e43108a2a968b1dfc5294879938e21e4504841906de0f247038a51130a252c1d0880910162d143aa8ce6968b159c1e48b450316111243cc98712162ea452881f3174a2e8c0a18a550e36294c3688ca08a6706541a843ab9afa29520e9c0050756074c4e888790a6626da739cbc91ce3169c2d488249cdf122c34c4e6d95fe) (q (ReplayFast.packedGroup 6 0x3c847514e2380ee3e0a05ac30f11b2008c3e98f2f0cd6208c07980b49b6f0f947694b5b885a03d41a8406b80d6242c5ad8361061e238446c80230fee1fcc6a08d3f03a60f9438d82c9121e1ce47ca4b5b8066004c008800f00620084641890f08a72d6c3f942c9806600c4371869680d708cc1b0830f18060e8421d80130022003c49483f500d6233c2298917102a0c146db88ff019a242c5de85bd0b860cbc69f81d3052e0b2444388ad07d6017c0b58665023a139c2c94db78026004400786211176242c31d880b0cbe10547114453801e0044009892907ea0e8421d890b08a624c46db862111763eb631d880b1f4b183c20a8141077d36de019802f0026004400785cb0c4222ec31d85ab18963e92229c361061e03345de832f179234fc14b81d3059220c44438453036e0faa229c665023a163c02742c991c223640118e3915fe073c0e8842b1a4a355c164408f87d620b4445406b80260044007838f1f5a00844858c0307ea0d8418787d911c201ac017802d004600c46db8135027607147db845305f6118c1de827f011e2c0c2a9890f0d9a3eec12d86f30cce1dd467c86ad0bf617d447f89030c7e13245658c289f7700441184fb78022300c1fa802d0062095410c834f082a0ef416982309f5b300c1fa802d002200c41828b9104aa10bc1184b91902a2e426dbc38f1216300c1fa8361061e00cc01680130022003c01880f106a20d4c20a8219077e0ef412a81a105960c14085808f004236dc0d781270cca15fc2c788d309a614026dbc02f005a178c09f4c0391e63eec6018fb711ce004c008800f124624a47d688d106c236dc485842511c223645a18fa910122d1c7634db78022003c0098fad11a20d842128317005e00b4498890b1b6e0e3c1a880f1027617c45a189029f6f004c008800f12523f0c4988fb712153f0e0078011002624a4491836d1f5a23442128317006600c4066834f1f8e3f0c48787550d2e1b8c7b14fc7802600440078425162600827e1c32f043200b401881f311d60c1412c86ef17d623ea7dbc0130022003c6c3863b1f6d300e007801100263eec4948fad11a23f0c7e3835f180624d471e89310bde2ffa7e3cfc311e60c5c4738e4f1f8216ac7e34fc3801e00440098fbb12523eb446888f3062e22ec31088ff1f860d7c4738e4f1f923f027e1c00f0022004c7dd89291176188447f88f3062e3f0c7278fc98b463f1e01980310fc21a64666890e9f8b18fc6194fc38022003c0098fc1119e3ef4601c8f3084a300a7e0c02f005a003c1c987d5027e04ec0e2810a9f7f03dc7dec7d512693eee47980130022003c7dd8c8511a13eee017803116da0cfa225c33d08960cfa7dcc4750a213ede31088ba9f6b19046994fb381f617627d8c82d11160fa27d7c3f507793eb60178031080a0cfa7d5c3ef07793ea62148d229f4f16942de4b618ef62d827d2c9350bda234a7d1c44702d6110a7d0c16d18093e7e3d2843d0cc93e760f68e708c9b193459e4f9b98f2244a7ccc3d50fe93e5e0fa83db06553e565538f9394fe3e462158f8f9aae20227bec8e111b2008c40282c719de3df432f4f8d84f21c4a7c5c9830a213e267c187f29f0f1f4c7c2c67d0b7d328636a8ca09f071f4c33d85ba9f03164c7bfc1b70cc93df60c48aa8994307cc6504f77805a00c47bb4f7b8daa07cc3424f79835606941e04f77860a097a7bace3910de07da7b9c66b0cda208a7b8c22104793dbe04584d69edb1dd43d04f6b898e31ca7b4c13f0276066c0e54f678e8a1c427b2c5a3156d3d8e11088c49ec3399c0fa81ed019e3d7e24d8493153535be19d83391006038c1568d6e9ebb1cec1f087f89eb707d46504f598e9e1d340394f57844219c41a980f910513d56073833a9ea70f1c19f4f51898e3d3e36586b09e9b1bac2844f4b8992132c5414f49881610340394ae99006102c2068ae8970b200c34a818117093d1e24184dc9e8b0efc15083c49e870af40ea82669e830efc1e182d515c53cfe10686949e7b1a1479dc7cf06553ce629a849c9e6f08343a7874d06720cf40be80729e6b261c00b801512492a660f68a989e670f94798c73b0fe93cbe33683130fa53cb601e8aa71e493cae3e98351069e19c407980f5158d3ca61c288dc9e4f06840834f258ac63c8e0cb8a7e9e430d441618352966b172c0c08b3495c3369c5704f1f8dd23c760288504954719bc5514f1b802e00640204f198c922d9a78bc5a518f1024e04c809309de25d278ac649100d3c4e0f9832e9e2316943074f0f86061f1a786c2f304793c2e2d687d29e130eb4783c1d1051609a2781c6cd13913bd62788483096d213e77a8a7e8da31b447814651909e1942782c67710513c0e0f98c1c9e03122c05f85be9dff1c743cf4efd83e608fa77dc099012e1e9277cc4271dc12cb63af8b2c9cf339e40f989889def00c4019869a9deb381c3e94ef38cde296a778c90312fe2ea451b4eef807a00e42ed4eed90620132775c243047e0adc1794ee980c622c2773c71d0d053b9624a85ba9dc72cfc7018a0e9d5f03342df48278d5a1f342eb437b86f63aa2002ceaf000a209a770c77d10113b7e76a8edd9db220e476dc7350fe53b661ec87f69daf33bc71288389dab0f5c769c7370fe93b462458c229d9f0a643fa4ecd848208fc14882f29d971cb43fa4ec982220902763c31706a2) (ReplayFast.packedGroup 6 0x234c48d8903088623cc14a88e111b2008c46282e31fae242c0da88e7109220f431e853b0cb9239e0098011001e3f344918bff006623dc18e8f53088a23cc22182950472234c473891b120623141718c6511fe3f5c7b185a30daa01ac46c8023106a215402680d10b7e1a04249823f043620a27b1c5a3063a2ffc01988f711c2236401180f70362309c1aa85db0ac6086c736491b923600cc47b80130022003c2fa88cf0376242a473c31d00260044007891b17fe0c6c1a880f301f2239c2fa89349def0c6c2d487d291e7004c00780110472234c5ff803311ee0c747a9844305c23f3c48b88f30432125c7b14c659f9a246c03588ef006600bc01885fb18c9125e01680310dde096211cc0130022003c7e689230da608e47e58ef7092e199c3414fcb802600440078fcd12463d4c11c86d317fe00cc47b831d08860a4457248f3802600440078bff063a01ac4778dad117e1fd47ec423997fe00cc47b831d002600440078fcd12463d4c22182950da6111403588ef005e00c46c18ef7092e14ec39c84ef125208e47e588eb067a23cc1c48317119e04441a84ef7802600440078fcd12463d4c6c186d3006623dc5ff831d088a110c7ea8ef71261360e0098011001e2ffc18e806b11de36b46c14fd99f9624a277bcfd7006623dc15b8ef7036a242a7ebc03311ee06e44854ef7805e00c403588ef067a3f3c7e6803311c223640118839154e2bfc435887f05e208cc11c839f021a3bdc0df84c312053f560098011001e3f3449186d3006623dc5ff831d1ea6111447088d9004612642e185bb02d21f442d485a700ee20f41a781cf10513d4e03588ef005e00c47a94fd38cca15642c94fcf9f9e242a7e8c7cd0b7d3f3e01988f7063a2ffc03588ef005e00c419e833f078e110c22282ed037623ac1c488e69f9b246c03588ef005e00c43f2833c923701ac477802f00620cfc1e3800f0022004c48d83171b0722fc6c18fcb805e00c47e4c3fb067d3f1e46780f706a93f0e24985ba9237004c008800f123600cc47b8417117e01ac477802f00620cfc1e383fb1b071fdc494491b92362ffe03588ef06b2360a48dc35101e201ac477803311ee00bc01680130022003c018833f078e111422181af030e349409b88cf01ee043c0dd8bff11fe3e9c48d406b80d6240c485803316f623da7e0c58f0f4938561ed8e149f7f0f6c1958fbd8522110a7ddc30f18ad3e6e1ee8f8f837211127bec5f10b9501ae03588e7002600440078f7d1dee24c27bec03311ee107c485806b06b6173418788e111b2399c69f88091eef2d1c6e84ef78be22ffa727c5630d5938be16987129a7b0b7421b4c95861e0d6c55a441b88363e3a1d8c3dd07612f461ad841717a1300e0cd810a9237238446c88fb90162d1c3284615904a3c92035c90b00260044007806b064200cc086839b061e23dc1ad802d006206ec18e834f088e086417082551ec50c76019841f11ed01ae01988f7083e00cc47b800f0022004c035892907be34f4485406b802600440078fbd1216004c008800f00d624c43108c99117501ae07b803311ee06ec1ad80cd022d00ce007801100260c74494806b123600cc01786151f82233c2e5890b0026004400788ff12263ef230ac90b1c9e185447385fd0bfe23fc7e288fa8c2b18fc0098011001e03dc48989310c42325445d431d8022003c0098c0300d6246c18e89310022003c00980311ac223445ff890b0bde240c31f85f911f638940e987f71686301c1f28f7c863b004400780130062300c035891b1ac2234418e890f0c2a233c1af80cd1c5e23ec77b86e7118a01247df81189def38bc2db801300622b5a72dc22115f938be01980310dca1a62489c63f18611856035891b121618542ff85f711f63f14481461580d63f0448d431d8022003c0098031180601ac48d8d6111a2244c47383931c5e23ec18e88eb0c2a368a18ec499061e238446c802306ba07cc36b8ae71e26377c336866b019e031c18e4e2f8726004c008800f0bfe2e546d1cc8300412e5640b86eb0fdd244e008800f002600c4601806b123635844688c83122e158447583910c2b1bb47bb4561819a2e52035cc03005e00c403588ef07de0cfa05ace7114fd01ae60180130022003c03588c5016a243c2b08615125122363c18afe8c2b00cc01884528ac30c3c0098011001e231405a8561121e185438d8ef68c2b243c1fa86150ff63bda30ac90f1606200c4898e5b0e0e20241308aa08ac3243c01980310f9a1a6c3a58f9a816b0e840098011001e02d449483f50ac2221c43481f30daa0d84187843b065e0cac0b683eb00c20a4c14d82431ef6377c3358fb7121618546d184e71c5d18564488831009a033424e4561801e0044009892903e60d8418788e111b2008c197832b1f6e22347bd87cd0cda19ac41180a7018e02944988f210c42242c57f88bb0c76201c2b08614911b05b40078011002624a421d88e100461c6c14d83eb111a210439889171c47205440140b583e61b541b0830f074210ec47080231e660cbc19583e71f062a9c41c883d10fe218444a8fb71c4603340608145016a1f347bd86870e5e11dc24e8da31a4a0bca7dbc42d06a23e560ca880a9f071ce43f94e2383e61b547114ed3814e0512711c3611e66008c187832b07ce23843f98739107a2154197843b11b2242c71180d3014a))) (q (q (ReplayFast.packedGroup 6 0x406e3338bc6a03310645895017898e332a80ac1b30cbd404e14a844298b7188462d5011984625ea807c157078540363928684a01305a4774cee90b253f863678fe09a771b0c5ee422b9a7608aa75dc3131d75330e215877d1019325e2458692990f04fc09e80b702152e2e5c587f284c71734050809b201e4034131882712ee330c4bd85a30bae12f428386e1190d209e49080a1013e024446f84c71782177441387cd0b5e16b43b687750efe1e1c40586b11326263c0c987431c56325c3e242639316098c4c390091335330e2e68cc30dc212c44c98c490eea209a807c0a10136020435b86c7200a25da806c63f130d402e2c98662a01318fc490809111be33bc3f98c0719b22d0c39d87390f123ed455450078d0e1f3c19750058a0e3d1c28450038cf2098a800c41f10193ffe3a684a90e2215e42444ffd860a1f0a7fdc3fb07793fe638e87048ba71f442e94ff7986e27e27fac17f175e00740764ff384f61c5a7f5c33d067205f47f54ff186723fbe1fb83f900e53fb619e83390d2a1a640be854f1fd70abc03946118c7618427f4c279077a0b743894fe785723b827f2c3bf078a060415080729fc70e2c1c680529fc31c745dd4fdf8aa2060403949078b62241a7eec16f02b5063e31d8cad0b76126c24c8f111016074c32e818f058e2a4a7edc3fd10052fde39c8bf69fb3389432e865f0b0605ac5544fd7902a0c143e54fd590122d1c01182bb14fd3f3e01580290d153f3677b831910513f2e03188cb0e79229e28988a710cd3f1e4b18017003200544674f8b861e33327b1c30f06b60d3a7b0c58d11ed3d6675889f09c7713ec5d74ae988e638ea007c00f15d12b860078ae09e93003c7a44f1b801e3c6a596c00f16593d4e0078f589aa7003c6a94de1801e378279bc00f1e6d2e160078b84966b003c59a4ba7801e2e9a0a1c00f02852e8e0078ba29bdf003c6f74d9f801e367a5d8c00f176136660078d989b57003c6d54085801e02126c0c00f1b01365e0078d968107003c0414041801e0102043c00f010d010e0078042808b003c0224b93801e2e4a683c00f1a0d33760078cdc8ecb003c3b24cfd801e33f26afc00f1abd31f60078c7c976b003c5da4b07801e2c1a5dbc00f176d2ea60078ba8962f003c58b4ba5801e2e92556c00f15592b660078ad8955f003c5574073801e01ca555c00f15552a3e0078a8e9e470c3c6df4e2f830205d41e04d899ec230126c1c54f096d35be3238806993b15042954917850a0ac2487c72f15c90c7e00789170042020c0428c9d117e10e418f890f15c635bc6e688d68b8f05fc31785c90b8e14026b7c71317ff1db45454ae3853e09f2487c40517fe0ce218fcbff080a0ce40078bff121e204c4918917080a021445c8ae3055a0cec18f88cd041a2cb4184817708c932765ff89170042101446e833b001e020c45c817f1952003c59c83bd02b60a7c5564bff921e249448b8021080a0e142288e49117e003c59c808311722ffc0ba815b077a2ab414f833e97ff003c041817f01da188445d815b0c762ce46c388be921f003c48b8405010a243c5ff838306120aa44014bff921e101400788b906720cec152817f19ba35bc076490f801e101448788b917fe354c48b8803165a15443b382ad0671243e202890e97ff10140bd846f121f0e1c491890f1005245e2028815122e1d744014917801e2ffc1c188b9102a10144018b070eaa245a637c17b039131960ba815a97ff20542028bff060a0c0c401875504260ce25ffc00f102a10145c9846e95bb0d8463649838ab23c8a18fc02111ae1dc438d8035116e223c33486cd183e20240cb879f00061a14341870515a61e840e8853908ea0afc417807b14fe2124455887b104a144456e831f1305243e007880115c6235c38d88b9006a22dc4478bff165a2c1c46680210cd21b343b8879f1b121a145698705183e202448780030a72074415f8475032e22fc4178849075222ac7c54bff90022b8c46b862b0c4e05d4498892511763d042d2863b117e3c44306880b193a201a571c00f0e96233445c8a8f081a1d443a98745008a00fc043862b155a05fc49884b90b3e22ec19d833f0b4a084c12785bb0a0612644694aa182fe2a6619d833f0716084a48dc17f0675245e109817f067d243e007808515c6242e55088089207193c211880c91ef18fc32e48ef8936124c54c48eb8cce23bc47588f311ed23fe2ed85630bb123ae572893d11d523de7158a7f047a0a5455348f3843e16e4357418b8316045a477c1f111d707ac54d48e783da0c4c197431d819a0c7236bc6ed0fdd0c7636b831c86670f6c0fa833291c70b9c0f8823c8593012416448e187c61fda46cc64b10151fb611582db1c5d125e23484650f762062171c5ab05c50c760f98f130f9e2b9a171c6470bb10b2626084ea84731f445e4406b88462aa2019c647101500c62638c6f04a900be2d185da805b15ec38840238312062c4054013862a1f4a008c2c3056e110a007c8e3005e004c008800f006201ac4778fcf122e008c487833f078e00b447582c90e361fb43fa8928805b01ac477802f00620cfc1e382211b05008e0098011001e3f3c48b831d17fe01ac477803311ee00b40188f5308861114170823911a6246c48180230dde125c12f821907123f1a011c03311ee2ffc18e80130022003c7a984450472) (ReplayFast.packedGroup 6 0x404434948918142027c57488150f9518163378acc84c7020403f8233104e25dc018898b0dc21e4c56880311316209c4bb89870dc2264c176907104c6263c27d8c8f188d0bb6176860512cd0bb61768359104e25dc018898b013e026c10686e904bd1816302899706d60bb2302c0311316209c4bb86e50faa25fc8278973194a41ba176c0311316209c4bb860505da25cc3ea897f194a266c37290888c0b1814018898b104e25dc37089930eea265c4c38891180e25fa448cbc3132518164cb82ed12e6209c4bb8031131622444bf8263197212c4252897b1da218142d188b9070a081c7804cb9930e22444bf863f0062262c3498ae9191e32e2837d08913354046018898b104e25dc258848b00ca01a483b86349da3265c4bd897f05da25cc4c3809d0136098c302838501b241bc09a4cc9884a36b2176cad10062262c41389771992266c3f9871b21121adc37486e112ce264c1768221202208f2664d04f132e422c62d897b1da200c44c586930d322ba4106899312ce0bb436d8cc8a11700c44c5882712ee1adc37486e112ce264c1768221047a3324808c1e50d36122c2589010a1131fcc38d882712ee00c44c58693211212c44bd4cc98e36323c66487a09e0300c44c586991e020cf2844c0311316421e3f9871b192f325c6114c7d8036081c63e4c6d86b631b2842c8b514fd420e20f8c94a1031db45c14be3836a2f8a413c7e7104d41fe2028e22a0fb1fdc32f829b20f7008c7ec50798c76197283bcad118b6404283ac0c1065d209e4cb86c7104e2b42839c94507793dae3618f6aa0e318fc60f4c8f8062262c38d874b191d2cf61b08ea4904f261c018898b0c7e209a574c03113161c6c3aa8c8e92431f342de48df8c862cf2448c5cd15a118062fa85088bb7020403f807d1d4a399c3ec87f313362f2c61189630bb6264c24585cd0b6e00c44c589871242019c46f88f71ec218fc2c78c1f15d2263c24f874b11221a6c8388823039a08422edcc230916168c2e685b70fb200c44c587550d261b8430085daa0e300c44c586930d361ba412786012079413e4c387d5209d41be0788878a0db03341af832ca0d7039c834c3890679414e1068b22a087107c7b1503f852e0a4c11e5003968225fa6fec8171bf93e4e0ef8212969f2d3c2804f3183ca3b5e2e180bf06813a4e13d87129a2b34542374e8f803603ba600c4171801356e1c485fb01ce1162224c44508920ae41784c89991216ea60ec30f06a525ae07a811a8c2319b40e7868481231b3460e40318fce265c35d898703a61f9c4cb808100fe01f43088ea50062258c801899b1e66350404888df0fe61ce4553896a989b1e245fec8090586416a4b5c379124202441878b5b1f25130e2c3877b0f3d00c682a8973010201fc03e86111d4a00c4261830f12f604343f38997130e248404888df06c234fc4b5838f12ce07cc19780cf018e01dc3e98e0710b621ac07e81bd1e422d3453f496b8fce265c040807f00fa1844752836120aa25cc187809f013a026c74781e503e6259c12a8219069e0d4c20a80f108ca356c09a44c392f6261c31f8c2916860d246df4031810201fc03e86111d4a1f9c4cb89870cf2027c04d8067207e17c42fd897f12ee18fc4b5835906ee259c5fe84c3039a19b410b803097fb16bc5e044c38fce265c040807f00fa1844752896b06ee0d644c3903f0be225fc31f85fb12ee12fc086905512e6248446f8823104a20c402584c3189a266c5a18921013e027404884151d6a2ff42324c4d810201fc03e86111d4a261c04888df1e663b5a4b5cc4d010201fc03e86111d4a1f9c4cb905512e6027c04e809b061e3a3c0f281f312ce095410c834f06a610540788465026a0f1c4b54e8f861e027c04e809b15ba0cbc1e380bf08ca2c1409a4c4d930e40fc2f8897f0c7e1f9c4cb85fb12ee12fc2db810d010201fc03e86111d4a41544b989210122237c1c7896703e60c3c56e832f02da3a4c069885110a6208c10d834f085610b4747496f87ae3cc2308d05512e61f9c4cb90031336261c3f987f717aa1c6c39787390e760f1c4c789932086074c626835908a20e0c4b386d520a618444b75053930e34fc490809111be3b6454583171072355c57f4c4da0aa25cc4c3809f013a119420a8b4315a118461de8a8d0c221c443b68c4c8c2305044c3807f00fa0204285861120a6376a833c3851ea9419631f8c2683870c3c0e15063803a03aa830c2950536112282fc53b0cc9417614982f0a0a714a4829505b8cce1aba82cc7331071415e33386bf159941564c38b7b15a1414e03e806520a6006c13d8158a0a701fc03388b902ae09f2828c48709ad413e5bd897ea09b08c412a496b817e0cb4073896aa09718dc6c3504997420bc2823c5ab208b191c5e04d4989563522821c0a1013e02743f987f70e360f1c3e3903308d541061f087f5052a112281fc7e7132e098c568503d813a026c032813f027a02dc077503b86ce0d52624c73705d61e822edc09d0136312460285db017e03c409b50398d261a6c12786faa06f18343f9850b0e361c4281acf89093d40ce20a8cc4a0631f7c19d501d86ca0c3c80e502f8efa1462816cfd5088940ae39b87f520530a4c3d04e2d8ace38b2813c207067d409621087891011408e3238b3ea04303b419f501f87c2110a2acc5590ace1e7a80ec41f1571)) (q (ReplayFast.packedGroup 6 0x3cfa87fd0fb01ce153466e8f4921fb08241a04e1986fa386287dc0e71ef943e65dc850285cb35046db82e4a1ef271c36d8a5490c321840a240eb8b9635d407550f585f60952879c5290e2143c616787c6a1df21cc41e50ed8a524242875c019002a005c49a50e98aa201ca663c381198d439e1528308a1cb083c7f5869aa1c7134c2f550e18aa2204c870846b02f62a4403950e18aa20aa42ad8072a1bf0e44233846905fe05ec039488d8f0a22323ddc0e306751ec63dd87b105614376201840100e5436e1fe8d30a19f0db41b389a2976b2ed486790d99006435e3148f488ecf101419c8803055a15443b350d590263782869c1ff0671433e3ad8f489dbb3be48678edd21a31dec78a4edd88523b5676a8edca19f3be476a880b168e192c76ecaff1db909de13b8016a19b0f0c0d1815aa1970fcc1f88072a1930ffc1fe8072a18f2ed4862c3fd19b9318e19c8c63067d404e14d90129f7b0a5c7de50c386c60c6410d8be4a183056c03981a307fa09bc1de50bf8f161e3400a50bd8d761b244e44fdf94c21b544e8403180623f7a7f1c0311fc53f960188fe49fd700c47f54ff180623fc27f6c0311fd9003e018800e9e9300c47a44b2d80622cb27a9c0311ea5354e0188d529bc300c46f04f3780623cda5c2c03117092cd60188b34974f00c45d341438062050a5d1c0311745367e0188d9e976300c45d84d99806236626d5c0311b55365e0188d96802f00c400b40158062005200cc0310031341e0188d0699bb00c466e476580621d9267ec03119f9357e0188d5e976b00c45da4b0780622c1a5dbc031176d2ea60188ba8962f00c458b4ba580622e9256cc03115b1014e018805280ab00c402a4073806201ca555c03115552a3e0188a8ea1770a6c7d84c6587860ef40d18c64a173169c2d48ac6a16f1aec0fa8ae505360caa85ac6670d761a0a859c7450e2942c601886230c3e01ca857c1791ea942b60738ae0a01b19a480650ab8556085a854c0311e92200c156833e9d2b00c400c8e94a14f00c466e87689e7f00c41068f3f0d32153c7f550a5883e283a851cf4f21431f3c1a94fef80623fba570c0311eaa0cf4570909f855642760c08410a1370abc1568340a133038c1c2833aa12f00c45478712955b00c4556509580620ff45564e978062006474b509382ea32ca230c1ab08c1424638b871105ae09f2761c2eb1d85423e0188017002a006445f508d806218943138f491aa5422e0188813028541de36b89e50eea1f5483b89daa11300c425886930d3235d42a882ad00e541de60389dea0df27945a089de9e9f08847a746d78722205c36b45718ae2121c2955055803e149413f418f995a16943ba818e99670684659505182da2a9a827c14f078540f61398712a0231dfc4f150038dde266a7ffc221044a07da769c6130c1a06447694ff984c20ac2082c10501053f860d380bc9c1b38343e44fcd872a1162755c5691d550d5e212831706ad3d6e07f80829e9700144e94f3999062792059c0b302893c9e38d8c509e4b0aac1de4f1b8efe2d62780c77f20ad3b462638b589d6f131c35e8b589cd30c5c4e94e2b8a8614b270ac6390cb937be4fb81f3137532e60368634996702ec0ac4ca58d9e12646594c8f8062005478d4c3f8cce30fa62dc10101de04fa54ec5a703da2a72604cbbd0c3a05d45e1c5490c692ef62b4853f0b3d2d465dc861d02ea2cf62a68634960b00c400b8019002a24a2574c4dd15c71414283854709712b46028825e9337014412e499785b601fe018807e89c31f3427049938e5e31724c7c2330009262e1bc8bbc921f1ae448747918e523d6a3c7c03102e201ca318c78f011a1e42316c62d00de18c2390cde50e41261e3e78fcc93071b3c5ee48ef805223ba4bfc6c9159925ee01e8f4a92ef0c840024973807638aa28bc5171ffd058e04a816292cf19a47fc496386de385249ec6bf127915ce2bd8572917319bc60448918d7e3ada440c6691fc1209e04c89828fcf00f479245db88ea3ce22b5c2d31cd10bb62b8905084c7077c571423981763c9a04fc5050ad6142204ec031002e005400c892c8137036c05e408180622d4203fc0171bdd01f651a8879148500c682a803080d3084434d40678d32019624585c2806300c43f389968063209c4bb80311316019c034806512ce1ba403e897b11722ba46478c5b0ed101f6018898b104e25dc03289670dd225cc040807f00fa0bb475289870b6e098c4cd88911326026c1ac837912c640f42fa9002813725cc03289670062262c41389770dd2020403f807d05da3a9404f809b013a079412f8699071e122c6718962813b020403f807d05da3a94187882712ee027c04e8239065e0cac4b180bf078e0e3c6a38b0508c9098e018898b104e25dc374808100fe01f41768ea5013e027404d87f30e36098c18785db12c60e3c12f825d03ca086419780bf1102351a2edc08100fe01f41768ea50062262c0668c4f0b860794245869684c7020403f807d05da2cf2032c2630bb601944cd4239810201fc03e82ed1d4a028611c8c4e80cb1fcc38d88b912f6020403f807d05da3a94119882712ee00c44c580a1013a026c03380650d2a1a4c108848b003603bc2e19089019a25fc4b185f50a0e17a409b48b9904e25dc0188b5f1315176e1318c5b11721c6c4bd82ed0bb62b4245cc0311316) (ReplayFast.packedGroup 6 0x1472dc9bb13a627c472d89a08ae7007c8f08573035600628f2c8212326479490e52218c2e1c442bd87929c77171471d521d904211348c98691082a487425885c90b8a10cc8f48439034e067422592210dc6135c2f59196a4473214905522180ae001409b89fd1376274c6d29128a43f301c4f8521d975e38ec2788439034e486e2f587d6a43327f464289e6a42f2cc4501521586d62ad28f0c01d0a5247825d4c8131751484e50a8a2b189628c2410d169104147be8f18634904347bc410521195f628ba907d0111515483651a8c23148547d657d8a66a3c705fc8f14821889a208490685c50c4612c420a91e909ae47d28f4c08b23d1483641085c9089a1a4420a86e3241a112c219520d800a2bec4fc520793e203dc4d05203a1ba443a410c44d0d22153420a8baf1c76391427886e90dc2208431391f5a3ea465a8fcc005235327bc8b985ba90431534410817f0c6944f686e8338904345f42a68415091618d40ba8821235244f2410c5eb034e187421c808d104147de4f7897713b1478e0c0833ea3531fdc1e3833f1b663d6461191a907aa27ba8eec57b0031113622691dd23c547960d58438a3c747dc22691e323ca172425192072162480c8fc520b94b22e2452152038116022490187931c85482615087169a1709c46858016a40f1bac3eb5203834e480a902c3d5079e2752901c1a3017a020a900c9ff1d6227428ffc9fd23fb2cc450851fb93ee2cc450551f7889a47dc8eec1ab0c2e477421c51f7889a153477a91f709f617ac0d391f9a32610e28fbc54d09763afc31185c523e511368b4844ca24f466c3f99126a1e30b7487851e7a1ba0cea226c44d23d610e28f1c54d1d7e478c25b51a3998a1f1c15282a706020cfc787c00513f227dc4ff8def20193b9e40b8f0e889b479c04691b72162188424582d505ba10cc77986b7082a3b9c787915f089a468c3d851f5a3e617ac41081a723d147ce2f58cb30c3947c64ff8a13128227428f7c01d090a47828f6cef31dcf466c77351eb8116068c410861ca3d3023421c51e7882a2e5c8f2cbb9175a478e00e91e1a3c21872773c7f31dcd47860ba81a302b1477e7f7833ea34f297c8d38a6ca3bb0b7438851dba1ba319a8ecca67186e27428ebc9f922e631e28d4c9d313c646a44ec51c794ca471c5364ff79fee26ea8eac5a10af9263e4fe898f139d474e2a08485096947465898a6aa39f1dd44fd4f599eb2270a8e6ca5514a646c44e351cba1ba0cfa8e4c9f112ee276a8e3ca2314ae32dc53451c5804a23928e1d17313e2470661389a098770c4461d515395f628326c0c6370d6e19646c0857b0ada128c25380730fb63c3c8a94f5184423d428dfc81b0f8e1bca8dec821090a021a6f7cdef13a546ee3bf8a66a3730e2419d51b789ee151c2ce51b5842a0ac28d9c015004146c61108aa2a35f29c41ad8a10a35b20543e351ab83ca09528c5c0b9231546a618b8e0ea27b44f453651a7990629a28d2c4f70a8e12ea8d1c1e50d0d467e348919ea343080c158519b9aee466c530519f85b2467613a81e2a337299c38e8a6aa33328bc5168a3113821dc482b5197901620243ba9148a32b27f44f7898b1341464e16e82d50e25463e8c79191800a27fa8c7c005231b27dc64189faa31705c40ac51898d6e1b9c00289ed13e245b44fc4f6b9ed627928c3c1ff03c546165fd8a669ed7276c4f18f6b13ad460e09d813d02ee03ba8c0ca310b4628fa8bfc66f145d45f65368a6b14ce27448bdc76f22f319bc4bf51778442271a8bac9ed13e22f048b9c9f10b4627ba8b8cef322d545be52d8a3b143a45b626388b8a2d71a1c6c689e303e6272a8b4c6371889459e228844f0f8d459640491591b1a458e5068bbf13c5458657d8a64a2bf4564404515d9de620243439158a2b71dfc53251598efe296a8abc30710361f1a8aac38b21a5451e512914714d5454e59f8f1aa2a30e2c19c4f1b94c6297451f91411e35453e53089d115ea27a28a6c77f1019452e521863f14b144de89b8a3aa29328fc31f8a54a28f290c7b58a66a28b45042eb514397f6298a8a0c4c714413b9e5358a671dce2982779c6671de544fe11781e2a27b29a45e68a64a277290431f8a569943298c4e68a5d14d232844f2513985fe0ac289bc63f14a144d619c833f071203b2899c6690d0d44c65168a2f14622ac4519512f8da22702896ca41147628fc5588a3ca25727945e689e2a2530c3c55a5127a24a29b2891d12313cd44965358a6715622982891c9e513c62ac44f0512187fe01ca88ec4f50a8e12d26f9cf2b0fa610ac6f9449182fe060400a80190922447445f83171662321449688d106760e0c70088c4892301b40c08175078609fc0378fe5082a005400c87f310121c6c3b687110a562494036816100de006400a8035116e223c1d0814f155a188c7f2817f03022c144988415086e10ec40586430c8a447440487f30fee0a6c3c48a7f11122a9c1f48491061e399c88fcac7069d44761ac83610676234288dc73905362aa2559c5211565368e6d188cca23301cc2908d96a22f1c4c3a38d5f222b3fbc82740bb834202ec08551138432444635d905aa21f08341c18340953b2b9c73385c3153a16ea886c7c70f820b2c14e86e3060d442e61185bb0b4a28da884c4a10a06441e29f8488a20b01cc86e87baa207153486e51018dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x361c4fd525d8ca6496c5d690b10c2e09b438b525b802a2c1400b8da29bdf09b4042822903c535c60cf91251bde2d442e48d7121614966535925594862d0452c4d71a4aa35c492bca6b18062c4a92ac209067e0f1c15087130eda1fdc929ca8b13fd493e04487929ae3486c6b88c8313ed486e4fd8c8513c944960cf9124a27f082419c50bf9906283a6f7c6f5033f48dc0cf44fd883e27aa0cfc4fd0136122c85f854d1c762eb48588ef524620c0c6f790dd227e493c3d5846b173a067c90d524f9bde390c04191db053e1c4a89fc54d21ba2eb4858830309fa026c89f87ab08d6119c1c28c6ea27f15345d690b10b921c4c14f91ca84ef09dc38950bf89fa122c2a68bad0b9242c425b923109ee42fc044924f24a6186c3878def227e020c05e895901fe0e7a89fc203227d494e928808302a618740d480bca4a309c438b524f9036493a85fc81b249e1e3485f878b002e24a44968b31117d493e6b987c6a49b19543eb524b940a49266038a089bdf00146f75247803642426f7c9f7137637bc74d524194862f045124e69861e39a291eca3d14a648f45a144fda46e13f2570c63715c113f67ac84fca3471dfc91e4f598c6e122c570c6b715c13c3e1b589ca95c3202c5708c03884a27fa570c425248113f68d191330dde44cc27e84fb0d6e2d442e4923b15c23c3c7ac838512bb04fc4ae8c0302753d6691d8ef31eb12b8635b85c9095a13c427d85eb01e2491c1ac8da515c236ca923cdfb1fed3d666d28ff7062e10946c38dfb0fa617447ac524593fe38cc5335241a48227da921c317084a33dc5458dfb1f6e0a3c5a383d91aae00e455452419b1a27e2225c44b13ed468e8998b5109ee206c35b85c92162468c1db923f93fe1064509523d93f21064506523b93fa10948b0523983e627a291bc621175948d600a8158a403347c23551eb93fe29b44e88a1306d6105c90051338a9a12da896c1f32265112e20b8a0a876f47ec3fb8bd518ed026e20a844b013644b48cf83b70dbe477640491b58eea1dfc53143b7889644b48cf809b23ba188425183b723361fcc3ea9146876f112c04d912d23ba42c42e4919f23d6007c37691b5086e0fc41db82151b030e1c19d43b7a3ba42c4225809b225a467c8f58485090646d421b87d50c46007c00e8d81076d46d63ed91b4a3bb112c896919f090a026c2a6848b09761bac35b91dd23da32c61fe8cb0a3bb10548ee8072a25b153404d83bb082a179e3ea919687771b7c37584b68137112c20a809b090a179c3489235155a0ff45d39237103e115415883bb225948de04d844b233e47ac2f38691246a2ab41fe87bd174a10da3dec2d5059e0ac22b9c71f141d0ede30e83bb076e0ac43de8572a46b179c2a6844b0136121425584150c6a47760a7912d972e18722f3c44b0136467c24585e7225a1884893519f890a1c5c8c98a7d077618740d591dca25b46942f3809b09061214225848b23d6467c55683fd0dea18c491b9235225a032291bd237085e0064329857ca46f2ab41fe9234a26344c4896cc23225948d640f8802a33f179c892c48b0d6e47b261aca2d184628ea2f3c09b090a112c2f390b11ede026c2f384a321621214225848b0d6e1be4180912521620fc420a8b970c3a0eec61a515d86c22782892c5e70c4247ac40d91b5086d342e5058bbf13c1179e04d84850896179c5568d0b1edf09cc38b4d0b8bce112c556848b23d62e941fe86b7086e105416a82cf186b0ac40f2915c8bcf45a45a845738f620ac487887ad05db15f400c409b8896153420a8e3b0ae6172431090b11a1648c440c91250d2212c491291df232e179c7b7843107e20bfc15883bb04de0bb4118809b186a474204dc46f04aa31bc092809b007d30d61ac880b0c6e44ac61a85ea8bcf112c2a6808d233e02140ab80bd0bce302a892c5730a9a342c918844b091618848588415244a466c8b087f3224948c637186ef096d48a651e863f14a5342e6858573245248c2919c43723d706ac8f552319a161bd2728ce51147548a625886fa9a1715cc85885c90896153420a8d0b0d22477c91483f106060ac41399161245f36cc916c80920222bec915d12913950bb617685e50c3948a62b986211a1612c471d881b236a1f5c7b7d2291ede10da8dac08d236e43c2685c5730c4242c42e48e3b0896153420a848b0d6e3bd4915842f08620fc41818d0b245a1f5a685d14f245e09cc68591b4a45f45c48af522da1620fc48ef9067053e0f0c30c82390bd548ae2a684b709ee3bd42b986211c76206c87887d7245310dc0d381ab0bd5489e5df8a0e8ae738ec22586b7175a2ebc34884fd09e21ba43708572a44b464c13987130e2e48762938792a3cb28144ed8821977e290a2b9cbad0a9a122c2b98820958b308c49848219042464c91091e50a4e2b1438b51e5a3261f5c2f58e45834e323a410c41510422ab41fe8ba7103e115c217843108a21f5c72280f1027a17ac8e692110c6e194c2e1865f021e3f1a722d1e51b663912410c41523ca36cc31a881922fa01b40bf817b03022084722842f01e20c2409b839d08dd479653289cf236229a2722d2110b761f441a84821a2562efc8a945738a9a478c7f88635001e114440f444d955a0ff45d3444b8a9a11343488821232615cc71d91e50dce1b9472280570b9210cc21c81a7033a1f54225813723c3) (q (ReplayFast.packedGroup 6 0xa0e984912505062ab49848619013618dc7a28ba523450a0e98486371b0a153498486190136122c1418fe515c10a0e93a9309260e4c042a68f590c6a06040bd806d003e186431b809b077e0a0c97491a2a61b06247ec52759eb24c2431b848b24e93d669868621260e12ac9848f58a61f29645098c2d136d4c3630c854d01363f92985cd7f10054c269838dc714f94c1e30c854d01363f9405b530584de0f12981c9ff1486304c51a53018ca6195400c52ff87de0e1c97ec3bd0596119a97dca1f1396278c517831d13610be686582f900e54be65168c11147536368b68d8d0fed2f7e5ef89a6a5d31b8c17e846b0f564ba297bc9d903e6270297ac81924cd4bce1f882f8a5e3202c95b8c1f21490be613582f8a5df107c50852ed96a6282a975cc3113454ba611682dea5cf2874972ca3b186628b2962c26b258a0ac2971c36706d626f2970c8070efe4ada96fd1b516754b7661889b0a5b7316488c52d982fa02f26d0c77f13953636779809322de201c34186871b1a0b1c39d802912a628f450f8da114a545ae779919d22d64b5e91c8686a5ab4afc8a78d8d259936768db8d9ca5a71adc13792cb077a08641f891b510122cdc968c41f14194b3e5a9809ca59b299452d89e3139607cc56e52cb84de078a964c30f18f14b1e5318b4114a544b646888cd118a44b446b52c5848e0b7a91cd23913a14b0e5eb8a00a58309ec1e2517b816e026c8bd854d0b9242c4635cfef18d6477a95fca0b22bf107c8af52bd87de419a95dc41f2573282c3928a0ca56f2d4c50652b58c6e30328bdc0b7013615345d68baf1fde1b9437083bf02ae45ea099c33f02660ce28b6ca4314ce45b4512519da2b2201a6cec017233a367416687c6a5671e548ab52b1989a2aa2957c9c31e0228f28ced19d002d4ab6508841f22c140861f78f2920414aae7f9808724ef1c446b88792a2f71a4437484af1fde477c1de83bf0f1e09cc1378923118a235c8bd8020816f315c91b80b6a4a7112c8af51fd800a4a4494989f713761b444e940b7816e47f42a683baa48b45645f451fd98ae47f48995223810a021c041925aa3fb02dc3788c57231e02dc8fe85c919f733ec858521b94c229ac4e8920d8eea415a67dc7e319f60aac19d51fd98ae2eb28f7d1b51515315e05b86e50dce1b7c34886b718ae172467d87d51f6946a64bb8e4913c93ed68e4800513da26ec4fd84c704423a8e3ba86b29c7746d490f4cfb8fc60cf262bc0b70dca2eba164c9411415067e19f8339071a03b205bc6b7033e1a4471d82c90c422ebc27886e90dc2315c310848b016e4a4c8fb800513761dd42dd84d78f9a25fa05bc627155a18842a6848b001e102c40f84d723960ce405f838501da02dc2f586530caa185c00a8d7125563fda26bd2ad23510b262a6819f0d22122c35b84d70dc21b8c5d785c9059227f45368005239647f2164d0b119f6173414385b70c123ed421d830323960014478893312da27b44dd89ff13ea274c1bb87f70fe635040e983c7056239a494b82711a7e2ad445f842b01460b247514fb59f6a4aa28f5d20513fd3ed619f83c723d533ee143809319f6472c00288f1126627b44ff89f513e21fdc6038b430c7e1e246d0cfb51fb133ee93b8cb593fe290c5098de714b1135e26b8c5794d21dd45ceca8b13f9135e71d854d033e1a4404d848b0d6e315c5d786fb0c4617248588233050e206465a91ef08760bfc26b83c70fee27fc4af899914d6296451287751896163c32186450f4a3be467d44d7a51a119c1c781c91b42022c5ce84d70bd547be8f7920513fe29ac80c8a12a3df0cfc15092450e262db48e7c76d24a532d68e7920324f61fdc90d8cb513e2488c4ed51cfa4ee49ea62bce3b0a9a1a4424584f109621ba490691ef2322315c31b91ce98af17ac0788e691b66486c7248c5713754aa69029190a41b48348fc91a916624aa4956d1cb017e4aae2e18e4914614aa65018c2314094a9e50d8a3918e2294a93bcb6d24ed4a0e64289da996b4a0c1ea8cb4a4ef0cfc902c7f7240a49dc4e951eb8fee47aa952c637183d4a8e1308cc50e254a56951877f25294a8e4fc928913954a86532929f986e273a94ed23d0efe487a94dc9ed0832280293ac8070efe28f46118a2ea347201c8d1880aa48b46d49228809084a27e44f6927513e94a6654584fd10112c8e86e8b229087361c42189f8a52f00147fb529595163fda949c9fb12ee2792948c9f912ee278a947d261100d210e60f89fa85930b246f988431091492e40d910d0e25487e9258cab243e27d2946c49704a611aa945c26d05f30be41585289862e0dac70051cf800a473c403402d8a4e00b2943c419250b27d431f89f0a487490c4fa4cb593da32d44fa528393ae32d44ef528180aa0e6c12a527f947a309c4d8527d8f4a0a543cf527b94d629645218cb5144949e626386b2a4ef0f7c4f54b15962a23b293accb713f50e661cc8134a4e73d444dd5271944e2f0450a526f9546294a936cde5130949ae4fa8b31141149a65018b3113dd499e233846b071e347a8cad19513a5499634386830e6643be87781f6833f48dc0cf526381f225ea92ec0b7008149361cf8958a24b18dc6c2d1b5100d34b66968a2c9ae31c4416b871697d32a2c4fb419f9ae249340cf91251ae249746c28be90cb149760cf912524ba35c2930c77524bf) (ReplayFast.packedGroup 6 0x476433c87f70fe6074c14d81e9082a2024908880b15f61e24322898d12a6287c4e58a7f06d608841a788b50fa23b9439e41e98bc20fbc33c8a8d077a055c0a7861b204218d4103853104fe0acc0428489097a22e44c689530e7a34fc84241db83d20c4c10e81da87bf1b8c35b92a10d6e1b8c04d83de8bc301c465c44fb938e30dc52943df8d3625148ec87f7078e0ef420a922e85071f5c37086e301361adc02b82830d360f7c1038c0b0bc213ea605c61d0a863fbc48bc3bf07860b5413f45e182ae05d430d815500e6072c2a489170bc2122404280872565245e8b684890bd204dc19a813c89f70e7c8ec87f7078e0cec0bf807301da150c5b443df8d3634e41ef8945209d0f7e34d894507be0ef420a84fa8f7327445368a1313d20df489444fba2c2104e538922c87bf0aac209430d82ae2a32176c36b22510a1615583c085071a6c107894505560ef420a91f5082a2bec8b14133870e256205bc01902aa187204dc30d01360a0c05b854d026612ec25c86f1260e2ee430e8627003a0a140ac808b24ee47f2142c09b061a32c4556409b816e04cc5dc854d09720a0c186861d0c4e007425d84fb1dea122c04d91f302b2022c142927722610a1605b81331772153425c8283061a187400e8627013605640448ef5097613ec8f98aad050a2a7c150930a850b12ec37784b9003e122c35b8ef3050a47e40078f490f6207943438c34813702dc0998bb90a9a12e4141830d0c3a2ab48d28ef501360ff47b7815505da1bd4318857d00320bdc96242ed816e04cc5dc854d09720a0c186861d02aa2ab41fe91a51dea026c40187ab05d90e661049134861b02dc099828316a108ae50883df13cd04ce3dc80b70456315c25282830266189c242861d19661f542a6930717461b9c00e815901120c3400f819901162ab43489277050a0ac47a480ef00ae1f8409b91ef1cb504ce3eb854d0d2208ac62b801f090a12943dc8aad003a189c141861d02b2022c0448917033232cc0a08483016e47cc303813301de0e6248bcba5162e1bec93b82ff122d0e6673483990dc649dc40f8803078e33d459ec9f917ae27aa1ccc057073104ce7a48132958b270c3028a3c8f7308ac62b8485050618740ba80b716790bb617683bc89ef2f3451e422b816e0a0c2a6822b0dca474c30e817500e6322c1fe87db174d13c67f7819e84571ee434880b70506153404d8f1b155a189c1fe8ba7103e0be48a784f109ee3674318912d094a122c6058ac50dd2129427d869122da08ac965514fa3a612d42d08f6f090618c430e857d02aa006278dc54d01363c6c039814f1fc944b6989857c958b2b140aa930501052b1600b8ac521d53c6e05b854d19713b9e2b98d8d94d62dbc50945738fee1fcc895916307be15ca3dcc691016e0a0c2a686e123a612d4241861d02ea05540398d8d07fa2e9c3dc87ab05da1ec26c6c0b70a9a1b848e982830c3a322e0ba863494fb08844e044d9977e28121ddc209067902de6c6828309b21f541dd86210c46122c35b8a7d016e007424284a30c3a056404592771de6451c78d8c8b22dd29f626c83bb0c42026c24586b7225913666c683bb0c4242c4141854d01361adc37284ab0b4202dc6ce8f4502ae186c0aa87d5228e1364135931689b318c426c857d002e43ac8da916487773634141854d0dbe1f541dd801d0dd61bb475f862121621724311809b0916187453e914f02b2022c04491b70f2a3b9c94e514fa2d631ac95f92af229e4b8431f917197aa294a8b5c8170606432c23584670726347a53ecd8d0dbe1bac75f82830c3a153437683bb0c4242c42e4809b14fa2a7c6b88f6f0f161eb4150829f00320664935833f255145964698c7111ad3636310809b09161adc6c691650de6128c05b912da25a47b28b2cd8d0c4242c42e282830136122c35b8691096212ac05b8d9d25a63d140ab802111ae45b45e6927a9b3b4c4c7b74d8d8c4242c42e486230b8a0a0c2a6809b09161adc6c68d9d1dea45ac24284a30c3a47cc7b786f902aa45c48b2820923bd45968b28a1317ae299a8b2c7f3257645928b8c3012196499c1de87b90f560bb613582eca2d7363414185c50a9a367431090b10136122c35b80b722f648c47f281570c3645b47b7826f077a0f1c86592d49b3b363431090b10b8a0a0c2a6809b0d221b8c25580b722d618740ab815522da09bc0f19311045e206c0468d9ca2db011402085eaa2d7186c7f24d8d8c424c2485885c90a9a122c35b8d8d22d6128c8b88ef322da0edc3f9916f0e4a1a1c5298a3d141a07946038bbf23be40428b8c48514fa3dbc3b6921ea2d71884984854d0136122c35b80b722f648c48968ef322d644dc8b892d6a25b42c413993149b1b188498490b10506026c24586b7225a1214251861d0df24c648b687f322de1c945298a3d0c7e36345a1531986062a7c6bf82a124cd44b698490b10a9a026c24586b7016e45ec91890cb042a0efc1de815704de44b210ad0cb04e6335c10a9310a613188404d86b7096212ac05b9309262a45b498bcb6d07794c5685887172627186c7a253118606432c1585309895642c42a6826f04e63f940ab893511ae305c49253078dbe1bac25d5301939a08848a152e9a1960f0293ac9ed189627d28fed1fd0fb6003a5d1c813174549ae23587e908c93d664f689bf12822802570d26b14b1))) (q (q (ReplayFast.packedGroup 6 0x1c7c4e54585937645e44fc44538b0a1384623868d0df6495c10684529dcf27e44ff8bcd13f516162708c470d6e161426f86e9252639a46d991a918a724cc4b689bb0eea25fc110902f1f6e201c33883530d6617542b18c528b0b311c2c284e11dce39a421288091d0234a481cc3d51f321c6c83e4d0f85de1e9264fc4c7193e343a773c4e1188e27ec3ba89d31012107c4f5841513fe31d462386fb0d1a40e434d81e5049a2b741e3881908cd16162708c471dce1adc374860923de1612892c36113ad2d2e1b089d88b0b46d4499896d13fe27b44fd89f916961c7c3cf88071012163c2c2842d08561942773c6b725293ab6110836b06a5311e77387430dc613843468c470d36083c10390910a4214a40398ead139e27f4491814d01ba02f407887d7062e088408089b506d20d4a756c68d188e3b9c3a1869b041e138410386e10dc61adc3eb81e5212214a42908073224a3ab44628317084a053406e80bd01e204046d283509d5b0dac848852100e614a40f28ead224944a60788dfaa24b27b44dd88bf1f1a053406e8221017a1f5c080823f00922682623c4e11dce1d0c6238a6d13ce27f418883d5210b109483ed2a3075941ee1308ce0988f138477387430dc61a3435b8c469eaf19cc7ab4c47a0f6311c545507b9cd236cc58a893312da26ec4e98221156a0d4c215907b188f1db4623507b900e1abc76086b30fce19c441280a5157d3b9e27086e30d6e3b9a1d1c3d707b20e8c48f8deca0e714c40394f8d86d626ea346c68d01353b9e94a923a9737278c55dcc37137113860f4868f1dce3d4c8f181e91dce3d4c55d871b0cf23e343748b9b0e361adc31187f3123a257c4e889e914d628d43ba822112fe1e7c27086b2a09f107c5094f8d8d6e1c6c7c650219016201c3ba90a49f1b1fcc5128a6b14b21dd45ee4ee79dce2aec0f48f8d07ee0a8c8104a9187e22a42773cabb03d23e340f482a31dce2aec1f89021a36a242a7c6c5510ed13b9e7738abb83d21c6c35b87430dc61fcc8ec444d829e2aea209ca25098e290a0f4c09b03d2104c34d87ed089a3b2c6cecaad244a3672765c6e30f562514389441383d2026c34d896108262a1653286b7253d104e0f4809b0d36104c4b0c20b1559104e0f4809b0d36104c37d8ecb0d361fb44a291b504220aac5d3900f103e2a144a282110556403c4b08247086210bc00c44138dc61adc950809b03d21a6c2098ecb840a2ab2717c80b15f648a2209c1e901361a6c20987ed841e2ab2209c09b03d21a6c5d286e30826091a24bc61b0785104e20a8412848f0844155907283d3026c0f482471c5e125c7c687ec9c5f3fcc13d85730a42149c389820500e61e4c0a7919325811fb66058ecb1245125e12381e90136125c34d820d041e081c3f68f8d18163b2c71792ab010e020c04290b10a42124431a4497848e07a424b8f8d805a185c93b4e2f98163b2c95589290a42149c13d8f8d03c5125e12381e901361a6c6058ecb092e24a49558a6b04f60814290877500e6202420a8e2e892f026c0f482470d36302c76592ab092e1484293827b1f1b081438980730f26464c7174ecb82ae2e5c30e92252326148429380731d96005224bc09b181623440438085255600843c985210eea1c4c4048273128a1054039824f030205ec5df84971259302e29484890e2215e493b45739fe609ec0f185270e260b6c3c9424783d24494123809b0d3607a42b94b9b8fe629b22b9d1b519b60834103820f0ae52a16462917911ad15ce5cb8c0b0c361bec3eb917d0fee0f1c1de827f010a0ee62688488848f07a48da912519b62a1437481e9238e2a1437481e90c62026c35b8f8d050a0804126824707720f141de82df02ae05541e387f717350ee65cb83b90c3a150c7f243b9829e01cc13f83b9010a0b2c28e8489097a4bd42b98a6718e629aa7c6ca8501363d16105869a9737299c5358a25160a24a45a585231736290a5cbc1571e8a0efc30e90b10302150c31a4a8583d22a148da8cda950b0a140f48945077a0f1c3fb917c92c32a14043428581361a6a141c945050a08420f4c28303d21b8c04d89610d36083c31b8b97082a4b6c0a783f9077d3bd61c2910492c325846e38712850707a478d8e5b0dc6026c1418e9502aa3bd434d820f040e187485885210a523f9431a89231d97069c7654ef59cb63c6c74a81550c3a148434d89451dea01cc792c18107853bd615583c29d2b005474a428383d21b84371809b0d6e0a0c34d81e5041e081c3eb8f1b1cb63bd44e88a25160a0554110861d198e148429489b700e6020c0818ecb82fe02f2141c1e91e36396c371809b0d36251438987170eda202420a8521128a3b2c0aa82831c5e18d278dc78d1f193bd672d86790fe61fdc14d83c71fd23bd40aa861d077e0f0c29084310e1e16749254ef5a1621bf43cb8019002a3cd424888b7006a074c69f8635223214c43b6873d1012230c2158afe9d97251400b8f250421396e293878b0e2133d685887f70cbe0a1c9864cb987ca3b2a0f4c6e103d218dc6454cb387ca1fda658c80b100e0b1c85887f70cbe0a1c83d4c8b900e1dfc4058807058e49b44a9891114ce287c529907d0fe50f7e3c48afe83d307a404d83df2162315e107869a986b3d1485842f395fe21f4179428387820aac85841e985061b84371879701361adc1ef92a109f6) (ReplayFast.packedGroup 6 0x2f1491888eb05292f1620a8419257627ba475ca2b0c7e289c333863711c6269c2fa922e91c706ec82f86650a7242d214ac645043e199c90f864314fe22d44498b0b0e7e2a9c85a8ae50372127423986ad0d62201411a844683e3026435b821f0cce487c58584df11c60174030893d03e20a5474d824309262f1496686430c8a23ac57f85a91062013406185bc978b24f4333921f1616404c8fe92c491c71adc26f8bc511c64b365d28a0891c71adc26f8bc5258a2d1c47152c5882a10644fa92bba1b62ab2471c6b7043e199c90f8b0b11c516e62dc880905720b0c11e4f71859207a437c84df0f2e1adc7b888e9125625944e889c71f061fcc626873b25514ace4568f809ee30b240f486f906d63dc2957c8ad02d641462c986649ee31adc26f879720a2266451a8a59178a24f40f882951ee1414604c88911f061adc10f8667243e2c2c26f905114564aa6321864514fe2bfc55388ad0b2647e63fb816b0cc9414644886b7043e199c90f8b0b09be18248288bc5843e199c90f8b0b0c7e190c322922b178a212204cc099012a19944c25051a0a22d1c8fc52a38c86191453f92a191c22a9a10fc21f0f12416a3c7c415247e3fbc1de8cd7077e09cc109878f067d48b61398072a43f00f401d86b08027199c9088891161607cc6a08687154e20e441e84931136487c71c8013105141463339211189a2c2c402819720b61ab401d856320a139e64b483771cf141469168650859307a41f386f91392414493d89f7174a0b2293dc745155a09cc1fe8a9f201e233466b8e5b1e360f0c0d18016a0a32984516894f1312243493d87cd253e294432186450fe61fdc2dd85bd14fe0a6c29e9050a53f1e2428c527b945a253c4c4890d0dfa137c3cb86b714a218fc32186450fe61fdc14d8acd0f1201ec4248a7f1192227439e921f0a7a395a80fc2e7203d3c3629e87f2978b227490f43e783d21be43cb86b707ce2f1452d89cb1e1a49ec3108a67100e1e245b3891112a6263426f889114a633bc7c1929d80c62a9c94bc8b114fe164c011866298ab1adc2458c550135198655385930372198293dc9cb14b63bcc93d8ba5256d4a5614f8f92a4f728bc533880b100e1e245b3891112a626341908891242248ec9258a52a4d730a41a48c10a4971fcc6778eb321761fda91dc8e100d53c365e289cb03d2296c4888953131a3bcc37c84df0d6e3c345d28a53141a1884517837d0c8a190c31f91fd10121e24424889d243e0314918d0131279238e1be822111c647e28fec37d0c8a190c40284211d8248ac424893d03e20a5414d8835048625240264f0d94ce272c35b8f0d06d618dc529863f147a272c8fe89cb0d6e17b4917c2210d620d5425e80f10bd547f635b917d900a2b32786c36b145e3134448891112a626343cb91fd22fa2d1c5298645245601ec0f5821d110a3c32916c64f14fe48a4553522b8c8a03128fccab504420c648fc517d912245f2914cfa10fed47f65178c4d112224444a9898d22fa2d1c8fe521f8016087426686b0a423126c39c8682a3fb088486191f986aa0654062517d945e24444a9898d100a45f28e3c55f1f712f165e291c723f22e945eb89bca3f32f544e851f5923e11ec26685111146226a8e3c77f1b89173e2b185cf08fa13325e2c1e913922aee35b8c3687cf07a477987970d6e0f9c3f88abb131a254c4888a5b13c6272c7bd81f30d0e188429e8a2f09262f141438aac978b0ddc39f88c3119221040678ebb178a0cba4b9c1f306ee1a1c2498f7b0a7a23cc4b9878723da108c8e351ed86ee2bfc461873f00ba42dc18a88eaa38f404c39f88c311922bfc420802307ba11124b9c1f306ee1a1c24988f31d821ab435788071012158c0cb87e712e639c40094abb87ce2e9455d51b79172158c5fd879117da2bec0cb82c31e5a29fc06788e71ce22b3e18787d2957707a435b8bfb15f61dfc40388b91b6a3bcc30492bf15762b3c20f89bc959f1e4416185631cf210947bd81f3159d45ee7a1870a87cf07a41f38a6113a246ec6e243e783d21adc8bd83e6a353224c24e517d900e1ab476088090ac6065c06243e79396278c1bb8a5b1de63dec39d891112a62634966922b07ce2b3421687018f0e1c028bdcef30efe2f548b5cacd13912b3e3f386870e4e21dc45184731e861444567516589a20112872c07121c93d161be837f1339311e3bf89f888a718947a441e988a61a340f48f450e961a6c623896113fa1fb40024c478d1a114c7a2874b0d36258434684531e8a1d2c34d8c47181607a435b87ed03ca1d2c4a28db31cd21c4c38b876d0a4e1e4c556862105660a1c102929323ee021400280a311e224cc4b689d3137627d46958add065e088455a816d06a6064c46f8e6ca29f27bc6558a029e8b311c8da81e9173a114c8a78f44a2c32a2c4fd4f4588a6311c0f4912d0d1a3d1259eca8b16793d167a28aac83d3114c0f4914f8c4e2cb2765cacd1395311e229868d0eaa311c3f6869a988f114c3aa81e90dc61a3435b92970eaa1a6c7658ba705562ab2270c529181618740ba8f5288a7114c6238a690eea13845ce4c538706314a79bc5fb14ed314e1068f370d35114e2708c470d6e114c26f86e9229e314a347c68f0e9a3faa8a7ca8b24c2201418b8775242a2732629c9fb13763e343ba897f0f9e314a896d1b523de161283ec36b139a)) (q (ReplayFast.packedGroup 6 0x273c5368a330df2199c04a8a57112231644fe86b7242226544ad89190c86191410f8ea994fe3b645534c5987de316496b8a8d077a14841f3815504f2396c00c4c599cb61ea621784311d29112e3c5859909a61ea204ac9cf1422025422584979c0627f2225cc4525ae01c4290859b18b2206c8ab4215a01e248a04aca6d013618dc10a852122761e3c30e809507cf3fcc0ab8922842b29b44488a330cce1adc52b86430c8a484404a81f1a5ae336c4ca895b12321e2453f8aa702c218d204acb3113f9004e1f38013092e004c31081e9012a112c1f38013000a27dc30f8ea903e21db44048415042a42c2754c1e9012a112c4f08a6112cb2efc505444b812a07a41f3801301361be430f844b12ca202c20a92d71cf3361c4fb49658c3e437431b91370bda172c85880e106061e3c8b6827123411e3e29483b8889707a404a83e70026026c37c8f37139226bc1c08a5114c2187c5058ea913ee4b5c20a844a812b004c31083e70026125c35b81e90f2e1be400980950f1e27444b289c69b6b202c20a922e92cb259449588e909be33bc7c18c4d16ce4a7414390b08f1f1adc0f487970df20f9c009861f012a026c6da80050f2e187c3c784df1cf2202c20a91ed245e464410f8667243e2c2c8be5231809a090a917c61f1ee147b64fa8f71a1964b4a6dac6b701361e3c26f86670d6e2c2c90f821f101610547b88c03101636d4936917d91223e0c5b38cef253936d620a8f7112c7361c4fa478f8f1e27444e389bd185a267479b8bbf137125266a08aa88f1f199c2db84df0f1e00146da88070f0e1e245858e79243e252450489d5142635047c18f332539252640584150cce1bf42118a7f10a622d48be8a5913fe27a491c8f7b1d36258c29e831525a61cfc1e3805d05ce0ccc4a480d2a2fb3e0c44892a08f1f3cdc3338b0b243e2d9c40584150f1e4b5c7c1889122fa25c48fe89eaa2fb380c4fa8c2d1341357685887f704e6357204ac0130c3e0f9c0098095092f1d248584095813607a437c83e700261adc04a89d1138e125c31f89c30bda19143218965125623a47c18c4d14fe212444e917d13763b645538d75050e01ca8bec66709be07c43b6905b10121ab4890c5cf0e030d1c3e9449792ca24ac47489bd052b3e0c7ae8c4d2545025604d866703d21be41f380130f2e1adc04a829522fa199c90f8b0b1012125c00291911cf2274c4fa88911a8219143804497843e199c90f8b0b1e6e42c414391210132125a890cf370c6e452c4db85ed070248ba24bcb4709be3e0c3fb9121135a0e0424b51218c8a29fc57f92af154d125e4fa83d9154e29fc0c89242852b432c0f8876d207a20220f8d0cb03e1025635b821f0cce487c58581e90df2137c3cb8095142628244b888911f064aa204ac09b03d21be41f380130f2e1adc24b841f06fa48c404a8295000a46445df89d2852b16dc37e84df1e6e0a5204ac095012e111a14ac37d043e199c90f8b0b224229644db88e3052944867c18b31254627d281ec41525a5125e20f844b87ce004c404876d207a42c221ecfef03e342c413984970e29004e0f881e907ce1be40098625087a112a5e2c5bb0cba14e48908bc48897202c5d284151a06112a21ec4df0f2e1adc21e91ed13813a5e00a8e96a3db271c4b2892b0cce201c5b387891a6510f635b843c92c7199c7bd837d0656258c74d83dd0a7a38fa890c7872013155c3564bc5955a16f432f865d050e402221ec625087a2f1470189ef10161054681443d89be10f49368667100e1e2490f9120887b199c40387891616487c936843ca2432d9c3338797259a34ce32f865d00462bfc4568593093614ec341443d90162d9c26f8423087a4b12681d2d321b6448221ecaff10620df4556865f185a0a1c21e804d018a07ac121401383e207a437c84df0f2e004c4868989129e29845288cef0fe61fdc4038b670cba0a6c3c4853b2539004e0f881e90df2137c3cb86b7002623a4495896513a2271c6778f830fe631345b3873b2539004e0f8926d03e207a437c84df0f2e1adc009893f146a23f45158f8319de224410f8b67253925ce5b38ded101519864568592802707c4403876d07ce340c35b81e90df2137c0f8866112e6199c585921f100e1e243c3880b24d60f9c37e87970026296497a89e92472317474d853d092634cc8f652f5882a3dc4601401390161054333921f16163e0c44880132496277c7b892db93ea47f676c8dec92e7199c585921f100e1e1c405926b142628247c180132495198633381f103d20f9c37c84df0f2e1adc585921f043e49b44b98a3514563d747c18b671016108c53f8aff115a19824b9c43b10361e5c40389730eda01c43a385210b36455e8ab87c705961c527b8d0dd23fa2a324b9c43b0cce487c58586fd10163dc44488972a5af3fbc969c3bf23fb0ef40a7922c9ee310ec10f8667243e2c2c37e8b6710160b244b9c78f12e627a2164cf83247507c60f483e70df20b247b887970d6e07c4474892b12ca27044e392d3137625dc5d289bd23fa32ac3c483670cce4b547de90130d094b56322864314fe214c475922b00be001c47180d11cd54b4e3a28aad04e60ff48078e5b1fd20f0c0aa8e96a3fb105420c92bb137523ae404878914fe2bfc553887d05e23e8a0f8c36b0d6e07c44758bc5974a280a475ca2b12f21fc437e84df0f2e) (ReplayFast.packedGroup 6 0x3b5c7798a1f183207941db4ea7818a07a477980130dde1adc753891d12be26645338a25146a2fec45c8afb183212647924ea7849e3b5c90883a1064245c45ea87f3163226344a98a1f1d4e1fda72bc91d12be26645338a25146a27fc60c849917f622e457d81cf0ac6395c75a4ed797aa28ba1dbcbd516da0edc50f8a2f0706126476b4f258586073c72b87e6849f2f543fb8a1f145e278c57384990652170a062c1e9018a1c6c12788c78fe62982127c0c50e921c6c00986ef21621fcc49640c5918e42c406281e91e4a27dc530824f13c20c442129038849f3c9406288c7002607a453091fb07061fdc1e3824f21da23340ff834102fe476a792c8c7018a1bf400986ef04661e5c35b90b11e4a289451a8667183224b414c8f750642125a7baca35144a199c60c892d053212644ff899912be24743048a590c8619142dd8e898fa216a47ba81cf03a2416c402878907660eb441f81671d113c9606286b723561fdc3f9829b1e4909de72d8277002d46ae00980c5118e43b48d587f7078e093e923852100e605fc8f1824f067543b600f90eca35703143fb86b700261bbc19087f323560f6439c829b078e46fc3218645239e07fc8f191db83fe44d28e7c035116e223c95851bf9436242451589851296249424c8839039a38e42dd51ab8e7227b44f789f511e224cc4b68ea789320a542e1816d217509de3c68276918f026c06281e900261bbc18088c714c227dc89b85e11d4e43ec02a820916da47ec0fe928b07064132753cc8513c1231e03682870136031400986ef0d6e17844638a2514b2452c333863f0c8619146348ea713d246ac49480a313fe0c444cc895f123a300c5458361069e37443c48bd30d562b1c53f848f154e16242744ea780e2082487d89b7235624a407091db067e284c91f90cf078e3a9a634c529091231a46cb51aba39e390a463c0c50bc20a1c00986b7118e3c963fb87f30e7246ac32186451e4a32141ec896911da24bc9584f2591e23c928d5c9f5190a277a792c9d3126625b412948c784122db4633830100da026c35b88c70a5212246cb84bd0eda2d62463c20916da07f40428f2483fb07f413882b0892f24744af8a25146a27a43338499183216ec0f685a90b4e20a471c8c89118e20c42e1873f019a125a8d0c04b09dd4456294894ca03703648344fe196622802792c8bf0106021c01f8043166209541c1809c818b07a400986ef018a1c6c3a490b118ea2984496ca25203628d2062c63703d2004c3d680c514c224b485880951fc22782496c1e9018a298431b87ad0fee0f1c496827b04f2233479281570c6a148430e492d925a403c31a88cd21e314847f94fe180e209cc5df87f714160f1c988900f03fa2332542c5210f5305fc03940c580261bbc35b80c5216209cc3d4863721620254180827300e20a1c3d68a8502ae2e5c807861d07e20aac293881b0b3a43c45b480db04624a02542c92511a200d444788b71252190c3228f8304a7350495840c58d6e004c37782530cce487c58586370f5a2a1413d82791e4a18d4290861d02ae2344498892511a622dc49486430c8a30646268f3303da0312792c17f029e18742938b691252020c2484b69972e3f8400a4a85925a2a1431a492d829e3c92129c63704a61eb62948e5b1e3602da129c0130bc224b43d6824d04a62da46dac06f22312da60398fef02fe0d02496c66700261bbc31b85e1125a0e0c06483ef1b6a09ec88a852116d2234c01f80432356306288ac3ef2227246c0394db58f560ef42908415198a1c52496c5e1192a09e413d881b0d6e004c3778667243e2c2c31b85e11b6a14842a4861d0f8e1e2c4964db580e636d4879c14f0c3936d60f485270e1e16748df4c958f562a162908716925b055c0aa8f35160a22dc14a892c8f57445403947a983fa390c0f1876d2225125e025853b09dd10f6158900f03ca07f460c88d2812b0fdc180827304120ac2009c013012a1d7455640138026025463a8a6c842b2e94508409583d2004c04a8a650efe297c82b89ce812b02545d2801303d21be404a843d1422125c00980950c4a08544f389cf14224bbc64a42159e92200c55687ab04e6390c54f8214887b2e9489d809b0f1e273c508843d128227f221ecaad07fa09cc807892319ae390c1e181551a7902560098a85002602544c787a903d21be40098095139e297c4f381f3245e10f46da47a983d2004c04a89cf2342297a225cdab21e6248a21ec61f14da026c31b8005227627f4225843d21961ea466b92a0887b10f44f3522f802602544f38a6d03d2297c33389cf132a256c48c86f909be1e5c35b8a33245e295c908889124d54a863c78923252f055c5cb8b2f078a195413c8014a4d73504921cb67100e018c5538789252d40f6865903d101548be536809b0c6e001489d89fd0f1e112c91787a9172e248c91ccff319ae1484865522f93ce47b65df8a10a343279c0f98a6d087b08ac21e4c59884248ea21ecc6d1421025600981e90136297c4e786f9012a10f44fe8c591b0d30560318aa7116230528abc78709961ab260aca7f0b26305262cc637227617b43c785cb216203848b682710406390c0f1878d045d10f630f843d0eda415a04ac01314da07a452f89cf0df21adc519809518b227f48ab8b671122199c908917d932a256c48c91fd1015455e00981e914be)))) (q (q (q (ReplayFast.packedGroup 6 0x26544ad87450eda20143c48e43107e29fc433849713fa1bbc5118621146612644ad89190d6e1eb44f383110f631f4c7ce86868f5b125c4fe86091e922dac1048ba50f622844130826d062e0ecc1d68141079a2cbc30e81471d2a14a40518082892f0c043a287ad07fa07c205ac1e9018a188400980b5145a44dc93d89f70b9a2fa4556828714a21914321894f131208cc3cb88050f1201ec44282f1092e278425f8515974a282a25fc3c906e6110a24bcaad0c4a253c4c4890d1e9208245d2833914160d6418b8be521723cac76340b58c4202d21d7c9f50622277a0ecca170c7e286a05ac74501361bbc35b80b503b218fc7b28a2a816b076431b8667087a487c585862718d20ebc40486ad20b6065c1618563091e126460c80930b76073c05a448f951627ba1d7caad0602199c90f87450dfa18243b688050ace1e2472183af0c8a1a7455682870cce487c58587f10f2e182441f882f14fe215c465848113de24c4051849713b20c443e985b5091e130434184e90b121cfa24bcaad050e189411987971e9208245d2833914060d641c488eb11c6269a240c667243e2c2c24c8c19178e16ec2e1873f0b5239c402f858920be07b4277811501a10ebe4fa89851456194424c8c19032216ec0f287d1075e0ecc1e38ff883b318dc333843d0dfa286c50a89ed155a2a2c14386450c8625d4333921f16161fc43cb8789105e29fc44f88cb03b2275c18887d30b9e39c45aa81cf0c22112e343853d0e7d07663c48805050e25d4119879706422dac0ec836725a910f63a287ad155a0ff4180827303fa10f480789308317303450f40c58316031400986ef19150f9e39d8685052e1fd2186d1bb100d062e0f4830d14c2031400986ef143a062c528894f1312243465843a399e62d9c5e084bf0f9a2b2c358430d87460314186818b0d6e201c40582c70cce2c2c90f8b67180642c4143926d1f0633d496d43a38316031435b83a30cce31541f3880710161db420a8dab1252055c61a43e78c4631a21d1c18b018a202c20a8d5c861b031400986ef144a0c3437789ed12ea24ec47c8a1b1db23aca186c0130dde28940c580c50f2e248c4eb8f831e66350447c8975143624ec921418b8dfa03140f480130dde1adc304818b1232256c4ca8a5f144629b45198b67061a279c24c866715ce48447998d4103da20e441e88a11c7214543e9831510521304240430d94da28cc1868a330cce27f435b8b67242225bc8be430d94da1adc3778a230cce2d9c24c8ae724221a0c14c871b132a256c48c880710161db43c484152476112c1868a10831703140f480130dde08cc3cb86b70746062c73c86fd0cce125c4b983e713de32144ec43e78cce2d9c24c8c1900523e0c5e38093243e202c39d83e723fa274a4b9c8f9127625d44f689d71f0625bc6a08972953b2fdc3e68ee483171bbc0c58a1d14c228b4403880b0eda10546d58c3314764a5c466852918ea1c420c5c6fd0dde08cc3cb86b70cce062c24bca25146a27a460c81f5092d062e33386ef0f2e1adc7c18b0b189a487c5b3880b24da062c54e80c9145627645018cef1e6601aa54ec80b16ce3e0c333849918322f1c14c82c907ce492c4ef418b83162852496cbbf14050f9e6a081ed107238e43e983250b7d0e8e37e80c503d2004c377879707460f9c4af899914c2289451a892d13fe199c5b38c190532202c75a88b514b2389439f43e7874603140f4801307ce0c84377890d1312253c50e89f71c062944712924a87cf0e8c19080c50d6e199c1f38b671f062c2c626921f101649b454e89ef164725bc8fe4a9d90163e0c3338bc70e760b2492592da87cf199c1d18321018a004c37786b713da28544ba893b11f2286c598921124950e8e0098095018a201c405876d082a36d496b418b9a66286a062c1e9018a297c536818b17aa29920c5c0c514da004c0c583a32432279c536863721621d2418087ad07cd0e8e0c590b1018a004c0c5892313fa29b40f48a5f050e295c7c1899512b624641d14923812a42c20c5c0c5031627f45198a6d00261bbc51181e914be26544ad89190d6e295c333921118a21cec1d1418b818a28cc53680130dde288c0f48a5f132a256c48c86b70316279c33392110cce3ccc394c49915390f9e0f883f123d90f7e2e185bb019e2fba0c5c0c51466004c3778a2303d2297c79380130dde031451181e914be28cc53686670d6e4844628873b031502563a480948747190c3228ed923fa20e41ef880883e309cc80781fd1245062e31b87ad14ae190c32281f10a420f9c30e40c583d2004c37786b70c12031477983a3018a07a477980130dde1adc304818b1332299c51291bb049f2fec45c8afb0586158c3f384c110ee228c5ec84251e861ca414586848317093c062818b002525261fb913e8317062c85843b787ae1fd20c5c6b703160a1c5ea898d12a624444fc8f83189a45c432186451d51062e8588bd50f2e062c143898d12a624444f18f83189a45c432186451291062e0388287046608248ef8ff1164602fc073835917aa26344a9891125a228344d88f83168e23ac0ca818a849f03140f48ef300261bbc35b8609049e0e8e4868989129e456450e8a5b14c22fec45c8afb0586158c26087e710ee228c3f987f70e5a1cac1d1851122f5093e0f480c51de6004c37786b71d4e395c779824f17aa) (ReplayFast.packedGroup 6 0x4c0f486f50de6094c59e88f70ea2298c4f286b7178a18845184bc592ae24544c88667181a0d848db4a938c4a2c5a3a8ca930ea217d48a488068ea32a4c52a8667071e014435b8bc50ea22a3c0e3813f027a03940b880f1146231543568879097a28fc2808b2f0b3d2f1635b809b0cce189455682ff20b61ab410c84bd04aa140446d8bbd0b3e15bc38a4a9394aa24544c8866709be1adc54985fb0bea28c48a4918117892a4e3c487870eda29541c7805112ae264426f8621155a28c43a98e4301362a4c0788879147e1e3c0808020952704ec09e80bf035e170c32f86650936191454948f791ee33d495648f7802634cc0f486f50de62cf467a8ef317ea46d402882531b12283438e88f69b1301448da8bf51956189447b90c90e3a27e2699c01303d21bd43798253167a33d4779881f10061c6c5fa91b500a223de35b8621155a0a1c6c488f7126e25c447a8a03141a02446998d0e91ef343c8888a970bea00ec01488f69b13277c4f18d0f0bea41c44ed4d33991217d46c48a0491ef2f5c5298a3d0c7e23dc4818e29101a10846d44cf584a6004c67a8a69142234cc84a8cb18eea32c26ddc627151d36d631f90009abb283c4f28d5d079227ea687c7750d6e1e7c2bf8b4f8d6e199c3ba8c55169d33d659e825303d2004c37986f50d6e188455682871a1e34cc1e383fd054e35746dd83591cd22c546da8cf49b77014412a8d5d043233e26dac7751abb264448a8957141e279451889fb0cce0dcc20c8311016a1f4c0f68e71205a12fa699c01304a6207c3138d5299eb3bec545893313ea27ac4f7905b083e34ac800822719e90bde3a9830b05ee425c38b85750f25343e0098253103e2ab431382ab1aa533d65b0922a996332ac4fe4b3d84a62cf40f480130dea31a61c18405227e2ab259ec2530026207c84691b50c4a2ab47a488030546477459e84151ff52fd65078bd714c50a56104807284a7004c0f4825314ba1dd414a9137100d0a560f4825314a20a5400986f517ea27845308a5d0eea253c4c4890d087608cc35b8db71a82201c46f8645205e01ec6d488851a1d2fd60f4825314c2004c52e877514a2206414a86f50d6e201c4048645082a2fd45f483ef077e347c9464bf594a2237c1908775129e2624486843b189228b43f987f7205e34ac5458735217605b473e8a7e84a707a400986b70de6137c1298bf5190649525fac991122a255c5358a55229228fc3338f8319de0f9c8ab8c4d25390c96192868684a707a400986f50de6469c14a8bf504a62cfc26f8c8312be266452c89e90cce1dd43218645061e44441138849113a332c491c5cf0fa5094e52a89e514d61adc129866714d6255c48a89911f0631547998d41100e36144058b671bda1db43c78415124627ea129c957122a264432186451f063ccc1294bf597ea31a2645d13f00e531a659f8a6b14aa10ec4ab891513220c847c1924a97eb137c35b8bf518d20e0c19085cd09be08cc35b8775190624744af899914b226dc32186451c26332c67c8a8b191627fc51a89492161322e3338d2b044e39ec424805d113a499424984cc98d3264448a895714d629544d986670c8619147c183e7189a2bfc4568f8110712fd60288c4917e930ae6418a5497eb199c2fa863709be2fd462a8ccb181230aa5fac6b714aa31345fa4c49a1f6440c8334bf58cce29ac4ab891513221adc7c183e725512fbe29892d2930b08a487a497391b60952491cdab252e488a475c36117b522861b689b2859309ec0f14295802607a435b8295121a26244a78a5d14c2294450587750fe6312440488070e6a108495142958d6e36346418991122a255c5078a55052a2d9c5858667100e202c72c87750f12264453583e7059105e60bb8179067520ce4d089a3203226ca3d8ca3f0f5b320c521472987ea10bc93383be8c2f02ac06944978b520342240ce3917ea208a21ec74721e10b5610981df1929093e16a83be842b1e3438940c580323cd205acdbb0fa5024e00d80ec80d70e0c104825480270314035801314ca2bec5d292ee802701ac06280130dde07a435b8ef3046618243128aad0c420a1c21e92450fe208cc3cb8609243e024c9368c0d10162d9c50f8a53145e27e42408eb48127487c05a84970932306404985bb049e1f4490f8b0b14a627e410a86430c8a0c84744443d9de60e8421e898922b2287452d8a5110122cdc3568c0d0c860b0c26087e70a2b21dc4518f4317b110f6585921f087a49b46068a1f14a628bc712849918321ca42e181e513c602fc8ef443da43e02d421e8497945e25e4127443da43e2c2c24c8c190126170c2dd81e5017e1f447e48215049f1dfc12742158932170c52989e30e5203343d885891066468205ac975143e286c50a8afb11722fec31f86430c8a0b0c417889f099a173c7e1406b818a02d4035843d0a2a085221ec01300d602d4062843d042b27f47018214887b125c556406b816a031421e806a8a2b1d1455686171edd10f65568617100e1db44a6406b816a031400981e900d649ec4fb8e030a2901ae35b86ef0c42199c585921f087a49b455682870dfa1fc43cb880710162d9c3c48ba5253601ac7018eb51412280c240c853116a1202035d26d13ea27ac7128e2900d502d605a913b03d202d452f80c5002618dc556849713fa2a2c31b8aad14ae191432186250cce)) (q (ReplayFast.packedGroup 6 0x26fc61b8a1e9a67346c3bf84c71e9e272a68dc77f143d345e1ae89e69a1f424c30e4cb184160ac2634d1ff14d907c606781f098ab15d42964c3594a606ec4d84bf586ce2832291c08b003a148c0ac861c95e3110c22282b5030a2bc25f6c66713c12f9e11491868b0b16144fd876f13f12f7e293894c95570c5c6df441195560a842084bc5833a069c09e448f891e0bba5cec16d0b792dae1c191e6967b46045f34b0b85fe11920b7c19902de48d2549ca7d17bd265675283d5211d25e638982630d3523de556875d1fb521365f389fc9077357c72d483397aa290a3c7cb6b15591d4600b801911991c8630c8c3486971ac41a587d28c2b2724505894113ed11b61c7846c8923005c248456f80da42c2261c10100810f4e9348a3486e31de482d82b70f41094e3bc879b1cee29fa0f8c0c711dd07a639883de802707a400986f309be1adc0f88989129e297452882531de6296c45c8aa3181a2bec46f82bd8c8a0b0c417889f2241094e0f881e900261bd41298a5f14a229743ba86b706e20f4c15e89af13c20de44a78989121a18843128aad145a2c5c1438753019a15bc2e189f71cea237c404884d1bd90f4e8468c69103d0dc60f480130dea1bcc12981f114ba1dd452882bd0876043448686210c4a2ab45168b17050e1d4c17f81fd01361c8451d878f119a2f145f442bd94ba1dd440f8a0b195627dc6dd88f683e31adc0f480130dea094c15e8a69167a279c3a889b503e20f4c532871d0eea0dc45088aad05460aa43fd88011012105493383c11739123e454888487a7004c15e8a6903e2094c0f486f50d6e0f4c3128aad162e0bfc532871d0cce1a14532877515250f4e15e86b70026094c3a88a69167a279c0f88a650e3a26d45088371932a256c3108a3306e232245728bc91cce23bc3e883b083e3094c6dd81f087a3199c57288ef0d0507c615e809b002629a43ba825303d21bd41e881f117390f4600982bd14d2094c40f8a1111ee32c215ec6b703d2004c37a86f309be094c59e875107a21c6c3048621155a0a1c3a98ef3236a123c1e98833057a28ac4d3893f12f223f451780c906f227bc55884c316263ad473a8bd3154d123e8da89e512d2277c4f189d919122fb44b387a11996361457d88df1f723f9c45187e687a746d45fa8a3087a3004c1e881e91de61d4459e82530de6137c37a86b70c42189455691b5091e0f4c46882bd145624fc4bc8a2f13de1c741888ab118f22c4c3cf84c308ee3ad429c91a8891f46d4864848f106603245fa82bd96163bec90f8ccb19f220ec4d8871d15622b4c6068afb1cce184424982bd0c292fd64c8891512ae26cc5318379236e201a419cbf51616487c665883310762b2e5018abd97ae28ba41dc379019a2f244738e71167e226c2e7483393461e665eb89b0891f27944f180911006079440f82ff0f310f4e4c8895713ca26cc51889fb06f2033418887d3016a0cb42d483d311de170a1e8c6670ea22cf412981e900261bd435b86210c4a2ab4143848f1616487c1e88b1705fe2b2c3ba8ccb1df620ec2b78833100d233e4e98bc9134120ce2b188d1106628e44d489f10c8a03341bc8ef9109a39aa419cbcb0c7e26b22b7c273153e233a1e8c6670c4a188440f88f71aba20cc3ba88d10ade28ac50183d113dd15be5e58c55140a0f444f8449d977a167c2b78710891f094c55682870c4a1884333809b0ea22cf40f480130de61bd435b85cd0f1e2af458b82ff15961dd4467880719f21dd477d8ccb0cce487c585856311a212740f6848f0eea2a2c4fa82272455127666585630eea3bec67c8667243e2c2c26f8ae50d0e1cc423984cd1136227c449849d1cce20941118809032e20ba468ca8b13a5233e17f81fd04e603245e282b1119e23440f2837901412b2e4f28a311cce2b2a5e2c273201d2b2e4c8895713ca26cc5188379019a2f243e880b50b86079447782b117a609cc4fd4abd8d6e004c59e82530c42207c47b8d5d0eea1d444018e69078e2a2c8ca48f78c4a4324401475184a607a400986f511ee0e3c3a88a690eea2af45328acb15f62a2c20a89fd07ea2d3e55687fb05fe119a565c0130ea229a455e8a6503d21bd4379825311ee0e3c3128aad162e0bfc38e80510d6e2b940f282b104aa078616981e104612af63a88abd002644ec59f8a6883e30fd455682ff181607c255ec2531b7607a400986f30ea21bd412988f701361e3c53487750c4a2ab458b82ff03e22e72549c1e50f33346c158475195261d443ba866703d2004c37a86f304a623dc1c780510d6e2af43cc85fb16163bec67c8ccb1076086468b871d14a628f443c915709922b2a3ccca930ea207a400986f50de6094c47b80510f312af602885f50f332af43ba8667087608cc35b8625155a0a1c77d921f19f22d3c2bf859f0f4a19742a982b70f312af6529871d1a1d2a4e3a881e900261bd4379825311ee014459e8bc50bf617d454987750d6e33e410c8b0b0cce2af268bc7751a2e2b9262aca3913be465c2d184151bb2340c4fa4abd871e10ec0868aad050e1d4c17f81fd04aa236c54f8d33157a1c8462a4d33926a403c67aca8b13e11c8631f8879180a197c0b4872098ab249451c89df201e168c6ec89f4978b1d440f480130dea1bcc12988f7071e014459e8625155a1d4c17f8cf9169e08645de859f04aa15bc46d87148ea3) (ReplayFast.packedGroup 6 0x343e8e98ab99ae2098c38b491b9d62481455c838d1236050471d8a09079e33da55ccd0f1c7628e455c8a089a1f2cc44d14cfb9cd21f4a18ec37506392ae620b831706ca2ae248dc61d0bc2150c84e891b0c6930ae52c8c2b14a104ce09987d524b204cc67d4ae1855601ca561cb7b14050dee05c817101d904ce099881715c21f541bd47bf8fa20f4e561833a86f704cc40b837b1bce3a241e9437b8266205c1bd8de70f7e0e341ca80048f7f04cc40b85e103162d4468780051a6601447a685050b321efc26e825f003e085a687c5e1213a062c19d833902fe18d42a885430a92343c30e918b011602240cc8263027a1c5c3ca87c504960c1a1bdcdf51bcd04ce0c581331a961f547588ea715c200141c6837a9beb37d469985ff1d11352e3f787d51a963a9c758c9f11d532aac4fa4ea795c237d46998d4f1d1338ec521914b186226da71dcb3117122812699cd3314c2199c9814df5a42e28d26a5cae11a9617fc1bd8de793e22aae5bd89ea86f7379c1bd8a611556290a1bdc42516860dea6f3ca271bce280a6a5cbf7241634ce6fa8fe0826704cc1c3839107261f544674a8194a2271c7808a528267062c099830502df0564744863482b31544540413383161f540b78ef3026639a46a58d33173e4be2099c18b02de2e9c31a85510a86152430e87c10f960b443ca808b2316056400d813282df062c0b78305072238ec744c18102f611ba71dcd5f0c6a2a062a487ca82df1f540c58a8102de352c1c988ce9a971fbc2ff88cfa3ee00148b988ce82df2a040c5805702de0e4c8f0416f8bc21fbc3018e3b0c6a20ec88c85430f1a1874687816f1a9604d271dc1c7030205fc234846f026a47a417e8e449503062c2f083870faa1fbc5a88a810bfe014c5d38d5f0c6a20ec876859b09ba140a5d3c40312352a063ea83870bc2015c301910500de1d1c2a1883b212235c438b861d1a1e006c0b78f93033e04d41e380bf174e2a026dfc6cb13912e9e60287f7148515be8a592408317062c310856e8f1f278438e89e28def18945568f49055a200a2b7c18b002615bc3ea86df0dce1b9435b8fb50fb6114e2298ba68adf004c3ea86f700261adc2b786f10dda39a47448a3114ba199c71d456f8dee062c0098dbf0dd615bc2918ea721161e3a0a1c7971746204c0a1871b236a260a291c52313ed3a9e7a5800525221b444dd4e3b982228fa2b7c6f7002636fc375856f13f536fe37b800517ed1bde0c580130d6e1bdc3788dbf1c763a267449137167d3a263ba8e4913e23b444f64e3b8d1e27ec52e86670d1e2cf2680c77514023b4450246f78026062c34786f71a0237bc3ea878e9bdf1a3c40983870ecd340677989fb0faa2cf25bbc9f113ea41c44fc46f78026062c3478dbf21161bdc3c7c78f13ee48344dd478f8f1e294490689c68f1f40645028e59084a340237bc9fb14ba199c59e468f90221e3a0c5cdbf0316004c34786e70dca2ddc0029293239227d431f92748d1f004c3ea8b770316004c34786f1231d1a3e5bb868f14d62984512901714851a3e5bb8cfa8adf460452e8dc313c9148e4bb89e089c30b64118430b8eea2972136c8db04da0c2c82643bb8116493a0cec5510ed5062e009818b16ee1f54270819d070e38ea0cec18b0d1a1a3c87290b08317004c0ce86f10d1e2ddc35b83bb0faa3bcc8b791b503162cec3d843bb80260e2c3788b77077644cc04d84a70ed6172484d43bb80261bc43ea838b16ee15bc29183bb244607fc8aa861f216243747f58def24a2487420843bb81c20eec858452392a2148c26d419d8d1e004c5bb86f71d121d8c04d856f1e6e187c8588ea7070e43743ed8339054a119c237819d03913a9e92991b52436320c8b04e8996ee1bdc0098e89013612b43b582ad0fc63faa744cb771b7e004c37b85f91e6e172c029861f216203843f18e8906723fac150849d18161c5c280852709b93a2615682031816488a6ddc9c7128228224bcc01723651a3e00987d50d1e004c6dd86e516ee451c34780131b761b945bb8979179a4b1c51e4979947e46048a491448d1f004c6dd8b770faa138600986e70dca015c34687e30fc21384872868f0d36081c84885270a4225e40398089010a05e406e814d190e042405e49798f2625e26ddc0130faa36ec5218a6116ee29ac00986b70eea3b4451286f116ee486a6ddcdbb16ee297473bc77517d136ee5bb918d0cce320c59e4751802a1d4267dd18d19f644dc6c34cfb990645246c34b7780261bb436f86eb16ee289453089d10cce1f547a88a4286f728e44e18a0506f626a24aec0e7071a17f44ae4b7780262ddc3ea86ed0dbe36ec4fb89c91476001467d8e77135d36ee00986eb0faa36ec50d89ed1712285a6ddc66700261bb46dd927313e139f67a789ba9b77004c5bb86ed000a33ec6dd8e7b1712271a73dc4c71cf3199c7a74cfb81ce33ea73bc0f704420d5a6ddc9c31b7626a272bc1dd008537d65988a031f8a28125bbc0130dd637d46df8b7717ef27c44f789ed1f8a27d25bbc6eb16ee07646c34b778dda199c5bb89c71ea228e25bbc6b716ee2fdc76c896f1f52395c5c489c29caf199c90f821f1e9e131c262897d155137d600986df0dd628746df913725c936fe3ea8012831707640c54dbb884a0da47584d899ace301a699cd331bea2b126aec42513dd34ce7798d331676))) (q (q (ReplayFast.packedGroup 6 0x2672744c63f25e139768da8c0688a71f64094821f08a6397436f813309b21d0c78d8695040e083c2a692d71fde01cc8cf843708c2020c06e8b689cbb087c3ec81291c13367496b8dbd882a465a6cec74d0a4235c493b92210a2e18740ab92aa9a9b3fbc7f8833b041e038c03949718dca35324b4c63f20411eae3a687aa88a7114c1fd82f70ff618943138aad0fda067c7f88157201e1fa459c826b24661a5a410c69b01361a5210fc97113b628144108971043e28143ec81291d12107c4b48afb147934e67b792250c360f02680c6c31f8125c610f87d9025225c46808d9d0eda1dd46de877f14aa294c3a181330d2a3c6c3888713018a0a7c0aa90ed223234e423081a925b136763ec8129043e25c46808ac316f6284c33c8e5d210d34067448969236925c65c1924892d31d2c6ce4903906220e402681ef048523de24584ea89b31b7c6e9426d8e6a382210fc4d9043e25a449788ed13b627644ef89d513c22794740863f1205087e26c821f141644dc1859000843f3ce426c9105140a282447a893712e2283c72c85a30c7e09b44de8f61101a317439990190c7e168c2eb84cb154e23dc10f8a7e91ef064c43c426da20a281426c8a0f1e72282431f8d0111ee41c4506826d25d544860db865ea23f1ae46b4510589b243fe20f919684db1bc41364f3989b2289c5158a310eea18fc8008a0291ef136447b8ec393c2259679c89e891ef136461588f7148628d4509891d12be26646948a6114d6452c481ce29120523de69688f712c92ee629480b69207168c35c85d709963d845dc890315fe3b0c41c48f79e461ec226cc7d90252136440888f689b31364872c9db13be2dec4ea44d989b2298433390fe89b313648728f2312c9440e4058807082a1db46d541f183e20caa879c52721e620ea87fca43146a43d61878c10a1e302740628b7b21d534e604481550c3a150c69c85e10c6a0f0c0bf8b6921da14b400f827ea1db14a413d8082a1cb289c561cac3145543863d88a3aa18303ec93150bf87161b9c79f50a9a17e282a094c12913fa44ec6c3506987063cfa825c6e91e7d0bde3a587ed050a0bda166c25f04b60b341184bf7a1ba0ce41078ef4825341a4094904b1d6104a6094904b13e245cc31b8bf721264702825d04b0251429e6139093136d428e61389ac9bdf2ea48458deea0d341a4094509d96a6282284dcff51379426661389ae8f7f1f4c5b687bea12b2cfc52a4c618f9231843e15093872617fc5ca508f802a006484748d3802a006400b88d2a11f005c49850858ede28ba834c6371b1d3a2640886df1d110f4673383d0a0cb0c84902505585fe082c5685039895e01ca5aec59b16b940b66e48d69154e406606785bc9ad31ccc0fa8ae48f0b1e146b44c9f8d8e327a0afc01b02bd331e36e8cc6900320046b54ff9880642627fac6c523613fb61c490fe9fd716943094bb18c422ec27f0c35101f603e488f4eb39bca3aca60acde518293f666f28fd89da31b3c7684fd58dca4622680c6b91a012da60ab8b68812f025c7ea472985f61ca20afd0c102bd0dc635c8370969f00c45a742f3812e0bca7eec42f25f93f3600c925a900320048704fc580e242a27dcc22121453ed635d8c4c844719cc1114f9d885e4bfa10fc6bf043d3e4e038931098d701c4635406b85fe01aa0edc67303b53e062a890a69d770ddc75d4f758a6a471a7b2c321235d3cde04690549e6b14d47dc4f2b8b923fd2792c1991fb932762428c9c80630abc0184ad1871e2b426dac74b0d29343e32081b50cbd088e3bc82230d5d2ee6210878910191e063c08227166d04ce3a18e5a82531f5409441318e961a4c6878694825304cc098908b02522ee44b089f513e227ac3ba8db4977327ec50791491c052586212919685ef1d2c3f6869484db09b43a589610d2909b61ca85ff00a2353c84586250c4e2ab43ff87fb05ee07f424e826d0a122ee438b4f01841a454277dd181147e26cc8a48c269daf083c34a413182521f540984b77a36a4582098d1ef16ee27ea094c1330316204476b8e890e8a20444018aad05422a7c78087d5054e225c26e87c30f1a0aac91b8efb1a9e17fc11787ef0a0a04a4098871703c6186c05e803e9df720443a288030d1e39a43ea83c7210a3b1a76bc1330d1e20440c58ed71e023a243ea8ef31cd23bec4f78c1113e13c063128627155a2c1c40182a71dc93bee6a780049daf1f5476b4ee58f96225c2ce4ed78266062c76384250d1e20440028627155a2c1c1808cc50f853b1e4fa89f122e641944d04e898c4a1d545c24d379a6e289a099c7d5026537d66fa86cb0d8627326faca210d8a26fa67ac201041a097c12d82fb0461246e4f78a27134e29f407b8356826704cc48d8a3f0eea33d248dc133123637d44fa491b82663a22100c2071fd904ce0c58133123608041c38ba70eca18d475ac54d0d250806100920b13fd3a9e533866f260508061008ea71d6327d46fa89f09d4f4a0c1008e899bea38ee7248a549beb18fc9308c06919f17fc7e64201923604cc0c58df50e861a4c1008e3b119e13d640b86d7060a13d43e54e3b8bfe37f26face6923ae062c48d80051bcf205c182816f872205ba100c2011b971d0c349869523a6372a65ac1e50681246e48d8cb49a97036419d4c978e86325a100c7430d261a548e9820b04024242699c20d20d1) (ReplayFast.packedGroup 6 0x2f34968478f804611122b7c699055a1a4a2a3d1b5170513ee27b8155172e4b0404144f78112022c5dc44f59222254c4c68aa889e324344a78989155113660288ad104ba236c0ee90ab07790ed61af8c4e81ff1f5407f435b9b7627d210fca610cce087a127c24f07850b463e587c105a20c1a17bc9c70d9613ea154c72513c5087e35e8ae683c7141c28285470b3d07265288a5514362204529419d9c5618720b7c78f13c9050e1ad8bda81ff072451380ff0fb204a40ce8a3b0286205c5d28a43043e276c6b083ef070e3e7419d816f147a13d439283c318a20dec8498a1682df358421e816f03c624d494a82130e922a7a10fc1c901fe050c0ce8a3b0cce289c187816f138607cc35f835d0169050e0e4819d147628e407f87d9025228fc3d88bab1026422c5d183f5028628f43128aad142e0aa461b89c30722437c6a7846f086231ba0cec1c901fe1f640948ba9033a35841f78387040e083c10f86df102e3e7417b89171ec2055c3ab893509521a4a17bc20f040e04cc26c874321d60bdc1da8082843f072407f87d9025206745d48a43147e382427b419d839203fc5d48a430fb204a44ed819d0dbe0c3c2b789c306ba08843fb83c7069e10541de83bf128a053c56c419d9752290c51f819d09ed07260e480ff0fb204a41f78d61043e13c40648a2b252a34341de44f1839213c407f44f59ab24a520e4c92501fe072410f87d9025213d40648a2d145e270453e86bf17f513d62d18ac309ea18fc61987a92126301c3bf92dc924b072410f80ff0fb204a449280c913b228b44e0835d061e25a48498a9292d3199c7a88a14924b087c2d1892513be3e2c528416f974a205c18286ed02dd24960e4821f01fe1f6409484f50c7e30cc40b87a90dd6301c3b68e0d060644640378d0d1ee11ea679189d689eb18fc61889af21264b9a0e4c21f01fe07246f78d2d09e30e1c3ec84f50251114e1858c068393087c22981c923361fcc92c41c988a6087c07f87d90252204c5d183f50c4e2ab415484f114a229546be8a811da20e445a78a1b08de10c46a781c889e303fc3ec812908a613c44004453843e03fc8458c2b1a5a2d0452e8f2313c9087e07f87d902522ea410f8d6107de0e1c103820f08a61b7c40b8f9d0f52245c7b081570eae2ecc34987c10952021c3ca47a98dbe1fbc1078207026613643a182f7223a1f043b68c07124a0ed4062445381fe087c1c387d902520fbc19d8d61041e3414229896901fe1f64094821f070e13d61f78c2f0675114e6ce87a8843f03fc10f8ba90fb204a422984f51b112b0e4ef897da592294a27ac4f50dbe421a2b7c0ff0dbe2ea46f344f58b46452c853856e88a71b7c09984d90e86122c78d869508a6372c4a28ff1094a432c8078c23211e24c4218923888a7205c36f830509ea386c3e5421f843e03fc3ec812908a603244b4ca31145e27043628a7d17f5114e10f8e5d13be294c2d192c8843f03fc3ec8129033b36748658dbd25a503fe07f819d147a2f5c502419d81fe281410f87d9025206745218453147628e44a1897d12021fcc39c873b0d1f107c4048b530f124a8a17bc4a9233e4b5a16acc81069d067634782f7211a0bdc3478d3881ff03fc6c48c391d12087c0ce868f01fe0b545408969071a396c56187f285ab46ec16a4e5ba26e30c44d74c3981fe30e46c4cd89145530e610f819d0d1e03fc1c58e8912d1302e5048bd714a52b0e392863f256d25a62d18ef30f7e0c368a5830c92b30c6c414419d9d1215cc0ce87d90252087c1fd801b0c4e2ab4101819e89e31054278419d9d1206742b9c969185513c631f8572833b1f64094821f07f603fc0ce8157201e245c7a0829f220a200a0cec7d90252087c1fd80ff1d1206748cc84f1029e067c10982ad10061f7c61789588ae746d440644f1922e0f0c038806d252a13c20cec7d902520fec800915081ff1f64094821f033a03fc21ec27b1816445c3c5801702aa0f0c21e8fee85ab298482b89d081ff1f64094821f033a302c34782d502ae30e404580ff0ae602fc6028ac29873055c21b8015077e00c472d43b582ae022c07f8573066e403c23083b48ae7055c05e8d9316d103fe06c80ff01790b563ec8129043e067460582d50ae6168c5614c0b8f1a09e488b45738a52087c0ce87d9025215cc04580b70c6e11847f7854d187225422b9c019086e20ec03792d685ab0214043808321e1078e94a82130556403a0cece890fb204a410f8c0b04f606742b981e305aa08bc16c82db19f90b560189150833b1f64094821f1d12302c69c81ff0406067416a4d3984f6006c1fd8ffb22aa0f0c0a78a8f033e489416a4c0b8fb204a410f908d1a7243fc19c833f071a0dec1e183bf04e609e421b8c0b0116020c3c980dd22272acc03950ff9fde0fdc2908c0b2446055c0ce861d005a49da69cc7d9025243fc1099295055a0aac69c50ff8fb204a41c582091816488c0ce8c95076a00b432c927708c214847f743b582ae2e5c30e83b50a42444a605c19d0a52302c6b8922116a142361fd908d21fe44163ef8338a1ff400410982ad244a436a800c20915593fc63ab8cfe8ed301bc03687689d6b081c1644e898fb204a410f84531d121b7c75a820723c62b6275acfc11d6a3d827e0c06d041e2b627b0cfef00e6053c48b4eb58eae3ad2744c4531d1243fc5044f399fea)) (q (ReplayFast.packedGroup 6 0x47c0e3818b191e152c250804103fe26120c5c08d0316007c250823100d601ca0c5ca79008102ee05b8c4915d21ba424586f100261bbc091838f08b202fc07191c7094249740e68d2d103211a41f785bf15021f342d285a7149e251c4c089051496120476f40b7824602dc07385cb0a9a2daa05bcae90de2004c37786e9024603c41c78051016e321c0d7811f173200be61591c9185646dc8df87ad005e12f46118d190cc902de57480bb024603c41c78051011602240d381c50352116405f80e3175a137424391b3031602dc59c862c8317062c89a51b3944e0324515818b23652eb60d391c7175a49748ebc4a1239d2eb60d391c70dd22eb48e7c5490a01472651391b3992628a289acd5b0b792eb600f8bac9ab716942d18a36971b07fc202913495d3048c1c78051171a022c08181c519ea356c8d9801f15d146ce091838f171a071422c80e3020601440459005059a08242a48072971b049c091838f00a2039c06c80e3023e2e3492e91b30a0a13440854b8d803e07fc1008b8d002e042c2698ae2a367497425090dd00e60bfc8d951c7a1ba2c2c03951bf949629546498a3ea36f291c5288c93147521e628f8488824701441c78123238217d42fd80f1236e21e41a083c7080a46fa8e0c6e919e946fe61587f700f946de18286ef15a221e610685f50bf6048c078838f173221e4377812690f343846968879185546ce467823104b9233e046808905f6097404084648a97437487e8072824f01441c7833b024e097422d845d1a9e152c22c4127919e0e3c19e824503fe0cec5b58051038a117c6a781270276152e2fa87d6824f01440938231011a0b6c2a581e30bd2137400e810a919f0e3c02888cf026a11642f187d6a0eb0de418a9074953702a40b68a9aa36312c46ba51af870e369a8d5c6e50bf24222857c0e9071a17f4857813ea3530c1c16582cf0779468620288131005467e7a9869b041e081c84891998a8601ca8cac62113e618ec4fa518f824217aa8c4c0cf02d60cb20c4c189030e0d428c3c3171bc546061c4904aa2fb39545f45173a2e628ca898c365136935ce3a48d730f8543e659889fa92f300644bc507d8a7a308a46bc019002a005c46b4f05937a0e044d14ea789161adc34b4833906628f2236c1c508d93296370859c833f478c0cf4c138eb21f125feca31190628b259ecca513f507c60f885ba8ef31de45fe4ab395664b4a248c4fb160a12445598634906720cc51d48ff95a21fe60ee8230899743e477385a31d4e132c59e899114aa298c4ab89150ff223fc3f985bb0e3645f483e44cb9d4e304c84384ca9827304c52947f99e0a298a265c7970b46466c8988c05179a1fe42658a5b02da19041b8890f09360a5c27a48ff862e304433a86770fee1fcc76c864107ae1cac47f512b86c2276a88ec36113c93c162d185bd004e44ac3f9911d0d3a0c3c73380cf0e561cb4608883d0cea3c1247fc83d107220a447f80f91e4145f6245820d0d2d43e687c8a34967b3bcc59e517b853e09fa31ec20d07120ce2265c4cb0c79304e3378c1285d70bac39187a0a2e31c8c17487a091ff2bfc41180f911fd18f631e8e4a982728e460989f4a23b00f401c802f12853c0e8b889f89cb71b6436d89be9af735ec534911d14b935ee6bd8f03139d1b3e3678a6914ba1b4c51046cf9cb61b3c51151739446126452f4a8794562a1c5284ca593de27d44fb8ca513d9396e3668e5aa2e327b444089f6a2ab1b0452a4ad995b2082c03946418c823eca87cca2f179a28c25decbbd21f13bbe2d18cef180a392c6148eef0cba197c2ab9154a183168c3e986731c96430461442858e960a146da5155830e043c0b151518d8e286a59ecb3d13f538ae71589f4a28b294c52889df0da2271a899ca2b143630cc51c41c9839228aa096c46b025a119a637cc6f08d53c762fd8f1ca23b1b544e6439b84b2096c17f839aa22f2d645304f6589ba13fa538cf6514e2279a87fc36106da267a878c20b04ad211e1c7884695b7081c34d43d594d627941ea89fa836706cc6d445db8bb62b6c79a45398a721972853ca670cd22982847c9e50d9a2782846c76f1dfd422e3b68eb6a10b28945218b5714c141b64f689f71d6e27c2800cd89216139061078e409c27163c93e8d010cce444470986ad056e20e42628afe9f3b28e475b8a509e1719c47854f71989627ea7a3c6c10d8e288279fc3010412097a612c57f18493c8e02b81349da3081434a4e898d761b1c50e419d87123cfa0a9c1530339396e36c8a1c8d9f1b3c52f4e2b9886282270fc0e107ed337e0e28cde9c37299452f872514d938266258a1e87ef477c1fb829f0785072e0e58c869bdf3d1c0f141cb82f6072a6f3c0db0b95372e1c589489b7f3d4426387cd17c12b5e56b8e1f042201c425a4dbd9b5a27ea2cfc5490b3d12ee2a684ba9b774a541e14d9da10a28c26c4c2730e921c4a6beca210ee2287a6acc26f078534e61278b6899031dc44b34c39942e286c5109071143d30be18789e097b728b451d91371c95266e378839513351ec63d889b6977319bc3834bab86f60cea5d4d2eb14092e7e5cf8dbf14392e8e97d8a5a969f0ab410b4ac38e863c6a549d08f21d630cc4694a8193ee27ec64189fe92d305dc237493584e63d4c38b45458ade1a4c2a28072924b0c3c83647b19366320c4d747a9a14a) (ReplayFast.packedGroup 6 0x1f548758aeb11a61bac2fc85052356122c57a88cc95d7205c2638dbf1f8e0e4c2fe87ef1cf21b7c3a84ae98c8e2d4a571c7d521d52ace0368273212d2a7640a8cd4889b105467e82732226105422648c587de0ef400c80150eda1dd43bf897911ae2acc54683ef02b63c94037817116e214ac8ef92950e861c42248d0b109211a3e69f8017003200544628341116e223c01a87f30fee074c14d87391f6a1a3c53f8fd9013a2a9c31d8d411db222ec75288bf025e42c21a0c6d3002a005c00c88b7111e00d44988499153a1fcc3fb85bb0b860a6c1e387d10b4e16a405f816d00ee20e40f2832910463a940e7834106b20e0c5f2809c95bf005400b8019116e223c01a880b1a7e10ac67787f30fee074c88d47f98ff2097a543c0cb0b79252620287551c4522662a6833f23c61724317448d8062060434d854d090a4824039412f87062522096c5a50fee1fcc2dd829b02da14f441c882d00c6215c44c88cb091a2a1c0688323025a04bc3e94a87801202a481a448d8b4a16ec29e8499091a1cf409680d10152029c3e986ff1fd504b62dd853d1cce04b4411499b8012029c7f58f11132f157c28949858c76293a4c0cc3514191286306860f1d66128247fca1322962d4a3deca2b150e16ea3d6c81107f6200c58391e302ea36ea38aca390b4628aa33ac3c3077a068c69e4659882a0ef427e45038a06356c51344fd884a13f2308ca47149e1c945244595944a1264530453f883e281a281cd5b1a21133e4d48a39185a2812265c08d060d12863f987f70a6e059c85d443993f6332c4fb43b993be282420f8142873327d47b889ec866f17f46f342d38e62416214ac20f00e5096e26084c51505093623984cc842f2b943d08611052208d487741a9861e2b7a097cf730cea1cf2096cf2f0626398c39e412780624362091c9f113a62bf44d04101a0aa40e205bc25d04b60bfc10b406b80e62cb467f4043805e17d42ff87d6808300bc2ff85f500820e3c0288043017e47046a381af024e1bbc0098c2b1b62197a021c38f20960104028838f00d606bc09a80d9005e17ec2fa80b7097a0404096838f060a1bbc801804315a2007c72b40b7805e17d42fd85ff071e02da035c02f0bea17ec2ff838f00a201ac25e91c1016f04041829003043202dc5208c91147502de05b8c05146502de05b86bb17b502de5aa8bda80d74604017812d024601ac04680b6825b01041c780e3038e351a091c38f2096022401780b78bea17ec2ff80b701020c14080cd2d180a4382040c38f00a223fc12e406b805e17d42fd85ff071e014403580d9002a47042a582fb010202de3778013016d020600a865904ba02044cb82d30202166c3e2854f0a05040605b8bbd172e469c87084cb0aa21c52035c051071e048c01785ff00d604040098043025a01fc5758fcc825b0104028838f026a0bec467833715a1040601785f50bf6040437486ef016d0406028838f024600bc2fa85fb008633d405b4043871e014479f804300e501ae028838f024600bc2fa85fb025e47042a5806b016e1bbc02140b79856197c89a8dc080d717fc0288013008644249114043871e0144182859b2006140c2508042805f0104028838f0276036405b8847038a04b409181a900d606bc07380bf0a7e09340808041108e01441c7813b01b214fc073806b016e04b40e28123035209340d780bf200a0b3467a820900e6166c017424d81fe004c5e19004835317ac268916c825b02dc02090e300a20e3c020813b01ce14fc09680ff002606a417f80730b2a153428441a9808201441c7813b01ce03fc00980d90a7e097456881dd00860824267910900e504b60358041108e06bc028838f0276036407380bf020204b40ce802e825b0e3c02883050b320974568850703ba133c02141018dd21bbc017c02f1856197c89a8a271452175465f40b780d6010442381af00a218dc05b85770dd21bbc32f8c2a816f010442381c500a20e3c09d80d90cb2048c8b28051071e010442381c5024614fc05b8100824707fc4c28016820301ac028838f008204ec06c80e71252040437486ef1b45040667a8ae2816f196400f87d50cae004c1669109052901ae05b806a8177082416640b7808201441c7813b01b2039c29f8b8d063e211c0e284cf00320bec26880b70102266c3eb40b78082211c028838f02760364073853f171a0c7c0e284cf00320bec2688405025a204c3eb406b80a20e3c020813b01b2039c29f8b8d063e10148eb839900e501061c7805102462ba437486f1002602dc62481010a7e02ec2028b8d008213445cc8339023e0824126807308ca128403581a90a01062e2a8862e817702ec0c5806b816e040c0808ae90de2004c091853f02b60e3c028843905f60b6412a806b03fe01cc02084a10a3e0ee221ccc8f0872134c1f783c304e609ec0398041094234220c5c0bb02462ba437880b70dd2040c08086ef071e01443b187ad0316122c89347ad824614fc05b8c4915d21bc400986e900a2007c26881a90a02128486e8073041201ac3de82308a7f0e3c07184dd838e11620d4d1a5091214fc2b4852e817702dc081810102460e3c02880bb031613442809107035112065348aa314c906a6091838f035211640e3854a83530e3c071811f238d062e02081ff130a323c26985010b2a44f205dc0b7020604041c780510176)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd43e98987079f11cc2dd427d9262223c01a87cd0f9e19cc13e4341818a005c00c801503b624c418e8e95007e3a5c364888f006a2014760836b04420c7c56687cf04fb19c41a98ec510510316062803f1d2e0c7474a86c90032005c00a88b7006a0884215842d07362122062c019002e005445b80351012202c5a387891092191406241db863a3a5401f8e970d92006400b8015116e223c01a836b04420e6c0ed87cf061e0c5c18d8319159a3a9445f8789257a3f1c13e8829109210b407a835484fb006400a801703b60c5c45f830f1d4a0c7474a803f1d2e088436487cf0d622b3426084c911a643ac2f688c522d245b20edc31d1d2a00fc74b86c904420e6c1b581db0032005c00a88b7111e00d43e992151f6e19cc338842b04fa21241a0882887372d9c3c385630d650d06875803f1d2e0c7474a8019002a005c90a8425117e1054110836b06a603cc7e385f122da1c8432b427d9f6e3d5c66c884883b70c7474a803f1d2e1b243e6827d03b611f45f9427d8fa200fc74b831d1d2a02c475641db863a3a5401f8e9704fa235c3e88019002e005445b888f006a0d044038b6710161db43c4841506d63edc6c38849117e20a467e88c504c2076c7524341863a3a5401f8e97063f1f443e686c9159a201490a427d807e3a5c18e8e95026b1b2461b40a18e96373a03fc22106d61b2435787cf06a60d3c0c986710d663b0464f80f701f225ec4118eed165500fe06280a1013a2d4c0508135063e1db418e809d0032005c00a803f00fe18ec45d8013086e2f5c3ba88d712f21d1438887130a42340c13e8263053a096218fc76d063a3a5404e8019002e0054582881b259e18dc31d88bb002610dc5eb87750fee235c4bc83cf1ae6124445f413581422e0c04e40a18682006400b8015014204d445f8d05119a031418f8adf16090d0600c8017002a028409a88bf1a0a031418e831f070600fc03f863b1176004c58e8fcc826b0c7474a80c5002a006400b80a1063e2c1409a8fc706da34fc1c188b7007e223c01a807f062e2a2c2128d570f0e2c9c57f88bb1dbe004c58e8978826b031418e8e95002a006400b80a1063e2c141c18233007e010c4698135117e1094719868f164e235c3a888bb18a61a3467a41358142010c46980150032005c18f8b05063a3a5468292bd06822332050c31d1d2a3a941b08ea50032005c00a8a93117604d422d88bf01420fc41e38925216224c2050c019002a005c7528a93026a116c45f88bb12520e6c46b8809082a0c740098019002e005422683bd0f2609cc18290b1014224c21cdcea5026a24a400c8015002e2a4c18e845b117e22ec086803f00fe1bf44048415077a004c13f829f073524a6494877f11ad24a618e830f1aae006400a80171526116c45f88bb16b622dc01f888f006a01fc49484150eea25e41828ba500262c143c382591a822bfc0f2832b07ca2fbc41c49298eda0d44079834f16b6006400b8015116e223c01a8b47162637cc4bc90b9200224c222dc30f16b6006400b8015116e00d45458dfb084a2f4c6d68d57168e29fc4318877031a2bec11283b319ee0a3413441359d4a0c3c00a8017003200fc647807f1f8e24a41c783c706560cb40f280bf04aa116c09a4929802e006400a899512523f1c1c78ea5152622ec01f807f16ae2bd454588bf077a2c7c5564af5818a005c00a80191f8e0e3c5ab8b9100422e0454988bb15ea1dc421288d7257622fa5c0c645085a2e025abc0c51a7e105457ac0c5061e0d3c1a88019002e005445b803510122d0c5a38dd101622bae35387d2932b3f1c0628ea5002e006400a8045116e00d46478995082a20245a1880b168e43ac31b86450bd60c3c1a78dd10be21a9c77b8930932b03147528019002e005445b8035061e3edc57588bf132a2bd4545842517120cb40538f7695d73f1c1c78019002e005401f807f077a2bac13f8b1f85fe0a7c12a4af58032005c00a88bf132a33da575c017003200547528a9311764b4c2988521018a006400b8015061e3edc6a088b7111e00d43f987f70e360f943888e910eda1462549c0c50876006400b8015007e00d464786090c762c9c32b8807082a0b1c1878fb71b0e22fc5498fc7071e2bac49483f5077e3c940ad817102692bae31d8d4115c7074c0b1865e95270c3c7db8b270c76201c16380170032005402288b7111e00d46478e3d1932448449890eb0bd617b44698f19167e389457f897910722edc6598b048143006400b8015007e01fc12e825906b20e0c1c781e51d4a02847e345f781ee3eea18ec0c5002e005400c831d00421dd43ea8c0721d50c763ea90eb063a02745bd80c4863b01fc00c8017002a00fc2f98e97063a1bac36f88d3119a2b8c35b822116ad0c763ea90eb063a234c2fb830315262b5e85880fe9527234c8238dda863b01fc00c8017002a00fc2f9831d1d4a1f548758387102e1fbc84985f9018a3f1c07f85031b5e309a2fbc07f0032005c00a803f0be61f5487588171d2e1b2c263822116aa30dc359875111ae1db43a187c28be71bb458f431d95d603fc6ed85f3063a43ac3238a92863b17cc46980170032005457589311d2e0c8401f8c8f15ae233418e8fc7072617dc8c14ad7802e006436f8ad68be72bac07f80170032005449890930cae3f1c5e590eb0be645b2575ce97002e006400a8045007e) (q (ReplayFast.packedGroup 6 0x140c6d88523077e093c20a801508622fbe3ea8db1101e1dfc5068a5319822922291c52317b7424c6c74bc3884a45325d6c3d11a9e148e8e18425229a49fa153c81110060a9c03881590c4a18a42a487c10a46468407684fd0eda1f5431288a88a4720443ea8503089a2eb46b583050a4639a46664bbd9e46180a5d6c18105a20f4420742a79022200c0c08073162e432415388110f861db427e87d5079e22a66d8880e889b1d5436f8811089905c61fd8fc9078602e40b881da9103275c44089d88abf157c133887b115201ec3258f7497531b847f84b9793961c944e44b9189561a6a548c55100622a42193c3270b7d226633987d303ae1ac2142ce73050a22625c6c369156906ce32f81b30cb9062e0c58802886b103421a4af59026101457a8d52970b18fc4ed4b8181c63a724b4c6e516d22a8420687ba8f67101458387b312d20cea007c09d0e962c0c0078181233d037606e808296d31d8476b4295852a0ce23ddc38d0f752d5e3a18df8963f11a423782cf06112c161c5833a95eb0e1c5d34adf8a8615340504ac3993a15d438940d58236047405280d4955f1e2c3c6801495431b9403548a78d721ddc804879e912b00cc51f41e78116079a399c7130aea1c5a2cfc5fd071a039c09d42178d7235a4399821688f328845128c8314390f463ea80ff0c5a0f4440880ed08f227744ed8e811add11e623c80ff15422b0c37e85031609068e1e183bd034610da2aac59f200911e607f8aa108f2280c5158cc1145111e607f8aa11b6211e45a98a0688f303fc6d88aa108f214d65a98a0488f30c3c1d080ff15420f4431685031b621ffc3fd80ed1666308c7339019091611e449b8a0d1e2218340a0850b0a6a3dbc53d8aaf05c6282c07d8499112911e61d080ff1542140c5618db12032399c611830f0fa63c4430684790a6a343c32e81450aaa229a561cdb121390f4607f8ac30faa140c1e88adf1a9e44ca1e8c3d115422b0c3ea8b1f01fe18b40768ba90a062bd44ed8bc913512bd607f8c3115e92c7e1e880ff15422b0c3ea8d4f163e28145009047140d2c7e6608a19186628da1e8c0ff15861f5428183d11a9e49c21e8ca27184e269a0f8c3d103e2301258ec49922152c161878c79149233045064af5998226aa0f8c71b194607c221ac435100522563e98f1108f20514432889510523cbc24f4adfa14628e2561c0ff1d412a8607f862d102635ac2a883f521be10543ea8dd69533188c07f4a91877e2a440ba807281bf037c04143b5861e0ed2549c6451da929ee13d83c2826704cc3a18ac31b121c443898015223243b4556817f16d1109e3c484271011265683380e721ba12b42e54987894613fa25bc4b714f6020a4bcc6950d26083c259807292631dc44d84929855a084a489c63b1435235e528863b148d234e7e7890c919b10c41de48c5886200523b5c06f00da100c071910f0ed502165238a490122292a041c0830109021e1c18da721ba322a042c087010a00523fcc6ed0bfa01543fc825c917f26e445dc221192122de14e8308911f1b244de47eb904a39c423985be8dff1bfc30647e9807200ec60e4751900e0b1c40547218dd22d7a347c5a52089116e3a5844d8d2615345c24341944226cc6a789cc84fb1f54281419fa13228ea076c3fb04fa204c40880ed003600742268341033e03843ea833b15323f8c3f487eb00e2172c70f84b702a237bc0f3c08d086d067e2268341082a09f41e788111026079c3ea819f08b511361e780ed003a006c13e88111026079c1fd8f01089a014c3ea8721049e0efc347874b0fb61f7421b8693011637bc5d7472184fa0fec07680b920611a3e1fd8917092301b4038862e88b736c4267444d81da0fec633820f19b90d06076801b07f62ce405c8c6b1531067e6d89095033e28a469b82e2833f244c01989aa81db09f40f383fb0ff60f3c63280ed19ba0a7c88240ed833e077c14f80ed02fe40c2076c0ed00e60cec54c854d0fd21a4a13ec34104fa0f3e31080fe86830fec4018551013a006c18e8d5300e63d0405c8fc4863b01b4550427d87f6200c2a8809d18ca0a8c66e8073033e05fc0ef8a9883cf0fec1c68f5506720cec07f80e301b2076c14f807303ce154440141e787f60e3419d80e31eaa03fc06c81db0672077c14f881304fa022413f8a8f03ce01cc04588110a3e31fa13ec15b049e10dc1df41e7810e0214041831c83b70fec8668ffa832b15dc0f140c5a52a0ce204ec3fb10062c0c596876102ea478c1038916811f285c61389a4808b18ec701403f943a1c7450f40358e561fca00cc32f065605b414d808e802f14e42dd4015863a3a5401f8e97018a02741be86c9002e006400a8045116e223c01a8c8f0442107c861835517ca1f3c3e8831b16a60e6c40486b10c6e17540ca878921d629fc2f58825098211cc46985ed0b7624c2062c0c5002e006400a81db12620c7474a803f1d2e1b24447803503ce202c1b58221242a0d5418f87cf130e0f3c1a541e78682201c3c48017003200540ed8931116e223c0f38c29069243020f3c31d1d2a00fc74b86c906822d9c40387890032005c00a88b7006a10b453f822106d62cfc062889d10ba076c498843b111e09f43588ef7089a1f4473885a706a6133407e8049198e09040f382f2889b0c7474a803f1d2e1b2400b8019002a24c411086b1111e) (ReplayFast.packedGroup 6 0x1f3c7ab8e2d1aae21220cdc361061e02de1f28d650fe900be5109141004229a42e68991122a452436383a28043008407f8a4b146200bc510868f1cc900860cd89e50042283c05b8a4b177e188453540b78f5a00860178a210faa28fc52a80211936292a010c021048a02dc25584b30faa45240cd862300e60b347a98d84859b208476882ab04160a7c041900f252509163ea8a3f059a00840178a21066e292c04d868d14ba1d8c8458244866f1f5451f802f1442326c52a42cd872617f40178a2110261f546f087ef147e298c8da86b718e100862fe8e050bfa172c072819b00420b340178df5139a27949808f530d36079457642cd939a00bc5108a5d0faa39ec51f4021833627942fe8d75059a29743ea8021147e18846688a4a859b1b9c2b790e90d25066e2fe80e70b9600bc085819b01ce0e348358f55072e082404184a7030201ca0cdc5fd0036007419b901b041a153425b410b81ce0e3402b90af02161f544ae84b31eaa2b8419e410b8b3e0e342fe8c7b03360cdc87d810a816f0b34010ca6b14ba199c0178a210d7a17f43ea8a55147e2cec72e876d016e0cdc2e5802101ce0cc67c589e4804316ac52590b1222a008463a8e42816f3afc05b42cd94ba199c0178a210d7a204c3ea8de125be28fa122c09b1a92360a05bcd491b061c42017c761005e292c07f8623072646ac52e840113ca199c2db85ff09be04344c88957122a0c3c3e987b7139a0d0437887d5102628fc5358d410b5a16bc79987c9016e3e0c41e40b780a227940868957122a215441480d3039a0cc405b82cd09c20f5412284d88f9307940f68ad110520bfc839883c8f6f0c3c333835d0d7e38da200c3932162039c200833a805f1d841c9802f061e1edc4b887d514ba333c51f47b78ec2204c53587b714ba1b948d587d51462421c51f47b78cce00bc18787d51bd628fa3d9c22106ba1afc77e476795ea1d9a017c7d5147e279401786e512d246ac5359087146100be3b083930bfe1f5451f864713ca00bc4e6822114ba1afc8a18af514d6361c8c683ef1ff218243d992951a960fbc1e188cd02b507760ee822c8f673ca492f47ad8faa28fc85280328ec339942e691492041185686285238c56354a25cc0e71ed1054e37683910dae205c18285f90ff2023463040eb883e2752045c08b0c3a46f4075408b803a022c0a9444d9a4e48f21cbc38b14f10dd666e87611fb50b6616c822e86df27547408b8285cf42a450942d782920f1213eca5114a61c7452a41f193ca22044f0408f85ce0dbc04786ed089a1bac02b827d0faa25740f882d7079e12e432387b285cf0b9c04786eb0dda11343ea8bb7145a28544e08e7b144d09f613e8811176a0dbe173808f0dd61bb42268a2d142a27043338f511a4109f6173808f0dda09f416b89c1134e276453e8375061e0d4c3ea8d3684fb39a41b7827d19990dbe04786eb0dda11344e48a1d135e1f546df8a3a85cf0e5c1b782e7011e1bac2918e69061e35ac79389d68a4709f4666839786de0f3c22688d7072d0dbe04782e71022148a173c3cf011e1bac30a8a0114320b9c4d28a1b122630b2173c10d011e1bac1e786151432113450e8a0112ea1bb44df88f904fa1adc3cb8a1b12261edc3d689d70faa07cc50b85bb19b238a424d82e70b263852173c36f115e22c4553883705ce48c23dbca011c0627b230ac3cf0f6e03b430a819f0faa1eee51b8b43148918563db8b1b01da023c376844d0c291ede1e78ea103e11ece4e28a0721062772291c387080a1ecc401427d879e148c13e475b938a16944e0465997f628f2291cbb705ae0f3c04786eb0dda0f443ea84b9940a270c4a089f087a31f342d58a191ea227121cbc1f1089a2784617844d011e1bb44e4835d04420d3c20a8425100227da0f8c7d5011e1bac37681f105ae3d640f882d7011e1bb4226861503e20b5c04786ed072e023c37683cf098e199c7a789c519a226e20f8c08f079e1bac28192711022023c37583cf0a061bb435b844d07a224ec50e89d7142e26fc4ba8a01061e0d741d881f087a3023c375844d25ce0f3c58e439793e2276c502895513850b5e40890c6854f022c0448794833f281c20c89f2817b02f4041408f833e0a9c3ae8cdd155a1d14047830507a20e5a047c44d054e1d143ae8aad0faa36c466e8503033e1edc583817f02f605d4018871b10220b5c19d8fe3070e1f94183808d200a023a16bcef31b62140c16b87d2863b140c3e942d79cd246a412783bf07861054227843104fe1fbc00d810b177a17fc8a68a3d136230c451742819d0627820cfc2a7160e05fc3ae8cdd155a1134018875b0e361f546d885030502067c18e87bb06762c14047801f00a61f9425c8f4c833f204414087c90eda0a9c3ae8cdd155a1f54281844d0e8a36c4583817b02ea00c43ad891b033e2fcc291808d0af20efc1e181e704fe11bc00f87e5097213fa0cfc19f0f2a0b7416b86589237140c6d8881107a22eb4407842522e90a06153875d19ba2ab43ea8503089a1d146d88b0702fe05ec0ba80310eb61c6c4088c050b3a0234047819f07a247a4140865988d619645f7419f833e11bc48d419f8faa36c40cf83931237079c7f2839789fa2fba0cfc359072e2e8c23584152299023e07687bb160a246c0cf8c51011d3016153875d19ba2ab43a28b0702ea00c42cc8bf38faa))) (q (q (ReplayFast.packedGroup 6 0x2fec57d82bd117108de5f081d309be2e1c6368d770f2e1c9439d898d046e008c554816b0fed08de7da81d3046e191457f88ad20a108de67783a6830f137c5f08ef3170e31b46bb8797046e061c67791570ea2301c6f284f522b2008c39d83a79dd2198a0c3c2370d764672057c6390fee0a6c2d585d919da197c34e87d30c1e061c0578839074e2182647c72d181a2bec79688b8990f10c40aa83be98ff15fc83c4c6798da34fc6334c7b93f21c944fb4c6d8e721cac52d4c678ea213d2632c7250e72254c4c68911164627e261ac15301fd301632a865300291e563e188970f292fce3ea835c97df0c647314be197c2294227acbe314b61cec27a4be38e5a1c9427842378b9a18fc5f09136843f087c5cb823706d6386a5f0c72514a52e8e392873b131a2aa2584c64f1f650d7651e8725147508de1ae821f17462c248cd90930faa2eb40858bdb01fe140c2dd8499046d0d7610f8b9706ba0aa25edca2f0e4a28b25d6ca1f0e4a287211bcddd25cd087e4e8821f06ba27a210fc9d117462c248cd836b1c36424c0858b9f146a1f545129085046e087a5d1cba313a20d8c5094ba3972e2e8c1b18a0a97472e5c392836314190aa615489e096132c245cb836916cf26c439289ae961327441b489b6955718ec6c3496d8cba197c29d8be28d1720e416981f50d1524ce5b387871c9d1d9e24c86d30f9a1a1c5e381f303ea07b471c8831107214ec2e184ef019a012a0e0c02303811d8e1b0830f1f6d1b9e3c38b088d1f192c211880a8a47048c4fe836713d6048c4fe836106da3e344e9804313410e560c9880a87271b14094cab50f9e2b32091c123025203fc4f987d5204627c2094c129024603fc4f989fb175a2f6c3ea812301fe27cc5d691c2825304a409180ff13e61f544f884fd006504a61c989f5025227b43ea89f1098e048c4f780ff13e616945f089a08247048c4dd839513f61b141108393235627b43ea89f10eea49e21cac39513a60e4c09189bb0faa46ac4f889ed0216131c4d0920706d23ee21cac3930dbe048c4dd8221072a1f544f884a1134236fc8d589ec894317f46fe439593d613f47b141239746048c1c589d3072a0e444d0901d13d5048e09187d513e2128440b8ea889431f547584123872646ac37387ef0faa42fc2fe89f113ea01545bd812313d608643b185f313f5049e0938522872727d41c984a10faa1a3c4f68767137617e44f8863f13ee363c5ca83870f6e274a3b3c5f913e21b5c555468f894227dc35e87d513e2199c59d876d0c7e131c1c98d8f02a639f2250d18d13fe12844f98621072512864fa8cbb13f50e4e07f89f3072627bc4d089f50c76363c21d85a511e225b4499928f011e27fc6778bc909410e4e3ea89f113de03fc4f986471b1627cc2d2839313da1a3c5d1439393ee199c1c99093231a27fc409876719f504a63ec8bef0dbe424c6fe87d513da17f44f881291b6230cc4f74bef93f61f543b146a98f9e1aa41a94bbd83da2a6c797499b8ace266a5dac58f17ba1e9c2ac899b85762bfa03cc5a50c1e18344cd814500f2144a5d6c64717471f544f84b61817e02f25a0cf0d18452cbe470803510723164446880895533e0c7da8aa89643108c6744b1d8efa2c16210880895eb008c0de4aed8c8a4052096c12d1f4d2b8618a80c7065d2a6e3e687d101692a4e7a9897894f317b4844499994b2163c53549918d76384a10bc061042d1ae635c902c8ecf023c3b348a78cce229a3bcc02715351d86360876082af1b3477f40e18d721de2041c0e10105052e0a5808282a3054404140d781ae020a06dc0db0105036606c808281df055c04140b98172020a051c0a30105007600e80ee82b700740ad401b8036056a083c01b020d26164e88cc7144925d626985f50bd525c64dd89eb1c3227ea4b4c6910a012556016874b0e86296448dc9851c8d244e5258a4514321dd469d48f994962d0451b4021804226ca46bc0bf1f4d22be72c8808912b1b144e1488184f20b7a41bca59142606ec4db48119af2268c1b489bc901b191c20f8a0488df1d2c01687430e361f546d887f31c8d118653e8460866f11bc19b84688fcb225452547c98eea4a623d6c41508d100b63a58743005a1c6c3f992568f572cfc3218ef915251d8e5a089f08ec31b1436189cf2096288a0a6c14d01051bde10080dd067511864f78d5d1b5900b63a78ad718ea00b2018c17b08d500b6016874b0e8600c47a9874f14d629645368461216228d2230c95f13d2247431b816108c20d84661830f0cbe19740c485871b520f6c14b83b502c5118631b899912be24740b0830f06c211844c58cc30cbe19740c4858702c511861b9841f061e31b46618f6316c211147df81cf036a334a018cf53029e00c40c08a7a80633d4c0a78b210e9e1d2c37b8083006205fc69c402d9ea6053c3a787610e1a18747a9814f0e9a3fbc1278461002a2cbc0168ba7070e1f5a3b0c7ab192900b6016874d03ce4b5a37bc5270c3a05d40ab80730a2e020a2ffc5a315f1167e2fd908889b31b244e644b78c763612200c30f13ca101419c8b9908020c5c4fd4401817e1f440ed85bd1461076e0bf8cdd0c42038414f81da87ab1f442de43a38c763c421cbc405100605fc37b82ad151e15447c0862e868310ac6ab880c866f0b3c87342cd8ea23bba122c36b00fe3ee47a780fb0f9a) (ReplayFast.packedGroup 6 0x22e44a9494b8fd224bc275893b19da2ea486e494789d624ec67687e9125e33ec67a48d5813219e46748ced12ae20544af894b162200ec46a86e1002624ec4a3863b17f633bc3f987f71c4a0a6c7e54cf58fd224bc588833906b233d2275cb11007600dc01e84eb0d6a122c6e98952962333b43f4892f19d2256c35b86c10d8e1b2435d8957127624ac4a7820d07062c4467dd0dd0eae34d267ac03b0072428490f4ced99d2256c49b803b0072107c81d47e999d2256c1b087e899d31774742460f9d16082c66e453781321fcc3fb860d0c1e0a6c29b81671f95177601c803d129618fc2ee4cd5807600f43608ea298532d544a7495986322562427c099185203e42ff880b0ea20d244274cd1970a277a667c6b70d2629ba661c27b04e605440a4851f00e5328e04481a295e7328c3a2881515e6023c52f8b0308b62c5c3718ade99471d1440a8803011e0fd44fe8797174a328c40a8de1146616943a28af31b86279a65fc6ef1ff9328e525808f14992d3e46d8b4f0e25327e3978a50993b17b48d84c95962e200a63fc30518fd323e371906898ff0e3c8014c7b8bda31b2548c3f51522200a636c6e92111319e0a5807297672ecc77240eda35603b25b4cdb50fda2da43a586931572098c66e91d298cb2c5c54e4bf39fce0bba2b2d1bb222d0876760821d16aa15942664beb9fa6197a5f1c38311b92f863338a3a9507256c48c8a8297b7120c2be4bad89663b925d1ce4914952e5e23b8e168aab1bc40288081011a15525c3c4a320c6172a5bcc0ef07852d9e7a48bf1067d0c8e19183d4958703cc1a94aa18bea004c2844a778bda43ec2e58d7500a6020c03984d1239d22a626180bc8abb13342ae85630c1920362d28ccc8b0f161c3b9c77302ad1236581845b1ce612343748bae83d307a46444801905a20f4433882908ea3b4a08ec16b02da04723f2c01f0ae91b963958c8e89eb36c459f40ed81da1f5407f8db11b0913ce525863b14a911be0108a31179628fa076c0ff01da13cc3728387040211bc34a8693041e12bc25290dd14ee01ca279c6e5089903b607686e501fe13cc226c46f089913ce8da84f281db03fc3ea80ec89e713d4852880881db03b48da84f31012203429f44f3a5e203b623786e50d2a1a4c10782070fca12bc03984a503ce03b47f7814b077d03b607684f28fcb03fc64e927689e7048c8f884fd166222ba09bc4f3026d113634a8693128a12bc252857481db1f5407f8db10dca03b43f2844d25e11f966da874b128a1a4c5618716889b113407f86e51026200422d87d5082a46d4454444d81da1036002812281db0f3c3728b691542478c3728b69154210343f286e501da098c3ea844c8fcb0e1c40983970675113627e844d0fc9098e6da874b15721a4c64e84af094a02341318574871b0e3407f90b101ce2de47aa4b35840a01ca562c48b1ce517be07385ee94ef03746c0498d9fd21e4a4c4c69b0956020a2bac7130e2e15d429549878a7e202244ac895158921866d88bc08f1f292c3b88a488d3b2a2c5404663951610e2308c3ab151517f606e80bc8bef0f947678f3a866f101419b8338884310846f445f38d1e2bfc4468f148bdf0cf41078b3506751766289860c8b0703fc9708d8f1016105430f92d68a2b33742058cdd041e0cfc66e820f0c562cb42e4869a80d301c43af806889eb477420f909b25a1139616e8e44897334fc3c243a7871212e20dbcbe100824ae48128c6d03a606dc154c4231a4508de2688986836f238427a409b88461e3a020c237175a1fc40208e1b036e0e9c2f7835d0bfa01545b3809b055235dc6df8afd172e131610c85f2874f1fc40208e1b17e61fc40208e1b1aee1b5c5cb8237175a3bcc7a8423781360aa43f880411c3606dc6bb90930bf21f545b386d706ba2e5c10f85f6813706dc3f880411c3635dc1c3809b175a061e2fc8b9482171284376810a813735dc3f880411c3606dc3ea835d030e1c6c5e082370b562d9c30884a10bfa026c53b42378fe2010470d87d506ba131c0c38cf0836f2f6c3f880411c3603fc30885a5030e35dc5f081b70dd62eb455b919c836f1fc40208e1b01fe18440c38d77102e1c6c403876d18fe1f020c3cbe10fe2010470d863f17e5010611b81870ace06dc5b3804117c22eb463691591f6a191427a8d411db21fdc1548c7b02da4af45f58bda830f08dc0db8b671de601047448be1175a31b435786ad098a061c7da864510121c9439d84f518ca26346a087e7055221c47ff92bd18322f6a11bc0411d122eb477986e700823a245f08bad19de061c779921f170e2e8c69f8be0836f01047448be1175a0e9c0db8cef18cd06de0208e890fe22f845d68237074e3bcc90f87d9170e35dc38d863b0c8a18445d18013036e1fdc332816d0afe13943b687c5060a2e5c10f8ba089cb1ab4272836d02390e9e5f08ef3098a160c35685670cb908de5f08041175a3a240c3ca5b0e5a26247798b8718da1b9c8ac8bfb1172303457d8cad0586130479687e71db21452020cbe11de6137c0c382370d76296c4a7898922b2074c6068afb0c7619140208b67074e0b0c15f86b523ea1c2a1d3cc6d1aee1e5c27a8aff256501065f087f1046e1aec52d8c0d0c8a074c85e8c6d00820aa48ae8c2f1a823e445f142bd89a2128c78e423789be2f84779921f03a608dc52d8989181a)) (q (ReplayFast.packedGroup 6 0x13fc3c584db15ae01c43a4859d078a3dbc38b925102462ae40f082a1053a142c02b800512ba0cfc79589510105142e37687cb0fbe095a1e2c439072213fc557876d0e1e142c0aa8cdb0789142e27f876d1516048a27fc391087203fc8588749129a1c4c755829d0f8e1f6c3e2445fa00203fa1c8c45f0722286c5288b451d6d117e1e787d510650e461e7839114c228948dd8a670d7a31c21c8c63f087203fc22f8391173d117e31f843901fe117c1c8d2e10dda1b5c61a8391060a12843fc8055171d117e3ea916f1712048c31f92e1036e18fc779880b100e10543fa83c7077a4a546b09011013200dc0db868511a607cc25c89ca88730f3c3ea90e1185639741e78c2b0faa438431f80ff0c3e2e24091903d20410b5e38b87191abe40cc16b8aae866f054c36b8391060a1e342fc87f884ef142c30642758dbe09163b28978843f026401b8cd90c8e35bc60687510d1e20bc4558e4b0cce191c35084c9242217620bbc8170dd60e1c5d48fc121ba01cc4058d8102ee1eb2100c3ef119907768068a61146a429c2ca8686832b3fcc2a187e48257026401b84c70489049618b89fc8243048454589f4824332b454589f2810b071408181388077087c01d8085189218b201dc03b043e021462485e11de900ee09080850fb2087c2fa85cd0076010c1c2810d00e204ac40c8195163e0fbc0ee84bd09a204941358013040109ae06c84c302710776037854323e504ae10f85f50fb2004c2cd826b07de321c0ee812a84d7087c01d80430b361f6400985f50b9a04345d48125097a04ae2a684fe824b026401b8125062e2a2c6c38425015a3edc2b380071ba104964fb88bb137502b604c8037062e2a2c6c384251bf63e447db85671ba201ec05880ad10f61f4c67b83b3051a1c0a090c0850fb2087c0218385038e0714090801304d6049426884d3002a0bf413a812b01b2080485e83370b362a842a782770f8a2ffc7fb4337a1ba01cc101833884eb0e148f381c5043e1f64009838509a6005417e833b08be0562092c013038a17d41c2812505fa09d42cd850709fe04ac2a787cb08be0cea13ac1c7189218d2135c1c503ba09ac092cc05002a1664092426b87de0e14217824f077a09ac13c82751ec20cec077812b221107761f784d109a60054217824f077a09d40774121838a087c0428c49070a1f6440c819518120494269812103ba0052092c5f50bd6004c092850682430e1410f8085038a1f6409081af1892134c009801505660cdc19d90dd095e15443494337813200dc9478d2d18562a0434e8645062e109469487f320be2c6476c828f1d21065610f8c050c6e02143ec8819070a077494741218fb2206462485f5070a04ac08f8013024218dc6028195097a134406c82011b0e10e40eec3ef1fb9048600985f50bd630242688aa101b208045a84085843e17d402183850fb210140428ba5066e07145cc812b023e004c2b689750bd60ce400a84bd072e1fb40ee845708c64a541de81208adb17d42f28194866f0e145cc8405070a0ce402187ed252a2e9419b8aad0ff60a94101846501b2105454f91dc810b101410f8c490eb60214202821f0bea010c1c287d917320ce4095811f0cc6134c4ba85770ada140434886f48cc702141c28b99023e101419c81c5038e010c10f8c490bea195c00a85eb031612f4268845708c6077406c820703be3fec090c2df0eda198a042c08500860e143fd8336810b010c10f8c49080a0e143ec8b990672038c31785490a9a150c0909277010a271c52983ab22f102160f2821f00861f6493b88b709a203641038d850c76021245bc5f509fe1bd4103848901b104862fa84d309fe140409089750dea081c6ca80d88fd3036419d4761859622da03fc099006e01fa3adc8151ff2062a2eec0370ea233bc57145458b7a3eb4514411981322ccc08c44eb803e424210fc7d90fad060e1d683b302ce063208ccfa1217500ee1b5803a807b083c19c403b808600ec1c2803d043e04644e88b99067202fc1018aad008613aa08cc21f023200ec02189c9021a1aec3338545126600dc04c89c91906273447487f70fe60a6c38d81b704ee10f40c189bb07b22aa22a2c099006e270447489c5190604b210fc03d070a0cec06c80bf008604644e4803d00760e1419c81e5252a24a42758a9f139602444e68ba513a2087c3f944eb89d6270208cc043007a00ec4e083850fb20ce419d8207041e02fc07180d91dea2ea44e687610232004c275c75b0b79046625286930a8a3d4c4e58a9518e500f6021840516da274201dc5fb132900e636c8bdc806f17744a187d512b600dc66a8956806f00e4493836d006e13ac4a7803b007a046435a895282331d0c5b98119125d13ae01d803d192100e601d803d00720d841b3836b125e24dc4958043191e253c7448b54807300e401bc037125500e601e803b1922253c01c8355183a107c3f4892e806f1b24275803b006e00f41208cd50d6a2d5435982e112ae254c4a7876d0e861f0c3e386e1127615fc276411986f200ec01b8039007a32444a78cd50d6a04644ab8953019a1b8c3a1893f195e24ec6e986c711ed1fa6647893689d713ac6748cd512b513ae588803b007a30a4676895716221fa4497803b006e323c49588d509d624ec4a381e5041e252c4af84a5095e01cc37b8359047d257e588803d1ba6) (ReplayFast.packedGroup 6 0x285c6258a3f181a201c51e876d2206362407d86d70422270c5ab80490f6628ea07dc7d5005a010451c8db11352285c403876d181a28f46258a3f06be1f743f08603066e38344e182e10442012436582408083023c0208a5902a600b407d8a25022626dc849891a8227023c64c8a5881f7326c52c4041805a054c2d58cd900820c3c3ea8db11e161f640bc811301f603e43a883c5047708ec20841798082054c2d58179190a048c3fb83c71f5905e6020830f02a616ac0bc8ccd0faa00b46d885ab14a246ac50d84c70bbd061e2d586410bb905e60208153005a1f540bc8db10b5649c47338cd9061e3c2c6f58b190ce610446758751078905e6016804102a616ac18783210faa36c40bc86eb212632140918c791bd6199c0c38c31145a28bc064844c830f269c4d88c97135d05e602087d508de408c0a9c02d0faa36c40a98a29186226ac0bc9093167e292a0bccc331431054e0168a4500821f540bc8a1911f2054c52386df094226ac02a8dbf15fa13144e24153805a05e450c8a450faa23e402086670d7a3e2c59d876d02a60f420bcc041011e00b452785f92356291c6418a4b0dae1edc4e240418faa00b46d8804113ba0e1c0bc8291030e286408584c719e226aa148c02d00821f546d885030bce00b40208a290faa05e46d89093186226aa0bcc02d148a1f5447c40418b5600b43ea8db1184e0a4402081790eea00820bcc02d0faa36c44034041805a1f546d881790082201a0bcc08f1026424c52c8c99136d01060bc876d008216ac41f404180821fca0bcc813070e1bac40b8ba91f824374039817908d21054019484188220f12409c02d0faa36c440385ab011e1db44098a251a3620fe01687d51b6240da409c5ab005a1f5443042918b5600b43ea8db113be41bc1488bc113ad0a468498c99133d023e04787d5005a36c414890208bcf2f0450c445f88be219a148c291011e179a148c813082a10945488122847f08fc120829105e5103620681c2907b0e440e1483b811e1f5451d89db23ca1f5436b87b7138520e664189c8906703cc354482f85c2432c2334037806e2562416c037109d026604c8a82905702647e541e9813200dc0f44801806e02644004767806e02643b346e581321b92345c0990d1520a601b809911f5209e01b809912d917ce01b80990be512e601b80990971209601b809917691eae01b80990f55208e04c80371335208604c8037155104b601b80990259207601b8099165d157e01b80990abd085e04c82168fd700dc3f542d381320b4a0d9c0370365096e01b809904b51de601b80990ef1204601b80991ebd006604c80188ff3026401b89908fdb026486047e781323f8235cc0990d711f8e04c8aa48fbf026471f47db8132240a3e5c099006e2c8a129c0370132094a3e3c0991f610bce01b82f28f5b00dc60a4651813200dc3284785806e026462c475b813200dc95143df813200dc1ef42e5806e02641724759806e02644464749806e02646f94703813200dc76e46f5813242ea378c0992171063e04c8037031d1bb601b8906812f00dc04b46a1806e0264477469d806e209a346c0990fcd198e04c8ede8bcb02644bd45d981323cb22e2c0371ce1160e01b8e388aef00dc7034573806e0264669456f813200dc735456d813200dc6f64555806e02647484163806e058a2a7c037013239b2285c0371b5113fe01b8eb289b700dc04c8dd0801b00dc006445f806e20aa21cc0371049104601b8828881b00dc41143cf806e026453f43c5806e02644244391813200dc57f438d806e0264417438b806e026441f407b806e026403d430d813220b2157c0991081018e04c8062855b026441e429d81322a9a0e1c099107103fe04c80370f09022e04c8ac6805b1f5401681c3055a0e2c07f91ab0116188414e82af11fe0c3451d839113850c363ea802d03860ab41c580ff23560e340458621053a0abc47f830d135e26741c8d05716621db422f81228717072c2c1430d81ee070c156838d055e204420f8b7b22ee0d52157c7d501fe00b42fc808b055a18840e186f107161fbc40e8a99216220ec6af8dcb227e082420882a1067a1ebc54f85c91ec90ab61e781c30faa03fc01691ab053a1f540e190e5011623fc5df8a09140a072c6c38123191a117a151ccdb09f50a762b990e08387022c07f861f053a070c00281232196321c969842f002a10548588cc517bd070e14e83cf0faa03fc01685f90c3e022c8d5833720ee4384615863f21620bfc2aa87b11b0e048c86592d3082a070a14ec0ff0c3e021c1e787d501fe00b48d585f9070e2e548708c2b011618fc3ea9197251e301c20a8d610eda4a5467e408b81fe00b48d5808b040b06dc3f941cb941218fc502408b879e1f54186402d8faa03fc14e802d079e2b5c045871b0eb20abc15182ad228e072c19c833f0fc617242b741cb8faa3dac0e58f990245072e3ea81ca81172b5c016829d0faa2084107829f0556022c3498fd503970ef4084c4151c5d022e56b829d1042082c02b82ab040a0a7c152820f00e200b43ea80ff0d1a12ac2e285c907220f0c05e8123078a3b943ef81cb1b26022c08441cb8faa3d6c25081ca878b25dc7b5439181fe0a742558ad71042082c102820f01de1032016c0ff21620a7401688210416083c14f820505562a7c5bc840c853b1f5407f84390722)))) (q (q (ReplayFast.packedGroup 6 0x461e4831107420084526837317a2105c04b841d179e0cb46218c011f7e110c0088235014a043c40b483b8a760a7204bc0971075067e43e82f0812f0084526837313e60c441e4832d0876067c3278443088a30ec0b48097014e3a6241dce0313e5205e07e82f11106217a340c9050532070c34088138b0616ea3fcc30f016e0084526830f1f221d8c6a089050ff2089440985728ff324140108a4d061e3e443b18d41183a1fe4409c1d314891fe61c8838b0386217c5a087f31cce14f467180fc8fdf1fbc5df89dc8fdf0084526843b1f061fcc76d8a470e3614f452585bb16e61f444e2853f242919f6249867d006e1f4a3f2caf9168220f237fc92d146917768588db08a1b34fc2ee40af8c1a14343f986ff015d13fe677865d0fe61fdc27f853b0de91f8643181448fbb3c5c51947d99e8a3c1220ec41d031211122eac41f168e2d4c36490250faa485418f83c50f9e0c6c42e834b0baa03f23eac22120751efe1c881c306d640fa3dbc30f1e411ed603d88848f672cb407285ca8e4f14343064641871e2d8a2a4d1b50a92190471145498c8246d43b68405162e0fd48088549188e46b418289768dd71f348bf85bb0b7a2e5c24a8673053d086e664821b01591b7e23287b508d119068da8755160e19048ac8627168a1dfc517818f14911b5e35d90131f7a2b92330c20b1d15195e20888a48b8f02941a8401d803a130a16cc22d045e0b6416d8daa8b8300ac01385c082cb122c5f84145814e05940a2457587b215b22b8c151077d14063478751079d131e58d8a34837f131c0df44f380060e4433044c7871621b2242c0c10aed11362428692881b21dc1e7429f818e033c20641d986ce283a0b8c01301b62edc310928f024204e63ba84f281b737843108cdd04e6436c0b8845103b62e62009d0d5176e18842b8813907ea2edc66e827300260e944854013976e43542638de1002604e41fa862119ba0a1c06d82730ff6076450c89ab120a14042c7877515da1e943fc82e1148e113414f820b0df5076665e81d881b724545108a55136613cc52580db1c4a2bb478c91210f1220f209ccbb70026188409c8915144229544d984f313f6292c59381d3224238942b6828719b904e631081388ae3295c5348cbb149914063108a45143226ac2c78f7e83b332ec50d402f853a094a009cbb7010a004c0178a3e80272edc04281d9167e43546d8913700260a7a0ecc50103b22cfa280c7750cf23e743ba9017195a188451b44c7a1aa2edc35b829f0d9d04e63ba812081b729546568a4a810b37842f887fb01b6337431486210ffe04e40429293000a27b44fa9195189504e61398f6f156615d4292898c81b737842f887fb0ae20fd466e86290c4209c413984c701b6130c1de845708a204e2263c5f10946134412b8f7d093a131c8c785008ae317c42e3811f8c4227ec4f98cbb13e902161c786211bc243543158cdd0c5209c43ff82ff010a172406d82570dae005432b91931ae22c2c2b8811f0bd51b5e0818cdf0356121c2f5425789aa344a042c2ff071e3df4042815d115212ac242871715721bcc0f082568b8f1884002838f00a20e9c54785c68277036c261813a8b8f18a4138849d0b8e3df409d84a30985171e06d84d10b8d0e9e07283a6853f1d2c6da8693096612ac3108575053e337232cc6e10b3d19063158b0682bf18a466e86212192057c6ac42718c52337431082710fc9183e1bb8f1289bb1bbc2cd8508874f0e3c26e42158462078410a42af80a20e245c083a683430abc442413d8332068409e46038ef60f3a243c4870c050b3e1678c608c07135493b45f98b4a3e2a2f3cc530966021a2efcb172271167644983ce8a0722741e2435d86ba144a265c71d1415131e7bc865689431ba431584a0898b1ba464e84a1965a183a237c38921f911361588cdc87a33d6c05e438781ce46e21aec8a3079d0cde0738d3285a30b4477284cb0b3905de259817685230084536427581d2315c03940a189621c8405041ef93ba3fec4f941878eea156440341798eea3f9c3d041778eae1a5a0a9c1ef07ca2b72089c77f1221042e0ff8be2820b29941b089e281f71c9c00c40f786c20caa076c10501790316396872b0385023e6d98d17139d01061038f28805b20545c98b248043023c0108041005a29645bd8a12805b1f540168db100424274016802101da281c062810d00821f546d8818681db2dec02040c5818a008402089a316f626b2062c041004200b407b80c519262ba450440c5948a2dec5034041804200b43ea8db10a69008601687d51b6203140868041167e0082020c0c5021a1f540478041148600b451b8797212603ec08580ed13b503ee480812d144d03b6062810d0faa010474684a10dae1b7c4e187b7147503163ea804101f6276c06287d5011e28e40168db1147e438462590bf01da285a062c7d5008203ec4ed8387011e290c0168db1018a044c2fc8503144e05dc5f087be822703143ea804101f6276c1c3808f148600b46d88603235e09d43f987f70e360d741e3833706724a546708806818b205c3ea804101f6276c1c3808f148600b46d886d70fde270c35b86df0442201c32c876d0fe61fdc38d83c7018a1c4a07dc0410faa26a4047802d146e0c8407d8e3d144e46ac2fc883b21c103ee3ea802d008228e40478a43190a048c4d483211b62) (q (ReplayFast.packedGroup 6 0x5a6333876f06e105460108a4d148a00c452386bb024227744f98311039d00c60a8801b149e04844ee89f3062200845268a45000a05a450c86e904c629240e786c1149620543aa8305092232fc3ca8b5d05ba2c5c0188072839f1dfc33787d30d5a30342138fa903a6065628185ce82d304840108a4d13e6001411981510036293c21d8a4509be1b1c7198a4902621b8c2138fa903a6292c03d87750b1e2214299415fa4fa0bba0a8c9f30036293c0908151002638d20a8c9f30036293c09084a1000904560b18664805f1c4475587c4803729140a886430c8a00bc514801b1496008403b8a4d0242277421d89051a821fcc3fb871b07ca2084523830f253e0f3c1c58871053a21b429d853d195e286436384ef20be2bd470e811502220cbc60e81cf03f1054609089dd148a34fc522890519de1fcc3fb81d30ea219741f2883b079d00be03b81210ff1006e0108a4d148a04844ee801b145200bc6a086c1120a1fcc76d8db7053a070c0a481511a56160a0a8c7d30b7a19cc338829e82931ddc129402f86461fda00dc01b024227746db8d410eee291448287f30e6a00ba00dc01b04660084526812113ba1b0421d8a45029209b46db8d41004229343608077120a1f8c15b82b905a905260108a4d0d8229143d08d010e361cbc50c8721148d006e4e28021149a04844ee80770d822914482830f1fea08844c98153069e0d4c5248a470326006c3ba8d2b12fe19c46a082e50e361cd41568411014602942558abe824329140108a4d120a04845278077032a057c0a48a4b02a24af44d58169138a088469f81d30eea2cfc4bf86b3063e0fa63e786a902e703cc3a4416982a20524525815f0242293c0b98a490bce10cc5f141518292292c0af81950242293c5148c83148e34144e28221149e00845268a45120a34fc0e9902f167e1fdc76d87bf063e2e720a4c79702be0fbc1d081950242293c03b817314920c8421d8a45120a34fc0e9929f07220f3c1e2816900364af44d581490eda1e2c5578d2b10922a3468f815116e211c44e28439006e0884561414982e6292400d815f029236241f48d5f0e8603a41db43e987de1c4438985690a4a146c0418a8d22ce0cea0b4ca4f148a28a43f987f702530a6c44388ad11860fa402f816d02d604a439e415f948a27cc0b48a4b1a7e074c0af443383ca243c52343b787de0cfc19d8383042505261f781731492212466b8fab151a09e428d8ddb0292365a0afc121149e008452689051db24a24452815e8253170c24c8bea824305cc5248139149600845268905032a1dd409089c506d608848888a4702522b3469586b3085614543e6847f0d5228a459f85bd0d1a029421c412182e6292409c8a4b0eea0edc5238d0502410ede1db80bf070605cc524813914961dd40ca8a45080a008452689050cce048406d88dd1452079467c8c19143200ec4d5854515da24cc37843b787062e620f7c72d076d05ce0b9843f149e16040f78c8f0865160637e8204887f05cc0f78433005b10140164433986e27120b9c17303df10cc52586fd06421e3c6938dcd082a27cc0f7826115a6291c68285808867292c52786fd0ee506560108a4d02e61b0452541738042293435d86c902bf10fc5234139880a2a72083c62b02bd006e00d8415148a00845268905027209ec0838a4f1626292c4049103168e1db43228d990e26058438d87430fea291c35d8d631041041e0838195148d041e01081390c2a006c20a87d7114e292c405881f199618dc218817101b6021425e85ed020e17aa09cc01b082a27cc3318a4702e6293c405880902722edc2194173804229345228905101619143218ed91149006e5228021149a24140b98a470036293c0e988b713ba22ec4f9896f1f523b6441048bb9b5609ec3b68fab130d22de0108a4d148a074c4828f33190a35044f988210c8a440a00dc8a71496392400d89f2914f1d14138401b9b56335c96083bb07fe006a0cac74b04e105ce33189f304f6335c96081731ea60652331c663149e25541384663804229345228905190a27747d481d3084e0e443318a4b0e862dcc94489c4914b25bc41048938762033c1ea41b1836203d408b45bf8dd21a4a192c3250b7d19863748660911b2efc52748839662281a247c37b1f910dc688f86c10da21c7455887050f42229c1b8848f1e691fe63fc89dc90e737ec5ad80f3011521961878f9090c3146c388484f8e221c4c3fb83c7077e146e13c82731986005428d8f3718cd212621788c4907f0c141c18466902f1ce414e4773979a29222c0cff5138910fe64789c4882f04743fb41699c9227ca03bc021149a01dc1b589c480ef00840b48a4d0b0228a403b8a47041a0d9c50387f70fe60f1c38d910f02ca1a6a03bc021149a1aec5228581145205a448284171eba1fcc39787390fee0d641e383e3087e01dc031849911622faa20bca07004216045148a4d02d20d643fb83c700ee126450c8043082d01de2dd85c3017e32d403b4581804205a4526836d1356107607387f7078e46e220bc36d13550ad676c896f055f3ea411ac667126620820c2c5fb055d05a60108a4d06c227720a3c16d0f8d025e3338c6d148d004620b83c9004229341b9844506220cb40b480111bfe110c7df8bcf120a0eb461d81d1030a029c15a8af1028e21944338873061a0e2c0fc85810ee5) (ReplayFast.packedGroup 6 0x1d441c8421f804210ec1158c4525ad06460108b310246202c20a8d6f0eda440c2d1821f14be1d0c42740b38c1a184c0c880b287972b3c4ef43898042433c8988a1086e7218438940d781ae02f20d5c1ab034e187454280bc86ab301487943239486452c2eb431d8b7616f4065881085df43ec2a6838720d63fb47f7909e81cb02fc0728b2d0b922afa01fc03f144106fe7d18447168e1a3c0df42e58972301a0efc1df22f50b562068266858b3c6428041b5836a108c2224123824627f215bcfe9034509ae1b98f9680d707cc7bd860f065605b416940138cba175c2ab8826800f004c503806b13ba001c44642638e861c4c65781cd8e223aac88640078026281c03589dd2086004c503800716a5004629e87de800f008452680110d7629140098a0700d62774154902503a60f3c1b9863f039a001c0058f2f177a22ca0e6ca450c7e008452680110d76199c0098a0700d62774154902503a60f3c1c88373120a086c0e68f9b1012070c35588e3061e050c1a582538162136a10dc6bb0cce0dcc85b86d703ea0c544028687087211cc5ac40118026261c5228a47002218fc0108a4d0026281c03589dd055240940e983c510ba0e4443e886f06e620143ba830f2086050c55a8fbf044a0bc40fc8447065e06ec673401180d600444f9880b100e303459f84150eda292452591030e8a1c4c7b3851b077e43242a08069908a1b8c03441e983d2197a035c06b039b004c29f406b948a004c50382a900d626ac008880b10122d1c10d81cd149d086e0098a07148a06ec0108a4d06fe24143fb83e1088e0aec0f4c75b039f417c3f941cd8026281c52281bb004229341bf83210fe2111c22282bb10460a4c43e8887115a0fb402f816d0cca1e74824859280d700444f98321004229345228013140e043429f806b07f607341c389c5055217520e6c021149a004c5038367148a28a40c5c2a916f620245a380d1831616f4054c1cd10a202a4068816d1f1d02a605485c6839b21641c88ce7058a0d520c5c7d1031506be2de83d5031716a426d406b8026281c29f8321148a241452781af14521fcc3f78d3f11c201ac3fb83e116a62d1c0c541af804229345228013140e14fc3dd810d002227cc87d854d1fde0e1c4e2880b0c8a17520c5c81d0eb62c74415406b949e01ac3fb4011804229340098a0706ce004c5038a450316293c20c8d3f1956380c5a18011015a1db40098a070832291448281bb1d7a111c33283cb079a0b8415d88230afe142c0e18a4b0b121d5450c86e10f8900460108a4d0026281c52280111c0632ac69f8a290832241452381af03763af4223866507960f3415d88230a16070c43e849b20be0bc436a8c88835f004c5038a4508322d0c6558d3f015b2d1c18b80ad000e136a008c18b149e004c5038a450022277420c8d3f1c062d0c6d881af148e07344d58fed043627120e6c021149a004c5038a451c0632ac20c890503763af422383cb079a208c47181c2835f004c50380110a2a27720c5c013110505a62f68e9e824317ec74f40978f9a3e1203bc269030501ae0868a290026281c48283e107c61fcc39c82ad10aa01ac2dd84970b8501ae4ee810d190629140098a070fe601ac4e2838907c224141f1873900c622c415688550386292c2458499092628645f580510dde06bc03b81cd000e034489a85f504d6134428240778fe61ce42c18f890ef216f2035c013140e0f8448283e30e72018c45882ad106a00845268077148a1b5403581eb0d0101ae3448beb009a1104121400d801a212a018c3bd04e6337200dc3150821004e0108a4d024227745228905002600c451480970b9a006c20a88490aa60c3c1b088eb069e089c62286450de20f1442e8e67179203f200dc01b149e00c4514801307ea04844ee816914961dd44038021149a1b043ba8a451a560ef413083bf120a1914321818b21b6073c3578acd044e1bc44e283cf20321ae42b98a4724fa163c0ba8a190dd201aa0e7c021149a0d8418789050ce23e441e78e670871062e524866f148a190c524877f1012247c38588b9166e0b0c23d851111461a320b4c81507ea156c0c540978026006c5278097102a2a440108a4d002636c451b8031145204844ee8905082a21242a9830f06c2392c26487e6812f13d452540318036293c018817109be2edc525877500422934360812113ba291427a85cd0bda2c4c40381970c860c3c21583c5113a054411089c5012e248c35641518d5e1acc33884cc80630084526812113ba006c5278013176e292c27a8a490cde1dd436083a108762914482830f06c225fc0b488071626271452386450c8610ac262807b1a56286448988750b161c8c0fc80188027006c5278121148a00845268031148e1aec0a884df039e28a40098a49176e292c2c7908c839f00c452381510932008452686670d7627cc09089dd120a2b9c0f681cf102620c20e7c6bb0cce2b9c0f98499039e012c1bc8eaf17a61d9a0e7c6bb0cce2b9c0f681f5178e1264277853b07bd065624c86670d7630640fa81ed03d1054609089dd13e60c440188a470cce073c18e8021149a29140e78a2902a2292450c8031148e199c35d89f30036293c09089dd0b9a00146ec84271f52074c0ca85a7071a292c44f88150e8a13346108cbe832b2cfc2138fa903a6065466541cf93e6006c5278bb71745))) (q (q (ReplayFast.packedGroup 6 0x151642c84b88a5b219427b409981322312226c8cd09924ad40efc6e303be053c349854d0fcd077e371861d0c4e1894226852d18aa01cc2b483011825026638d8545043e026430281df0d0223dc25c840d0d96241435486310c4e1894039820b25e6177c45b826f120e105457d49079fca1a5434d8155000e186c374848323aa0052482c545043e077c25c88f71a0a0fb427b82910e561cb427a8d41053a2bec0e98d3f08560f3a47bc0210e3f2a2c09146818d0212e20efc09903be13ec29f82210e3d2336401862521911b2e707843c83bf13ec25c822117f623dc27d86cb087e1b1424886b7013221b4215842d082a181420684b909ee13d438d81df07da1aa41488d41018a074c1c846a99e2e22ca0efc43b024612e42a2821f09ea1c6c19083ef119a2414813833f041e3eac4a481df19ca0a44354872b0b3601cc0b086f50fed241619a8694919b048c1f786050a8a087c46e833b119a2ea46a648f780422a2a38fc4db06c60d3a302c0990a8a087c25c871b118a2134148871f0c0a048c47b86b70dc6240661b84fa91ef0a4447b84fb000a25e46d383591c0123de6478c8507d9181642682910e3e23142a2821f09720084480871b120a13ec30288f6920b1c6c37188ff1882001c57d841512070efc30f90ca8c0b1b2c30242d584c23eaa15fc2bf05a9240660784f691ff12ac34948fb896e188247cc49109723fd427d484d918a12e427b86210c762edc42648838a62220c48f48f7995e10fa477cbbf09b523a631388be91ab0fec19d8339119b0dec45e46918bda12c456d8d750a2a29dc038860885a312cc8ef8691041e0b4204cc0991189220e13090c90779216669384908fd314fc4044099824a0c3c1f68545043e02641c283ef1a0a1c6c02087e91a9a12a434984fb157612e2426cc1f0921026638d8545043e049418783ed01321454148871f109a187c3118073041e3e4c137898923bd213642c84f6863318ec27f40998a8a087c092830f07da341427d83ef0e360264148907f063114be838843c863312447fa84b88133151418783ed06360c6410f84f709721fc42978c0d0c8a190c57d841508560efc04c837b08e2409c00345458e3619e42a2884d1106048c46288151aa1231625c853f15f522fe3128072917b0f0c12781de811302240ef87de91771e0c32188068e53205418287290f2922363ac8808910719e442685450e36223427b863b004222cc44148b78caa194c00a48b3902a229e4018625162d22365e184b8910732ac26d41a5834a03ba43ac41910db2bec25c4865968610f2430cc170971216631d8c0d0971132e50784cb1419213e72d89cd0dba2882426c4b909221c7410f47f98ff226da38fc4b90e3e1242425c4cd0447226c44f843904460e3241dc7f313d1209e349869b0dd22512327c2190d5502be2d580ae86c70d9c1b184fa8c671e8429d87a4872b193c1ca8cf285eb2fcc17a405b80ba016a10ec6bf0439077637e81dc81671f4405942cd8c7e0b321b9ce9306e518be03689348c131824319462d8c1218ba0adc60902b514be304862c8a571824297415d8c1214aa077c60902b9001e0778006829b0534003461f8c3e001a311c623000d189e31380068c37186c00346198c32001a0a7c14f000d05560aa80068c431884003451d8a3a001a312c625000d195632a80068a4f149c00346538ca6001a294c529000d1486290800690031e5c0c84217804e200202dc05b042d1f6e58087da843b002c10e41dd8cf2077240fc7bb254d206e1b08864903325c409147cb9f061f2a409c767239915d61eb857490230e8494747f9930a0a423f7c8bf07d91f9e3718ad88e4f1694393436587022e820d8c3650361177e03885de853f009c14f47df919a328a080c6e902011f76015881087ef01c41fb43a78bf60e9a11bc5ed046d1f5e37490548a970e0c2a541d983b212423a7c74f1dad1efe84783ec8f77454427b47b9a2aa13da3ced12b08791e3e5fa84b88ef3449421f4777a2ba087a3b9cb4b08191dbe7c681228ecf43dc27b47239fbe0a4237dcd6d09e91be649c84f48de729cc20646cf94ea0fb235ccdb309f5187630e80068d571b043574481892213ec36284808d531f143e082fd0881035e26180d6804300848ad468180421f72082c0210209198e0108a70811f00840474607804235ea2ebc02122751756010884c8b8f008492641258042049204cc0210131164e0108d9a8b1700846674581804222f22adc0210d9d120601084808aaf00848b94553804232822a2c0211c35150601087b88a7f008497745338042469a292c0212431146e0108c628a0b00844c745038042448a1cfc021073d13ee01089ce89ef008452b44f58042246226dc02114211326010881e89730084532439d80420e72248c02114d111fe01088188883008440d443f8042288a21ec021148110ce0108606881b008451943ed8042279a1efc02113690d5601087d68547008437d422b80421bca10fc02114bd06ae01086f88323008453741338042295c21d8b530c6e18ec00381330eda2abc1518c6882672d4c0108a570c76001c31b819114da24645df8b310fee279c09183e1087a04cc2f08a5f1f061d6c1598355002a13ec0aa84f7035506460108a5714da28cc48c8a41227638a459881230322001c3fb83e1043e14c40e18cd90552) (ReplayFast.packedGroup 6 0x19561c688cb07221fcc14d81290e7a3b640b1905e8c031bf4047836103e20d6433189df0f2e23b409f843b0c021dcc29789e91f061fcc7da81d31a7e1cec1c881c30c9f0f64094460186c207c40be866313be04fc086843b176e27a42868f831f6a074c69f83910fe618043b6905b0c830d0c404460191da1cec0e1816107b2274c2ffc7111b120d7e290807283e307c41b086630bfe2edc1af45ff922607c41b089df0fee27a42a2ccad0c4113e60aa8aaf06e50bee16d8cbe83e30d842a28e8103e20d843fb89e913be32b4312862705f5118e60f810485f701cc3318361011e2a2c4e983f506b20bea0f8c36113be32b4331817d06c215143fb89e91516274c0e385ff117e04fc04784f90cc60d64047817d027e0d841fa880308c6115c88e860103e2436c082460180a209745f6864e8bff0d842a285ff0b9a277c88e808f06c240bc35b82330cc610ec46f8d3f078a01ec44e88851d0220240af834302a1057e2c7815f1a0117fe2a2836119a2244c40345578bfe33ac1e74545811e0d8409f866306b20d7c297c30513be205468388a71556274a232c63b0c4910264038c250cb90d7e3fb89e8827f0d7c04783610cc605f409f8327127d0e9e215842d0aa90d7e047817d027e198c3af8327860a2c1c40a864082fb43fc42c83ec827f102409f835f0ab605f43bb871b0cc60c9c3e683a708ca02142ab868288cb05f41af843f092204fc27b855b0e3646d45ee4327827e05f4299866302fa102409f835f0ab610fc1f6830f0eee1c6c3e98581010a1dcc2ab83271b7110260be843d092240bc3268ceb0cc605f421d808f046604fc3bb83ed06be156c248871b072221f420486670d0a1e9c0fa82f4881305f41af843f0922163c27b43a782fa04fc248877719060a421afc17d09220fb409f877709ee14cc1af83a7020a16045678df70e36061c310840c830f13d42d485a7030e30fc3428c8103da195c79a43a78cc6023c09f877702fa14cc1f68a8f074e1dcc2fc862686bf04fc0be8801092105f609f83611d8644740be8105027e1ddc693834319f105f60be808f06c204fc3bb8663151e0e9c3b989df031e189a0bec663011e08cc1b0813f021a1ddc4ef911d0ef205f438d80391cfe24bc2c787bf168634fc405879d104a021441887730096195217dc809082a2c2a0bec361127d04fe1af8361027e05f43a18e8082fb04fc1af8361202104fe1af90ff011e04fc3b9817d05f61de432c84a085f705f4082835f06c20bec4ef875513d21d940b0871b127105f609f877306be0d8487f871b011e198c3a18f53223a0e9c0be8778827f0d7c1b088ed011e43fc232871b0466198c21d83590b6e04fc3a1874d1ea61d2c88e8161038e27a449b877900a21ba400e89db101210541a2842505c6274c86588cf120904fe404808f08121de4374813e88130d7c1b083590cc643fc20a842513a60bec3b281c707e61b7a17dc35f06c21c6c88e817d8072277a09fc35f06c2023c21289d30b6e43fc232866306b205f488e813f0f3a00740e281c705f505f602883050eca02040e383f3119d04fe1af8361020a447483889de803b17d402885070a5e04fc00a801d02fa233a1afc465011e198c1ac83ed06be10243aa876505220f7c2a281c7060a1c6c68e440988121d7a2a2c849121510263a58409082a1512204c66307da0d7c1ef8b2d038e10241ac87fb08d114be08185078bea211a269c0510dd21802232c7570e36023c331893b0ed212441f6835f07be119421f86e90ebe1d2c08291b50a5e0236028808d09a617d4040850705c215fc3d1475f8e3624d2232c7690e3611943a5893488cb24ec3ab876909220fb41af866306b204148da8465196e0a42232c4910b1e0f7c59681c710121d7c38d846505c21e8a3b4c75712761c6c331835921fe0d8488e8943038e1da43bc883b0e9639fc01c483b8b1e1b644f4847f0f4e0b8468a476986c21c6c3b4874b10751da687f86631286071c3ab911d0e361da4204891e92871d5c88e8361165a3d4c4f48bcd020924fe63a89e8926f1b643fa8edb0f4240bc14987e28c83102432047578e361d543b287570e8624dc49dc4f706c2277a49bc10502c2023c3718663060a023449b90ff06c227a40408779127323b480886c7006a1fd45dc87811a7e0a342aa493786b20fb41af83df038e2bec232c415084a11948658122926b1fcc148492f8b1e1b4c21d8c4b1257191432188050f4a49f47f387b505e9143631d850c924f3ccc6a088208cab1264277413d820607145e2813d0caa06b2491c7750d821ab43e98b3f0b4e168c2d485630c8a212a17dc6c121fe17d404780510cc60d6437481011e3e027c25e801505f62dd412e401d9d1e007248fc91f05c21b047b6491f86b2023c33190ff00a21ba4467808085b731fc377830505b6020248dc6ef060a0234040491999061dda489c77522391b1636286c109f51ae609a89cc86ef0c841bb86b88bbb10f460b84f68943128463d89130cc217746c249138e361fcc8a58d84922321241df490f877a048a485cc85024502e60ad80b886d301241b48240920b00540aa83be91ef10ac1c84865971a0f7a42cc35f07bd1b2e4a084fa8d530a4426d8bbf07d9149629282908d0332bc3718305175a1a4a302d0fb095643ec2a6860923c605d410380d68ad30cec19f820d073d)) (q (ReplayFast.packedGroup 6 0xdd42378419020a1e72237c9f513f227ec3b8854488b31b3418780750fa616cc425880082b703bc22c86211b1e18ec1d78a0914a227d44ef815b0cce1f4c3058c3a84e309c440544598c42116431d862921922c9c20a803125c1116631490c9181618542648cdd04e62acc3ef8aae881711ec30643b9829e0efa15fc2bf09ed0e1e30a880b082a1ffc018412793be28241dc80f3061e049c82142bf9982136a0adc15b141109c620a80308397124429f8d2709710696724812282bb1ccc0ae4199857e2b4a077d0d701dd056e20c89f4826f28345048c171409049e03a808a81df09c420583870396039c28a833f252a17ec09384590c42337431586290992080c2e5815b094600cc26180bd034a03bc2f58199026d072e0e5838717f2145494a862108b22c9c6054459882a3fec27e41cb8396171a0edcd6f100e18ec51c41cb8816072c31084590eee17243108629020e076c28d80830dde134411b85990a56122222cd1b5195a302a0e5c6210396188422c85ab0066191c7d24459947218ec26741cba34600cc94381ca881733744078753024e1454314862b0c42132413880e702b6209487d8ebf15722fe20add0db04e60fdc3ef81e702b6057422c42718b8e203c66e875304e2020c238812709921454310840b08de13f48e28b2709fa26b44fa8e2b168e0c5c43945c78a2a171c66e483b89fa2c9a412c4fd0065171e19f82030b8d203e310875f181520060458c908b8f0cfc10485c68f5f477c1c389288f3b27d41d58caa80672c9c0198a388eef13f45938b4525311d7e31d92e08cb308ac0f082588b2f13dc23284da88df1d1413881270ffe337404a851b03b6171a232ccc10c41116655790b288af283c0488a0a84bf0154115825e88170e2417280e719ba102c237436389fa202c2eb836703950b961b192e309b509865db88fb14a507c650584cb0d0506b627b84650dfa1524403417d9a7610fa09fc40520cd04165938620820345246938a3c813f434c041408f8a421c5a010c1f10202175c0478663013e0c1409f817d020a1bbc63f80810452201c10a8020820b04143b681f10202175c403410583e204042eb84f7087a0fb427a8663035a041404c802105ca2ee4407829108b2098420a8fae835b07c4331809f15e60a4408085d709ee10f41f684f5027e05f404781ad0dc61ddc7c18cef1e660d5e1d38b428207022c1e2835710ba03f2080c1f10cc6023c0be813f013e040422b8af305220fb427a84f7020606b4371877703a63e0c6a0929f1a7e0f3c799829c8a0f14a4388446d852213d46a0863b1f06074c6598d3f0ea220f20d6c30508da1f12081caf309ee0a443b68aaf0f1632140e28103024621245be81ad195a0552236caf305220c141f68eab0a0e01bc2cb890b060a21246cb8aaf0f5e11b2283ceab1dca1ebc388445783e20fb422b8123190a11660f8812303e213dc04f866305222054082813f114e18ec5e1445783e2027c331808f060a0d6422b8d070521115e0f882db81321fca080c08f0cc6027c18281f107da04fc0be83590dde0b6c63f8cbf01022b443e281e10452138440a891b0b360a4400e90ab190a243a00ec6ef0fae196403981c70039027e0f8809f020a115c1488bcd09210236046801c813f07c422b82910922246422c84570ebe07c409f817d011e198c3748b5f0fae0a44248805107da0d643ba8c850246202420a84f708fe175c31d85f50a0e071c0808073013e1dce29092768a0f11a41f9850688b307c422c445783e213dc22b84638c4218ec22ccb3f0921115e3b984590eee198c3ce8b1703e2023c0be813f0ebe014424883ed061e0d64406862700e60bfc23185070f461dd440184571f5e1c7a231c663011e1e74313807305fe11640be813f0ebe01440f8849106b2175c23185930f461efe399877888b3198c3ce81f1011e05f43af84f706b21f5c03981c70c4e05fc22c8d470bea03c4649843c8f4707844b945078bea014462d85068f3b07c4047813f0ebe0fb418786290c4a15343b985a5199a16fc10f477d9b9a048a3bcc2731ede212430d92e88ebf07c421f84910ebe13da3b4c52710911d7e2c787750d86023c11986630876312c49588088eaf1dd436186fd01322f7236fce750b851a7672484908caf34ac11386710821089e69586af0d5a089c12d4641a05e201c34e88088c070bfc1f88273196118063f987350e6e350414e452f8efa180a1b0d02f1a7e180c403435fa05e34fc403877b02c50d0e1af871085630b344ed41f186c214bc88e8e8103e21ddc3208cf883e30d8430089e90cc60ac41a1807302c214bc88e8e810d9e07c4476843b1db6392437a90290f8d1806158834300e60d842978e8113be32b4313434386c214bc74086cf06861804082434386c214bc88e8e810d9e07c41e388ed1a56392494f880913a610541a1842d19ae1aac359839b078a19c425e8411014612a443c42b1811e0d842978e8103e20f1c09f866305fe082c1588657020a09cc468465786c214bc74086cf0c0114be0f883c7027e05f4047866306b20c1429786b70d8e1aec3bc877700a20b6c3eb8081119e1f140e3859b00e514be1b0852f020a4044300c641166d14be047836103e20d640be866313be1e5c09f810d08761bf430087770dc614bc4f4850d03a634fc94f86550ee6374c25986230fcd) (ReplayFast.packedGroup 6 0x67e178835f07da0c3c010853f09ee136c06881790f2e19143128347024625041e483ad088632ac16082891046067a1a3c74509f243241a3435f86be0d6417286251e92189c645435f85e214fc40582f102f203441af8123043e14fc034840d09ee136c27a86430c8a18943138073050e0ec420c8789195510661c881c3093616ec3788cc8879b189c03943b183720f3422242f182f21e5c03482f10cc6075422b84fd1cd2077c1d88a09141627544f58667069e37647d481d30de10ec633183b11cd2075494c82a9168e113420c87d30de20d3a22bc06905e2198c0ea80d102f212345018a09141627541878457085610b42a3c6670d76074c5de87d30a0317141e744c98c8619141c5807b10be22142cb81bb0991132e32284c999ce16f2246c0d102f2107c22bc74510121db431385fe85e303440bc879700d20d7c0ef84fd05e223d45048a0b13d6199c18b929f10161f4c321863f0c8a169c2d486f102060db466442f182f203441af8d8f00d205e43cb80d106be077c27e83b1089a4a6418b86250c4e01cc14382f0888f08740f58c1885e319143219025072221f431f8367242a0bc422381bb015910663538418889b27dc47883670cce4a7c40586430c8a0f1420787d30de22f92207c7d11f8600da1d8ca5113ea0d9c18b8667253e30447db882883bf28ac501841f06ce27bc8a78d8712822e242138fa90ace02b41c881de86bf1d1427c83fb068f0f0c31386252459034606888c4858b18ec162868f0687218c0a2c5a502890bae5158d6719590aae51581f1955627ba068c0d103e228346608a5283e303443af81f084cb28ac6608a0284371b244e040d18436294c50681790f2e4b443c78b4301a227e494c8b4705520c5c6ab80ad072248540efc1bb10fa165a068c21b02f2294c9688b43147a034413289e3061e077c150d2151395099610d806904ca28ba10dc66f0435077e3bb875503be22dc30c87ff049d09960bc80d10eaa189c3128073041e397c5b3421b82f203443aa821b25c22f5c4ea9153061e13f43e9844d063e26f210dc0d102f21d545eb813516e626f20f8cbd71411034606888c4828b16f40a28f10836b197469f84f281a34b840348c0b0c86191477980d111ea280c5068a0b0efe1aec59b915303031bc438040d180d2302c0688abd0cc6457c0ea8181101203ac35d821a8303075480886bb068503466058069157a1fc40bc879717060c848ac88050c8a190c31f877f0f1e1e240c0810d01a1060636b86430c8a0e34458807b119226c44c088e317d61cfc6284179836a201c0c081b509ee136c31d8cab0246189431390c902f213246a941b583021dd4248418182f2132403481f1001e2c0c0c082650eda06d450489d5195a1ddc4f5840f12ee0aac24641b5899205e40f882650eda116c35b8069001e198c3a58b0303020f1c17581b5195a32ac3bb914f13f623c44e9840f11260a1c15082ab0e6612343c988190566142c7cf42658e962c0c0c087130e220a848cc41f182f2132403481f111ea280c5048a0f141639640c781cb13aa06560ca8cf90cce20241a3892283e307c45c1421b8cce1ab45de8809204a1a342e2821b203237242ec41f18eea07c4740806915821db40bc866305d6064402c8a5d031e0d0c771826513f50d0e3c487870c8a20145de8f9b0dae15ca0f8c179099201a40e582eb03e22b0465641f183a607c2175c3a517050a2e71e835f0cbd09965598264805300ac0138029200e23b2132c627068507c60e582a9008a18ec7d38f110fc214020eac6fb11d9072e31386251e92354a0bcc1cb02f246d426481d503e228220eac179236a13240ea81f1896e1ddc94c41d5a36a32ac0bc84c900d224245298a2b14aa1ee4937879d05d6202460f8b1d18e619bc04e84150846158c346866313be0f1443b88831e86176438583b108f6006a0bccef3032246d40348547140628345078a0b099607c41328d8515a6259c22b81790d560e840ea828b0abd0ea64008ab084cb23d45048e53141a283c50589eb0b0e2b4c7d48ef910120ea413283cf0b8a378a400cf3519011ff64f18df713bd1fa61e785730b8a40623efc4cf14a51ece1fd88028eef23343138b2c8ea70c441e48f09179d1a8635d8a3a8d07169480c46158e362c1c342868302c21a82305c6bb13c1171e2d2918685db429417689cc8ab3199c4fd89151b7a0c5c7db85588b2f111c82e84448ab31bc43e9452b879e0e4414e82d3093630fa267cbbd02b5130e3348a9688cb1dd43f4441986ce310a1ffc5a310590ff62d28dc886872a3c1a143b984f615c21d7c5770fa50dd67338410837f07b40ad4199965a1ff41dc403f8ab61a1460c803e82b7307c69387710ab2065c0cc412781260dec7a0406980d2165a08bc4b10bf61eca077cab319b901a608b8069141220ec3104069822e056c1ba84c9141203bc3108cad164e303c3b68415141a36ac01890c9096601a208bc12708ca106431080ef02b620ec33183af13ea0f244bb86e306561ddc0f28db4818303040798116824f03bc0ad84190c42049c31d880b100e06fc093875f0c4106fe1389103082a1db41fe90c907fe367c42286e3048d006e189801a824f188423284190f2e03bc33189091e321a3c812807b110a049c187841f242a06fc237cfbf05e11196077846513bd10660ad84c91762))))) (q (q (q (ReplayFast.packedGroup 6 0x267c4ce81f3153610620abc2090176024c13881570c8636948e2902f043215841d742198176024c13881570c8a36948e289b9061e151a104c09304e227045608d4512fd02ee0498271017606fc59f81c994ba273451889e50ac226ca0dfc00f07ea072c313862500e609cc86d83c308a22eaa0dac77522d505e6740897e82af294451589ad13be15844e340bb812609c437e9103101610540708179017628c2070c00f151a436c1bd83b6817736948688751101647140bc80bb145a27644e089a725ee0d84216830f20ea0e442bb806a8127024c0df815701c2297451889b314aa27ec212836d0c861562070c09302ae06fc0ca86430c8a064402dc3cd1c9201644fb89a10eea038482d805b0de22a1c29541959c9227d20abd28f0127003c0498383037e23545cc837b151a1054246880b0c762c4c52a4093837e07540e48093108611148be83b10c8a190c0da8157108618ec007843b236a3bcc1b88194836b0d6c5184093839206fc01081d5001e0e84064820904321914321809302af008452e8a6313ca26cc334830f019a1f4c40d88e70a01024e01081bf03920e8400780c904120864321809309be06d41cb8e7f13c2278c0ab83a9114619021cbc1bf004207241d0800f0192082404984df03aa06448da8ef3032a08ac617892284571c743c884ce832b065452d421983aa00840d98a5d14c627944d9830f068203344c58b5b189e448440382970f0615ba0d9c1d50042307c4d889e3061e0d044c58c4f22420a5c0d9420994a22954529827d13be1b343c887de836b05e405d863b183e1d4439381b4839306fc01081d5039239a410480f9043219141e6822b04bf00840ea8a5d13ca206c2a3422b8042075473480f90c860ebc3ba819517d108660e4928e841302ec31d928e817728ac2d280ba83931bf40df800f019212340bcc5a5002e02ee0108a51135a277c564830f1f0e313a049c1bf001e024c0e480bb07062354421863b0c4e189403982ff0412097a05dc1bf012602ec8da83cd22c22a2c78140bb801e06fc22f809300aa189c312807305fe477420a8faf11b61962049c179001e08641c181bf00aa08ac31386250a9601cc04980ba84b327dc4f78bc713d905e60bc86fd037e096459380171ab9096651585a50f7905e60078219070606fc02a88dd02f22e641bd8397151a115411584e104b908660df800f08be123410c8efb0eea39248364219801e06fc22f86250c4e01cc5478b1705fe07f425d8055091a0e6424380a3045639a40ea802101f219142478a8b19921db410c8b4f04b1123e010855b13ee27ec4e98b3d13de27b45de902f04b503e65288a5501f227d2243c529090e122211cc2390c390e664088398891b003c3138625151e01cc13987be88bf117c0f8ca2b019207c222fc45f1c7a26cc4d68cbd1349117e4ef89e5197a275a221c63b1c7627d20dfc621037e106e0078629010d06fe0df84570886106c22cc8430c761112221c77503b5106e0078de1037e115c0ea844309be17342f68629162e337431587fb05fe2e1c0fe80a3251e434432591950c763be452889df079e15dc22c41bf801e106c1388621074233741438191096e294c52a81bf13bd09c6310800f07ea3374138863b21b632a452a4443801e05c4221445794aa27ec2128104889b452492f44438886115c226855b0742188466e87fd050e06fc5298cbd143d06fe3b88cad14a209f40df809088af07542ad8a5d14c627944d98a2114aa1d8c3c8881b0c42074c31d83cf2242389414e44438886113642184450c761882222c61113e9110e007841b825e337220cc9af1f16267a1afc35f14590ec61d889e4881f003c202905287f71ae453143cd9462357458943b193c637344e943af97da3a043558b13167e065c0c043ad832e158c0c040c7801e10ec3f880c715c20cb414b83ea86bf28bc4ec80c9225d0d763e983cf07220f142bb868b0cfa2b821adca2f1aba349a124c5a5049103e677c8fb7084a361c5458dfb105214bc07c85d1075d0b8e07c82e2864b0514733845e85cb10e4162c85b079e03f43db42bf8fa608ee18a87dd0649067e03a823a812f0a7c04b832e82f30fec53d81ff091d03464e0917f1b3a25fa034c3fb0f662c1c8f181751179005e31d85a51a7e005c2dd860d0ea23c6423a835c808b4a5415b400f81a2003c034804511ea280c50489d50b4a18ec733830f1b0e34fc3e981450ce619c422f404581a2003c03482650b4a05e402282c482f3277c20f830f20862bac40440d1801e0afc007806901a20b945018a0913d616941fd8fac81a3003c0bc80d1033e23041d08425101618ec1ad42e580d2003c0bc80d1033e2304172826515ee1694347841f19822d1c4e3822121860d3c81d86c9204a16ec3e7831b06960f3c239843886a328ac178ca510bf2277a144ccc109ed067e0cf800f00d20994976818f2139067e00780690c7619243258909145629442d28667253e0f1420787d2801f03440cf817900d20a2400782f107da008426d8123079225dc3718db503ca30f2178c06902f203440cf8289001e0bc400286e31b6a0d1e10588e885e3198c73484fd02f21e5c03488f113d627bc4fa8be506a22d0c90a841b16a60b0632186450de21322007c00f16d21b846bf852123a639041e6419f85e214fc0cf880a85131894068834702f1) (q (ReplayFast.packedGroup 6 0x277c51c8bcb14550306025805b0466000c007843b094230e436c91b51c5e03e440f806b183d012e02d80030096018465d848d12c23b1a030c74b001e1c840b8405b8006016c0308631018212dc06d8637020a0ec4360813e820b0d1c082413f80b6018425b8003068e016c03080c101b618dc01084b703aa18c48da82330006003c21d81051cd24774495858d0b1e047c3748695001e10ec38d8b2d0f42058415c8d550fc5047e72489ec820b003c3bb80910dd21fec474862518820bfc9798231120e040e22890f0812310cc3fd86250d3612d48e984830121036e06d800e8183016c03085cd004208cc001800f087613147a381d5020a03e460f88df0c8a24ac2c7865b13ae26940608c73061e212c23e874881f3098400740db908606cc064406180b617344848a530756277c18787b9100e19bc5898c79032e10ac6958933078a1bb4328405b8096000c030805b01b6079410580f880b727647408a8b00b503e6010830f001e10ec195832f02da23a4656863b05162b0206dc00300c21d2c7398db50dd210cc8e992770e221db42bd8579195a024611c85ea80c3003c262817080b703ec24689d28097277c3dc830f1212000c3a5800f205e1d8c0ca83a50c06123469590d100ea33741e28375145500e694a80d9042601c438b862d0a51000e02d810d000600e448a8a5d14aa27ec212880b0c7e19143218457146200fe18b8667084e1f4c77b85a7020500e601c80031ced00e601f80030072003c02d803b00c2237c04886cd021a0dac0254091807e016c01c800300c2003c01d88df021a34fc8178091079e036c2128b8901c302b454540db91e227bc4f68689156e07ac2e240918d9a237c025cd3f205e0e444188e49009627bc5b289ec80c304fc007403f8006065201cc6cd0006016c08680211cd200a401c803f108618ec3108060807f000c010805b021a39a43668029007200fc030c6cd0052237c8178fb707220f3c4438e4913a6047c4f7403993ea00e47db842515161734056403f8d9a008401480031cd2016c007808500720414212800f010a3ac201cc9631472191c07c400380b6003c0018a5d0072298c334803f00763ca495e8a2103ca3064518403f800600e452a805b00422794187803f146234fc12f403f93ca298c3108a5d14aa064431d830f0cd2245408688070f0638c43e985ab0b6634fc51f82e50be207b462f40398006297402d800f007200ec1c280db1e5228845188b9903ca126405f8fd1183100e60018a5d00b6123437e8a55001e00e40428017146100e651f85ab0661000e00783f500b6000c01c8e5514a200fc01d83850ab628742c787a510120b8420a8d42807f000c01c8a5b185e038452d8a511caa003c21d8233007e18840648809183e018436c806b8b1e24aa030c90d1de6248a01fccad14a100e6001805b021a003c01f803900760e1479492bd1732079405f8091143e28bc0ad8c1880730e840078021228a00e41af80fb02f100e6366802100520e842db80390c4200843fe90d100c100fe001805b001e0e3c035803b1e524af45cc81e5019202fc0488a1f007e056e3e68c1a80d7000c01083a100d6003c0ad8621019205e6366802911be40bc69f8391071a0f3c44388ab023e0ea44f1415b896e01ae3668a53075609f44ef879115a6130c0e8815a8007000c2468cbb14a1000e02d806b000605e4010400380d6016c0018179801e3fe47948a8f252a3eac049c7331091000e02d806b00060e840868cbb0c42024a0b7c1791371024e366802911be40bc69f809307220f3c1d78887023f0c3c5de85c520321f4c063857681271b3401489c100c22762001c6cd07420434007843b0fe224244e3809313be0c3c0f980610ef6000c3cf87310031024e4e3800f0076036c7948a1b145607943444061a05e1b34007843b0fe20c3c3b181f30c1e0e4456e816d110e0fac14982d300c2090c3d38ddf09ce1f6a035c00f07ea016c246806b004200ec06d80c90b4a055c55b8a1a80d712341d0800f00d603ec04980c881f718ec07d409399761882035c00f00b601ac01d80db091a286c58d80c880d740bc02d89df061e1d8c0358a390c9a0f3c246890905c615dc6f5406b93be003c042800f019224241d28807091a1d8c187902f0d9a19241fe86830b4a0d7202dc06b0126016c4e680bba51227ea02dc09300d602ec0ca8607251e1914321805a81f734fc1a18360817701ac0ca8105084a047a035c0930c0e02ec98080bb012601ac52d80e19fea2722035c06b0176003c04980fb01c1055e2d28fac81f7349c3b8841505aa2b4a070c607236a3bcc7654039938e272c60f877119022ac438e88df0c7600e42ed406b81760e840498da5001e10ec3f8839d00d6245452e8a63139a27942a9840103e603ea035c0930c0e02ec8a283a11b4a003c035835f03aa06cc322864301c2395452d89af13c2272440480cd22e210ac75d87e881c3181c0708e7f02de278c28189b9050240bc3828a970e0e37540f5855e81c308ac4e58561136101ae04980bb1b4a45140358e550a8901ae8a281050c0e00a4310842d085618ec3fe90d1195a307c1b0830f072224c44e5860f090a01aa05dc0bb04e2055c0df863b14aa32a400783f519ae03820abc09304e2072405d80930412055c4d789e113920c7c5e441578412024c3038da502ae) (ReplayFast.packedGroup 6 0x18624681a480b7000c23184f6809728ac78b8a52807b28b45e489ae8063018425040038006012c018800f007600f402d884f07f601940428091054646d408f8bdd0e361a5410788e8810b003c1c28084812301940078385088a02163128d4c80cb003c1c2840508b201047948d4d117a2e64044806f0171016e0078031080a414c001403d8096003c018803b070a101400186fd0a2a016c01e88e880b7011c31d80172425011e51585a507a500c6042803100960434001800f0876008402d804714aa27945188d3f103601943bb88e90ff6399c0e983c510ba02444e680cf09be034431f80fd1f7503460e9865d0cbe13cc02f8162819f011c00780030096021402d8a3114aa298c0108d3f0062043403288e90eee1fec0e98091139a213c61b4091922a082c3eb8e611e8e1bc48a140659a7e27ec8b08425171202b2023c09100ca0214023805b0062012c007843b11d20a1c01081d501ca034406d86c1019d036e7fa89b8819f34fc46f9071021a03bc73380db11be40bc162850b019e406475d85c481df349c60f89c1125640bc28590190de22a8a072c02103aa137c4f189cb145e399c36d80e50c7e191432191b51d9619c4110822302a10396187865d0cbe0d040c491890a1502460328085008e0014010804b021a003c21d884f012247dc4dd89ed13a6237c69f858f01b502460428047109e019402d803100960434001800f08761ddc47486250ff6168404886370c7e191432180e50ee2349c20a88950c620a8c7688695045a2514152828305be055430d8007002a13542be40e58042278c4e58a2f1c22036e1878df10cca46240b14091983e3822032c04700b6204a023c0310096000c007809100ca08cc02d800f0876011c063c8431e8e047c03591dc808f008404281d500ca003c025838f00b600c40018777019223a431386250ff6082c17f82f90c62177c0f0826f04aa011c06d89e31cce031a06dcc1f1a4e18dc20a8906818f3d1c8da8a1f1c220c3c62587a509da34ac3228d2504b5030624a85c280cb00c40258003001e02444ef830f010a28ac02d83ab121200840188a1b0db23edc4748e67050e1bac113405b804200c4025810d000602ec02d89fb14aa113421285cd1b0e1914056916080b7000c01880bb1cd20084042804b00ca00148fb805b1376274c47886db0182137c7338775044201fc4bf8ab50d6619c421688df1095030605d82a3026102ee3a5800f11d218940604065801e0e3c03280918fae23a2032c48d001e1d2c4538131023e06542c7809100ca23a410582ff03fa4a2c82640918d6e011c1288ac509dd0216018862080b7277c4bb89f4806300c402d8a551462021453185a50c76279448a8d87061e34fc5f78e310649021602d8a55006228c437e801680b732ec4ef830f006228ac484802121a240bc7db83cf078a22240ca86830b4a0c3c1d080c7033d00c601880850006295402d804b0122045c258858b260102460018a5500b6213c9804085806229540018061096d00c604880db0122012c001800f0e9602140ed80330eda201420a8713128a39cc25984b1162e00c44b18005189627b2048c00300c21164048863b000601842508807189635f2048c02100060184250804b021a242452983ab13be286c0ed830f0db217342f890d1100e03942e5864b020e12ac71880a305ca19cc1134065801e2c5c203845d011e14842b58ab904a9012e001804b14aa26cc0488a3100ca02ec4f280ef01f22dda077c00f080a055c22c40bb94aa298c69f8a31122a000c33c8925076a206c8f780a1852e033471e800f08761fc45e48e6703a6170c3e685a707220f141c688871186104445583eb03a23cd402f87410e110196048804b136628c452a80030dfa01944f2840f139a005c0df80ba80cb033403283b48123012c0018a550c4212dc02dc0610a2a4a4c31080ef0eda32b2025c0030096016c04880a101b644b407cc00f080a027446a8451077e0dec63588e881b712dc40940a1801e024420280030142032e474820f0509028665d800300b6012c6d291c5135a271c5158767205e169486885bb0b7a122c06180cb1ce6079411083a5047a2c4c69582e9085a153a048c05b009636948e28003001e001406d80a101f203ec3228643012218fc0808b8513e23bc44d489c3144e105421580cd076a3aec0cc83cf03ca1714730409181f2016c025800501b603ec32186450c6e028400191b50c6216143bb87fb0122137c068813f13c619bc0b7413f8cf2056c06683b5027e170c0f28ea682b73ce44d8413f819a2f242e186df0b4e127c817859c812318943bb87fb001e0a8c04885a1128a1a4c7d791d3175e2f6c42440fb983e06cc51740f981b6012c40940db8096016c002800f00061d2c05088e90c4a03044dd89a113a647dc3ba82210d561f345e440c18ef2149c317406583ca019473940a180b6012c00280a10c76201c07d8ac0814326b44ef8e3d1455016e00185150c42016c02591b50ffa12dc4e384d712f9016e001800f0e96016c0b884b1104e1c4c3b681db0c41016e001874b001e05c425881690c520284310862b104e418c0ae404b8006103c11980030cf2016c02580c101f2036c31d863f0c8a190c5c28a3d1352289c080842b0ee2033449283b507220e3414b886f115607e42e1867703a23dd438540f9935a))) (q (q (ReplayFast.packedGroup 6 0x2adc2d3808500c10136018840d00060a441f6821f009a13ec377830500ca0f7c0288c7f071e020456887a3045213840f290ab15de243a032c0cd1792018600182910fee0f946a0821f11ce01a2026c667112207cc35f80b50fa20c4c18a8d410fba16ea018c0030062276451a8c8513de01340308662809b000c01889d9146a28b4515804d142a0194496409183a60f3a032c003146a27647998d4111fa3e0c64289ef0da603244e092f70b7234fc2aa403180420192014cf33012200a401840918f9e0242046c00314b234fc48e914b07fe290a026c0210006019451a8a2b145a276426f8797125a000c51a89d91a823e0c47e8f33053a21fc1568835190a27bc21d80c913824bdc36a85b91dd601340e988210c8a1eb2032c0030f2e0234032890d14c229445df8d410fee08143f983e50dfa20ac29e905f1a7e074c04bc5c3019a4a7c0b14065811a025c7998065162a024435d803080cb1f3c3e886bb00c9025e001891d14b21aec626830f1a7e151a048c7cd0cda19ac6e48096811b000c4f488ed13be27843f98d3f0e761fdc0e9808d07c62082046c00313d2074c3fb89e10e761c9469f88ed0f2e182c62688210722193a042c73b0e722ef414f40698b521f742e14065977a1f4c7998d4104750186064837680b7053c6af84f88097016401ccf331a82199c4998763104100c65de8f331a8248440e18583057d00b658487e480330754096400f87e60182001c00f00062edc02d4003801e0064202802d0062032c00184f70c76012c2c94031800612e40188123007202346e68490807300c422c802d001e252400c4031800600b420684f70032027401881410746021407c4031801e101459c88bd08a22372016c003006200b4091800f15e61a72016c031003200b4007804b039606fc3fd88e90c4e0e14794820300722e62025c0190006003c202840d02ae13da018c0030b0212e404c821f003200c4248877d005a181c00784050d0a07947948339067e0dec59c8451086a049c3d940318006103400c808d006216942ea4003801e000c00c8949001e006400180310272023405c804b0c762c9c6c38d911aba23c4053404b9456294c2e389f48063003c09c881500d10066018801909ee00b402586210c760e1c282404b80322134018c019001e00c457980648063006401685050032012c01688f9001e20543aa80308097006410f802d09f6003c0258af30121012e00c83ed005a012c25c84fb043e1b44248404b80321604046840d03520fb200cc00f00062edc00c403d938e04d45294019801e000c40a80190eaa00c40168f4b0096000c00c80a1001e20543aa8031011a00b401e404b80060064050800f102a1d540188e690096023200cc003001e2edc00180190119029e31d88070f061d442d28fa71e22183469f8bef014e143c4204019805a42f4010805906a202ec37e800f08761fc431d8017000a27645168d4525ee1a14343830f0a72006205dc00f0a9232b2050c00f102a00b45818adf162d00f64bb8c47195900c66a8800e805b003c01e802d0eaa1b8c7eb8815060a02ec5ae8c94805b028401e8031001e00b406780db07422edc12480c901a203947288acf13b50346007803d176e00c4067824901420342072c6471a7e1d440a288630aad036e067803101b628e455589f081b700f401680cf017239a405085ab0c8e378c6c840d194a2294c334803d005a0f2a050c00f007a2edc09c86fd0062033c12480d101420322068ce69199a02e2067c03d011b003c40a808c807b000c01e84b90062177201ec003006210f424885d7204612342c94031801e00c440a8305005a00f43aa86e308b63f5c05d82fb019d02ee00788150eaa2eca016c02d001d00f6018800f176e003c0188815007a0c9c05d854901a228ac65688a681a3003c018803d064e02ec00788150a92229c65682f0817700c401e80bb001e1bf405081f08177003c19388b28143005c178403d806200f405080cf0eba02ec47440cf801e0c14377881516ba2c5c65f8795054e0b7463740bb806200f405086ef01760bac01880cf0c161aec71e89ae819f1694779800f0fa630bc7348729019e063c4ef40cf862a1852050c00f060a1bbc40a8b5d18c900f600780cf007a034405080c9145e357457d40a19d123bcc02c80a113be275c8088ef71a7e089a050ce8900420164018879701b6294452d89af185e45641da892516b61e0454580a081b73a24779800f006220544538ef70c290346779821f087e103404c86bd1775033e0078031102a1d14453803d801e07c42d2803d0fa630bc0d48b1b13ad00f65f68667007902ee1f6840d1c7a0f7a05cca51155627da046c8a70eba23a2030c84908d500c6018840f0062106c0018061001e00c48da8099043e13dc1c18491130610fc02188d50349018600184f7092232ec03040318172000c03291b50972026427b83ed0922003c0188631017610fc37480cf071e06b43eb8073038e0232067c00309221df4001840d07be38f424892a5020902ee00184b90eae1242018c003017201948da809909ee1244018817c8173000c248821f00ca12e405c840d0b0202641f6830f032220340c38ace8173000c03284b9000613dc60786208123483424840658006016c20684f707da12443ba8065195a02ec0d2406580061244187821f101a) (ReplayFast.packedGroup 6 0x26620e0c003106d06fe001904e8373000c17341b3800611e20d6c0030ed506a600185948343000c870419f80062a020cdc0031dcd06660019184832b000c694418f800634b20c4c0031855061e001854082fb000c2f041798006452a0b8c0032321057e00191ba82bb000c299415b800647620abc0032335055600191f08293000c6014145800648fa0a0c0030e4504fe00190ac80fb000c03e413b8006247209cc00314cd047e001847e821f000c220410780060a42082c0031425040600189e881f3000c4db40db800628d206ac00314d5034e0018a588177000c51240b78006290a058c0030c6902860018a608117000c4e8405f800627fa028c003052201445ea84b880a30fb401c804d000611b427b404d8162016c4248653022d00e6001852480231cec40b400d801a27840088a5d03220c2c52880031626298440381971b6e24340e98c071a8209b4278801b855a3f9c161889d00990046001800d14c2342c001800d14a229843cb89e1121a00a400891371476301c8ac877f190a27dc4058415016216ac29b4011800600345288a6100221adc85e830501020034528802900221adc85e8e8900a2074c4d786c90b9a243400d80390f9a1f3c34f8b5b00bb05cc1a940518bda0c140284039800600345288a6113c200a42db8c8513ee187c02d90cb185e1f4c05b800314c235040e9929f1f6e0f3c1c584f110a621c474381f90fe62c3c05580d320be043c08083be8023000c0068a610f2e27844868d4100221fcc6598c0f105614ec83c40118006003453081d313c232144fb80290b9a243400d861f00b6432c53d8c2f00224a7c7db86710ce60f3c21c80a30276022a00dc00314c206dc05d40118006003453089e1005216dc617819b000629843e981d3253e3edc1c58e87079e21c44298d4109e21fcc29d801103f22c3c05580d30b6a11f432e905f023e1ab2008c31f0cb90036001800d032201647618c2b0cce24cc00882e70552249c6c64011800600340c88c4d0cce24cc7618c2b087600446948a6b100e445c3228391071a21f444f830f12fe1f4c0af85ce8023000c0c8805918563ccc06d400d801a00a435d805900061aec333801113d2277c4ea83e7055203e2008c0030d76313433389330f2e00e452c8a1305520f3c00d80a11486041460b85ad0b5e004421c401b8d763134333893305520e4443e83cf116a0f1402e805f07ba06e422481f318ba3a6c195873f003611cc45c40a18d763134333893305520f3c42985b701420f6c0fa90b706663cf418a8eb920c1028635d8c4d0cce24cc15483cf053a238c2e686bb0cce24cc56787d1083e202412988ea8097000c91f8afb01a9003600680a10d76012a06dcd4101b502c602d890280731aec01c40a1801a1aec33383e700b210ec3cb80290b6e277c4998fb501421f4409c85cd020e3b644e982050fee0f1c030805b14f63edc1e7838b016221c4743823303ee1a1c23b85b5014613fc09dc5290c6e1872058c7d113721fbc110835308fa02c42da41398d76199c4998f8313be0f9c66889db19de08d40318023072a22c480540a193be1aec02c800d0142041c76c89d3040a1fdc1e38fad0263016c1df824f109222dc08bc5270c39041e35d866707ce277c35d80db9a7e08d2050c9df0d76199c1f38cd113b633bc5848234810318ec0504051871e31fc15e8051010208a409d408b900e440c3b680a30a521c6430e8279116d0036001843b0f2e00a42db89e914b21aec3338933189a022c2e68f8b0fa242dc08383a101b63edc1c5838d00f63a1c455887b04ce045c37e805b001a42d423b85b5015602c419688eb078e105453d83c1014609e42948127916e1872006c0030d76199c4998c4d0fa23edc1c688cb07163a1c4458857216e247439f805f0a760fac19680ab0c2e003423e905f0cba2d6408fc10f100a23aa08bc00314ce46ec2b2847d17b1036e00186bb189a199c4998a59181e34fc06d410780061aec7c587d1216e3134333893314b227fc7d4838b00f6219c43d8c03199237ec57d8b2700ef089403b40db8b62036a045c0030d7631343338933123a290c08285ad0b5e33ac04585d31921041633387d31e5e0c54001891d14860c8c58485e48203105447540fb8d7631347c1866707ce03ec011842311c206842cb40fb8d7603e6470823481df192c216880a81cb3b644b786bb0cce24cc7c188210ada236206dc0030cce1aec48e838d078a232c00d87d3216e1bb40f6844b15c9004600186670d76247418981ed11ce09ac1958ae50d0e05b400840d58006284c4ff923f0ea5029e05387c081a32efc50440cf8006284c4ff923f06220f246558e03097e026c15d882310fa11ba065c7131ae61f0c16583068177000c46340b580920472053ceab0e2102863f9871b081102762b88014810b1a3c3ac8b050be501a60b586f480c318ec677403180920a74156886b10aa070406a4029800600c42998003006234b40018031032200a45308a5113c229746db8d411db60182032c5a5033d01860018a5d14c21fcc486829d0292226c2298d3f1626237c27882c31fce01366808150805300c4026802100c20644014404d80620132030c00312c90136001819100b234a48888809222e201c33383ac80630084026800300621aa2026c00300621034026843f05220fb410f86bd18a2)) (q (ReplayFast.packedGroup 6 0x389c4048d41006a32e40e1830f253e31e42ec8583044a1ad200cc0c90102242406989df00521e5c3a1830f253e1d8c04c85a500323c6473387488133173402d8829082a02743c688b70131027602d92c10e261c442ff850704f2149c1f9809c8103173418280290dc619e4040813b0202074c05381390cde303457d8645061e3e440c087d3071a2fec35a85a7113e1b1c26640a78dfa1d0c00b805b081218dc04cc0770c3a150c86540818b9a0e84182843b0f2e02043f98b190e3634fc3fb81d308120f1c14d863700ee025c4f1866f15f600d494f81810f8e0e345fd86b502da227c363824d0b85025e3f987f70536074c69f8b191a82028c58c882b0a7a025c82f407780b6014630e85271221007621d804b00a2007403b809913b20ac408040998622321405b81790d4a036a03bc9ef00be0b344f8405193be034c026cc8513e9007621d801d009a23b408089d313c61fcc27f81ef0e56190c76c856d15f501360268c850272052457d404d80be23c410c401d860a00a4371804b003a04044e980811a7e074c213807b071621ec4338076803b00a43a186fd003a0c4464280db002e074c7d484270716219c0a48dfb151641ec0c1401d80521d0c37e86e313de374c34a8c41002e122c10585c3212203348e985270a4226841c7801c809700a402583ed00a213ec026908309b50136025802907da0144002812309ee013421e85d701322182026c12309ee013425c84f7020e0fb427a80a281331d0c403815910150146028822902460d5408784db020e31ec11686e30e86374c47f84b3014d01461aa805109ee13d40838c7b013212e4051cd4101fd012e051804b000a00a40f980eb022a078409bc137083e38ba0f0c10f03c103ae05180eb022b277c06880d281d7012c00280a303e600a408781e1022a03ac108c10517ae04e2075d2e103aa458c96180350cde1dfc57d86c70d5a03ac59b8d4119720b0c2ec41e184c61db440388090c76105430f805b1fc904ae31180728147028c1aa4103a50a23c44f889bb100e311c3a18caf025627b2051c04b000a028c4ef89b913a601343648b9a8147012c00280a302e2034c04586c9009a03f661b8138809b078402640a3887600a408180a3007a31d4014843b0206028c33c87970df6074c69f929f0722230c07e87f3196641e4607853b0e7903fe65c803501fe070a07ec0291a82074c1878d3f253e0e4407e801f1722091c20a921515f6272a07ec30f005203f434d84b30c460be46cf822f050e4b2c0e180071fca00d420a82a081fb07944a28add078e0f940e183c30a62001c0a78b34814700a408a85cd08761e5c3a1804d05b207843dd8a1b138e45dc1878153242a10ac216839b06a60bcc1c5823d06d2217c0f280fd05922e4405141e1805218ec3a18b27100e056688184150eda36241b982111b3e0fcc1df41158dc229e2081c79711e227d44dd86c91a8204d40e989f90e8632bc4f682211a7e4a7c0a983cf053a0bcc2c483690229012e025835481db1db413140ab82f2303409c404b8156043c01486e3009604044ef89d501be03b45eb8dd313c5037e9028100809700a4055810f0dc60564069810503a64094154807b10f6012c0df8bd7020604e43a180de82b300a4055810f20ca078406880ed98ea037e0ac84b30956029c3718ee5060201cc3af8622814f1b8c3a180a70fce3104557814b01be03b20f0c6e31ba60344970863b03c208e6311876483c31a5c105825082b31b8c25885ed193a1d943308e8b00e613741258158815700a437183050156277c0f089db180e1db48088743195e00ba0f0c0ab13be040418280290dc607844eb86c70102074c94f8d3f00f60e341c5887b1156219c03b83a1009a278c80882278cde2fec45c8035098214445ec87050e5a3d0a03bc10113a639a49078425199237ec37e828f00ed07ae112826883c331ec01440d783de00d414e40ab860a00a437180d7015605e4606880702721db43a18dd30f8a32bc245857f017607ac36384e88157035c069813b060a00a4371830f03c210940a4842d085608ec05d80990d8e04e40af866f117632b435787d3044e01ec1c68009015621ec4558bd9065a0a347a141e1820612c457d880902721db43a1802e8207374c57d813881af0d5412180290472026406b86fb095612cc11c8c7521960c143718c411dca028c12980070786093c1df81e1020609fa129c081168a389c3dd8a531436192c337822681af00a437180d684a3188c30f807281af2e2c0144099860a1b8c3a18dd30132310447f84b3042a432c3f3814b01ae0efc02a845104b9090e014835504771b8c53c4239990a08e447889f5043327e4623880703a6350401a8645043232e40e142398dc6374c25987e7190a0c144fa80810c4502663a1868080070264001402980520034111422d81322a22111c3ed09b62efc0834029801a00a421e84f70446087a115c2770e2108a6642810684470fb408387f3020e1ce439d84f51a820d5a014c00d0052057210cc7590a320e4207fcd3f01fe201c404864311ed01464858106805300340148051043d000e00189348413000c30241fd80061fe20fcc0030c1107de0018e468267000c09941f580064c3a0f9c00323d507c600184c683db000c37f41eb8006104a0eec00303b9074600187b08397000c8e841c98006) (ReplayFast.packedGroup 6 0x1365898b3f032e36dc6a08051163a0132052c3f11a610246603843c801b003408384f507da001424884f70c0234fc8178090814710a446c4023804625aa04ec99700f1017658c88fc809b36dc6a0802191be3b6c41e4009a53e0e44456887d079e228c1e28d2b0dda3b6c5e6802105ea1e943fb859102ce195c30980090a2500863608775205e037a00dc6e50fe500360028021001a04ec08080d301f203541bc830f0036022c1108c1d01ea03cc59f81d3063e1d2200dc00d004203e421d8233000a035408083790d82034c0ca81cb013a2cfc216842b03a624ac31f83c50cb620d444e804f009a0542006c021000a43fc006801b13be242452a87b9138e45dc4d6830f02a635041a980f30eea2b34695867108223b6c156401b801a008487f8005003623b44cf89e513722cfc0b782210c8a190c3e687cf00b9006e21d8021001a006c87f8005122a27344d9830f02a608841a980f301ea4854364839b08561d24179831f1d92197a006c233004243fc002843b001a3a0436789df133e27946038807162610b4215864307220f14418889d00d624ac02781510cb601361a6811a801b0014119843b001a24241d28a550f722c4c2158d411b6e3b6c06f400d846610ec02681d51a8200346db80518d821dd4589826d0856037a006c005004243fc6a081d5001a4a7c0e9830f014634fc53183cf014a0a743f9853b20f20142052c3e50fea0a6407b40518a62432c3f9871b0a76180c32e80730c6e053c028404d800a08cc0ea8c8513f61b043ba929f1a8236dc13680de80430084026810106ee0034045800501aa3fd409c8955061e08841a980f1242a064c36280d3027606540e9902f100e34ac56686b3079e18dc0bc8671097a10e42f580a50bea2c3c1518e20809b0084086843b000a01344ef8909074a29543dc89c722ee201c5898153085635043598edb0bb10136002804d11da3a0436789e51372301c4038b1304421914321842b078a0f3c44e8e0b04da054414e858f23f10136026801b8eea301c36287751626201c32286431a8236dc13681d500361552026c005122a2734364830f044248540a98d41085a10ac1cd8163079e073c14e402180420034119800508760134053813b032a040406980d5013a1b0458980bb061e10b421588070dd2190c2cf83cf1a56032473389230ce210e2053c43b009a0e840028021001a08cc05388ed1d021b3c4ef89e5180e201c58989db04da24ac035857f13ae134c3f987f70bea31b424586f502da170c4ec40a788760134002811f071e08cc0538909074a29543dc8b13085610546a08db701be14c4417863281bf0a743f186410f49029e21d8d4103aa04340e98d3f253e058c0e78cb30aa9013600280a7009a02be0a481ca814f00144f28e4913a501360268005190a07544fd86c10eea2c4c6a0826d1b6e0e9a04ec00501aa1b0406981c9039624ac0fb40058042001204cced9055d025e37085ed02d212c40bf85090b3607e2040c639015d01fe29e83e1105501f650089bd141a1b1c61b40778fe61fdc1ec84270dc9012e4e08135145d00e636486c7137d00a6944808a803303143f940058052012c00c80050072041c1f688ef081a041c16d81230e8613dc03b801d087a14b40758c0680ef169431d88070eda08aa00ec05b003a0fcc86585ff0a421e34093401d803a01dc17e88b6807300e400c807d13be282484189c680fb012c00c803900fa001403f81bf030d01fe04081f280730064002804b00521e5c01c807f13be034c48489f5138e1b246a0803d0e86025c8bb929f0ec6054c1cd80990722070c5a08a38812f16945e4812c80ff012c00c80390052025c0b8810101161b2407e86c903a604ec21d87970dfa1d0c00b830f044248543b18f91183a10541c883cf071a0e2c04e887d113e217c3b68ecd00fe3b0440386b302a217142718eaf0995025e0258019007210ec01486790f2e2c643fb83c7014e025c4dc84ff026a18dc31d807713c5025e3cb843b0cf2025a066c1351339029e3fb87f30536074c69f8b19000a26ec4e986c9026a3504415853d20be16ec2e187cd019a0ca44798162807310ec3cb89d901b623f451589c10d9235040e98a7d253e1d8c0a98c1d0722070c179886904821fcc82f81110379006602580190072136c09988c48073041c1f6802900720b6c18284f70dc61d0c18780df014e175c296880701d710543b6809c81bf18ec20440a78e8600741e390cb065607942a68696803b016c03b8a7b0ca622dc10a88490f1a220200cc019022a1e5c0258019003a01f40408797020a033c11980a6819f2dec05b40a7820a4094080813b0b9a06fc405830f069e0b040a14081805219e43cb87f3163234fc3fb81d3053602044ea88e1204a20741c8882b10a214f482f85bb0b8606ec24b40818fee0f1c14d8b19177e35041668a050102028c8b140818f2e1bf400b882b00b614ec29e8a7b0cba170c31b80bf019a18744d18529115101f60f689d8803b08cc06f9205019d0066025801d019200645bf807d13be034c51c87151612350494f90f50bee1f9203ec04b003200740648305087600a437186790f2e01f405582cd012e276a03ecb7f0dfa1d0c00b8081016e05e403e8b430ea20d243f640818fee10241e380358c6e01da00cc01d00960324040801914a62d1448480d313be)))) (q (q (q (ReplayFast.packedGroup 6 0x1db40c18ff90a4201cc6af8303005d04f65f4817f1011015e0028057013217c487d8ff9027a187c75f8073040a2abc4a64087800a058c3cb8001191e0634086803b030e3a2402c812d010e0aaa0c6c18d03270db44d6418d86da3ea476c88e5135e074c4524187800a323c102800501be00041ac818703fe2db419c4187800a061c5d3817d1abe42420c3c0050a4214a406c8b6a830718740ba8d9682ff190c3e541718dc234ba043c005010e153487d416f8b321e2c3e24163800a003421d8797000227d43b78c8f06da148c4fb89a10cce074c94f850d0fee03441028d3f13de096437e8143872204a2016c5a3005904860908af7028505560028e410255051e00687f7028e170a0a6c0870009048647e8120828b2c344694121824227ba0a1c11b13ea1c0c52a41218e0628c2028cc7b0286014207fc00501ce0482079cedb0159038664f8a5481bb0014371819c81af440400240bd80760012040c12d134d01de4d880811351013657b812c8003000403b81450396001403b8001009a0554460815f253101de03b800109fa22bc58990f880ef000403b86c9017a26f459889ba817b01343f9871b017101de000804d021e13f43f9929915f61c6c3b680770fee31dc0e6871281732dcc00240778002013408792990eda1fcc38d84fd15f61b8403b87f7019631da03bc0050002013446091810fe6471405c8b3100ee283205cc9eb13f2409447086e4814732b4069402981b6034c60780168003000405780050002017c0268c8f0051000600083548047091400240018046000454586a3199101961eb81c3105615d444640018b9a008c05c80bd0146035c9478649062e2a2c7c88dfb01c22b041e2800101e6019206bc005017a02e4011804d0cf21e5c64784611db21fdc3f985a507ae17042dd853d00ee20aa05ec0050172008c02680d702b247140b180ff00de01b420180dd0fe61c6c8298053017a05cc151869281bb001410391e2817b0014037849d00da4244294852701ba05348e580bd0bc617a44b481e281ff3d4c07f816e82c711148da87ab22c103fe0028f53016212bc56d80fe82b3001408f8385007647bc0a9806d0806038c0e3910f163d054e0ac8f53003d03fe0388f530a42424206bc00501ae02e40268023191e058c8e280ff02e21d0c00f806d02e62b6c848852902a505ce8e984eb096905c63b2816f803e02c207fc42701fe00f20b1c00501ae02e40268023191e1734086838502c605ae3a1801f17ed058e01e8fa901c31094070401f800a01c42909091003e2ebc56d4159800a437414a40d7800a0134011803b238a323c37084271752049c0b0815901ae00f20acc0050dc21d0c6e98695094a081c0a9c0dd029a44a405e4127800a3f0403940b9824e02e2028c005096201440b44127824e110c9474143800a15443484127800a013404c80230876323c8e2811b22ee332208dc00d063102e602680b9004504568f781118bce001205cc099238a173405c842701ff3b6406bcfa903a60f3c431887701ae37ec0c68317084a33241d9828f03d5008e006843b009a03fc01189f1020627bc5a087f302321fda081c005250a2cfc4fd8c8f020503fe00286c90d8226ec64789fa8047013401180fe82033b341cd87b481ff00344f788f1087627d43f987f71a7e0a6c07f89fb1db61f1c0b6816b0b7a0f5433287cd0b1e248a07fc00d000a074c21d8797191e26ec09a80fd82524a7c1c84023809a27d400688f108760c6400281d30132268421d806113da008c5898809101627ec3c48645191e0e444dd887d01cb01241108ecc804702644d088f10876008c4fd858f167e01ac03a8df10c8a012420b8020813300141c285f10bdd01d63ba902a804700140e9843b0f2e323c4dd804900462cac110823e80c3001425881690c3e014663a8274809b0d54030804d23f6018402680510b9a1aec02c896f00ea026405c405189fa23c44f586bb00a222443ea88e11f2a08d2030c5cd00c102e621283171b0e3e445a380b8815b00343fb81471f4d0136006843b009a02b452889f7121a2fa451684271a7e1eac0e98317199237ec3bf87f70caa1bc40b940ad809a173433386bb0df23ed41f38933015a039404c8963062e02e67db8650815b00340cf89ef13ea27dc3cb8fb50fe6074c3fb8bd5025234fc1c840758146039478c8be9062e109466480ad00ea21ca026c5cd00c2013405c90bd00b203dc94489c881ef25bc04c9289138d02e600290bd00b2067c4dd89f513ee1e5c94f88911f0634fc0e98821072222b43fb83c707c605ac0b689eb20ce26841b28bea80c304ec02f80a101a6052435d8667062e4a7c5938809168e2bec7d48cc91bf601ec1c580ad10e621ec4338b9703063c1c343404d846601345988050809b018402680df01ee1aec05c40f781ee2aac52840f780b2039206fc0050c3e021a068c00501ce188c30f854a80c3067c4f588f113ea27dc33386bb07ce24cc69f882102c21fdc10283c71abe018400283830672021c2908ab8814f003418c8a5080a3067c47889f70f2e03ea026c8f5141627ac50486bb056900361908005801a088c00680a7000a0344053800501be08cc0ea804d00a10016006800501d706fc0e540df800a003433180a705da36dc594902101a23504322902f0041029e006800506dd01460068005244d) (ReplayFast.packedGroup 6 0x34fc0e9842b02861fda06cc41f14050346002800101ba00ec07390fb04720b4205ec41f111d023e36489c680db004c07f80010076011c3cb804d821a01341324047800a043c8c080470e8601ac02d8171029203641e88aae808f00143708ba91f823fbc039814f01c6409c48b4013801a004c03680db0076011c0b18105021a0344069406d800a004c03680e70076011c0a0800101a606fc5938b43101202dc3b690fb1d7e188c30f815b15aa17fc7f787ae80db0004081803b002603da019c68f0065004e01d8797021a004c05e808f000a011c00981ab0076043c00087f7078e2fe494a83bd034619d40f382ce8027011c3cb80bd002600ec08690bd00b204b4132403387c608d2009c03b021a000485e805900da00cc0ed82c7100a427429a87f325da14342d58f5d002501b600280e721f612b41028fef03f2477c036817514f6084a081c00501ce17ec2e586230c3e128c03991df0406001c1fb40f78206034a023c04701a603dc01d8103837e2c9a023c04701ee040c01d8797021a023a081c41d0009023e026808e808f03dc3cb804681fb294431d92ec808f0434026804681ef02f4006803b020a043406982a9030e06fc4058b4310122d1c0bc80a900be06bc06d40d1837e062a05ec03b013308140008089811201ae002805b00d50226000805b16da0222047ce8900b2280c5168a15145635147ae8f830dce0aa462688210eb638a2020c0050002016c035800100b60104044c3c3049e0efc5a484370c3a069c38785290e1a06742ff406b84f629ec7f78747011d011e002803b030a08cc50188fd145a0d9c07d4041800a00047f7859b0002016c3a385210f82371c30e403b800a0e1400083ef067602fc95e804701b600ec7d38040807700140238001257a036c1c283ef067602fc7d3800500020fbc01d863d017a00e4023835500ca056a023c00500d6010400083ef257a0e1421d810d0a1a011a020c005070a00041f7803b0676010406c8d4d0a3a18f403883390952122408f8b1f1fba0714873801508ce145c26a810880d700141c2800107de0cec05f92bd087604343cb806b03063e9c47e406b800a00ec00083ef0c7a02f41c28d4d0676010406c84a906724af4086851d091212f41aa806509aa022400a82b300020d5403280390f2e19e421d806b0fee003401e8d3f03a622e432a406f937e04d450f406b8002270409a8a2f008701941aa403b800a000495e804300d6036c050808b070a0fbc01d80bb03523cc4344406b801a0014021800100de181c95e843b07422ff404c806b14ba3b6c3fb87f30dea05b449081b480d7001403780430c0e000401d92bd17fa026403581b28133051448a406b88760262034c00d00020e844868a5114ba1fcc2c787f71db601a4332404380d601bc0508005008602ec06a823301a624bc0e5406b800a0034000843b257a010c037855b040a1bf406482330366062402c87f309fe34fc3fb80c700d62c4a063c00d03a600041d080fc81331fdc3f9829b00020e8439c8499028d01be0028001257a0e1403780c70142050406d80bd0352001405d80db00020fbc0f88099011b0004032808c818f001400092bd021a1e5c21d8205006a060c57b88fc80df001400092bd070a0fbc0868043019201bc05080bb03521b4c04681f100ca026609c8f3103b901be00080c90f2e08140268035800a00041f7805b151a105401a880a80cb00141f7813080af2624002402f8d7628b200fc1b906fe0742000c001003e00bc3e481d8803f000400f8da5003e00bc000818d0ede0264037843b00ae01940ac40af831206840c7863f059a07da04cc06f005e067c00f8001031a015c6c3805d027a181c07b830a80df007c0008da5005e01bc04c9197084a040a037c06f005e06240cf8b89034101be002800106b243ec2a6813e80cb0db4286401f800a00bc000801f03260d64043803f00ca4a3c31d820d015e03443f981530e3601bc03681730d3502be0178001003e064c01f8065046610ec0888115018e27ea032c0050dd241a201fc36d03a1007e002802f0086007c8cb842500c9007e002802f007e034400f81ad1ea5007e002802f008600fc19b843b015e0484068928f0c6e083434d91d30336007c1dd861d2316480a0cdc02f0e2203468f7819a807f00142e6802f00863d1c086819f031210944058b270c861914068818f00b2202401f830a833b17f4002418d86d6022a0c1c12d02d7046c51540d781160e0407c402f805e13f406b83630001035e2e6879702d6035c0c1418786ce041206bc00125c60d6406b41838002077c1b3800106da27ac47a8a0b1412202c69f8643007d05ae000838900be4b8a0b1c10506fa022a0a4c7110e26032c2908527194a443202fc2ef000900be000802f00be021e1b680f880bf0014017805f000205241b5808b191e0284086813b01a6074c593880b0c7e1914068803f01b500be017835480cb000494289f113da202c1a28cf2805f10ec00080871b4a043402b850d005d015e1b589c6805f001404380011b4a00ec1ac805700ba058c76c802f0cf21e5c7d48d870c8605ac3f980650e563c3a032c7f300ca1fda0bfcbf7000905ae00280011b4a0d640b5402f800a021c0008da5007600e40b18059005e03dc528402f800a021c0008da5007600e402c81ab02c6361c31b8205027a)) (q (ReplayFast.packedGroup 6 0x4406d80a101a6005c0464011801200440758009002200040688013023e072c20a817901ee347c2358469009a1d82008c021001200440af800901450086004801102be00845c1810480430024008815f0142037c6e2808a8023004400480130042034c31d81f48043002400f808b0442004c06b843b00221e5c05080f902764a7c648839b01de329c1e28391113a21f476680d3009218ec10e84cd0dda102a00fc01f06a9004601f8000801702140e14009840a1bf401580210012002c0c7400980aa0084009802b03a2002465381a0801300ac010843b0012004c02c85cd03a203bc78c929f07220e34437889f0022272452e830b044201d4760815101da331a008c38d113e0f3c3338c830fe60f9c4e682f30022088464883690fee13340b385b108f6184a010c0130056002402c80210fb2017a010c02b001200cc0c780590dfa1fdc00987f3053610ec0e8818915da0614063902f1072008418f8a86806700ac004801300661f6402c805f8372004c0e88189006b06ec820902503d100ce00087f30c3e1c6c3118073014a09cc049402b8dfa00ac01980350026002c4d38ca7144d00d601a8098806700ac37e805f00b2018c3f987f70536002c50180331459018e04c805f80021bf4015843b00ca002c47e816a805700ac02ac00900021fcc3fb871b078e3fa40d19295024100fe30f805b02220f0c139812a805700ac1aa403181a2052421883b880570024000805908760e8403287f30fee1c6c05387390226058401580131b4a00b400083a10fe6029c39c8113023626b405a8a1a805b046c4e3402b83f201c42a1854d1fe605b2005c5a500020e8401f87f70b760f8c1f0802b1f4e1fcc29e8063061a22ac4338ed308ea0272004c205001201a400581a1031e48a42d1805900020e843f987f720fa044c14d8b2115f21e140168ee100bd002e018800900d2016437e823300021e5c05680890026016400083a100aa09247d387f7010223841f085bb0fe6030c29e82171056018c186800b11323e24455886700f2158c04f4069806201a402c87f3002607448549021083e062447086450c8620240dd805f0f361992034c5cd0dfa00c400482330f2e01a402c80ad0b4a1fdc3f9829b025a00fc7d38e4d11c2030c29e882b063a0ab455b8f890cf6124c0eb889d0aba1ac2056c013134e280c05e8a2c813f144c059406980020224018c2050002002401880c9087600fc01a80ae807f00fc3f94031840a00c43f9404f885e09e40bc403180020024064843b006200fe2d2800107421fdc2dd829b005600ee29e80ac8063000437e8009019210ec1198013074201940e8803f00b203840188aed11be320c3fb8735205e0f140348113106a013c08e403181c22bb406387f6801300243f9401f829a1d1c0184009803e1cbc48687370f2e08cc1858b13083e10b450580df21a232b4004401f803e00ec04f8a5c817b0dfc07d409f922a004c11988a101f6046c52a403b836e1c6c01d8355002600c41c4403b80760d5202ac0131346329c502403b80b206dc00f871b006208cc01d80fb1982294201dc11b141100c60008095002603440268305021605340c3809f1e36129c28f84890462095c268884900aa062c6bf825c803f06dc11980130062297406f801f122a03ec50740318002025412840138076004c01880ea80bf297439d882080bb1b0426c40458c3e188c09880bb00e500c61aa805d002600ec018805f0b9a1ee405e821b111e34fc5a3804480bb00c401d92e30026017c2e690210fee1fcc14d80e700ba271c5048a55074a107c1c9405d8076004c3fb80010742017469f8643008a39644de8a0f04da0c7c5ce813681cf004c01d80a994620364589403180622db40c6405f8062004c0c180ff033e0a8c31187f30e3604fa018c0310026173401d818f031242a469f81d3008b04341b3841f101202a40d740318076004c00080e700be3df43f9854d0e36055c0888045026100360068030800b09d4002409f813e00120d4c5690009067e104800483372f9c002419391820012054c00d0151063631e8004831720fc0024187876e0012094c00d0251061600684fe8217042c0024183866e00120bccfab000905ce81380048233003408c416d94ee00120b1cd4d0009056637b800482a7323c0024149840200120a2c74f0009050e19e800482832a4c00240838106001209fc979000904be0978004827b3ad40024137801a1f1a04ac095000904d663580048263477c00241218a36001208acc7d0009044e00686f482233fbc00241099a0a0012081c8dd000903a6074800481cf039c00240f7951a0012076c00d03f5038e19f800481bb0fe400240d187de0012060c335000902ee1078004816f0834002404d87060012023c3850009004e0268013008e0014069802901fe082405d8c9b016d011e000801301ba00ec026808b008e02ec36e80c1021e06fc0ad88090eda0522036c10f00b63c6c0a482b7116e1c3c30e404d800a01b4009803b0f2e043c0268209026e03b40ed404d80760132060c0050e861d941fc814f01c6409c7a0406d86aa003401d801301ba4b8c2e6806d0cf21e5c086810f01a203dc5a388090eda040c6b39153168a36840898d1b11c21fcc154901f103a20ac05480c082071d0c0a440f781b2107c0068001074228244de81350fe6) (ReplayFast.packedGroup 6 0x2435b8013000202fc1bd85c3117a39ba00bc00100121adc0a2874300b601ac5d481711e36043c7f28073060e032c0ce889709c9005600c800b032602dc00880090d6e2b2c3fb83c701c6059434c40118016006400a80090002042410d803900ba005c21d83a1002200943fb87f305361c6c0b8801b0076393200dc00101a2006c003c17301c6001c05d891680370004068801306f6006c45e81028037002435b80bf0182019a00ac00900160004084803900ba034435b804f028a0b643a18ba9027a05c403981590062052c00a80f7089e05ba00cc00b0012006400d801d1e8e128402e401d8032006c00580090d6e004c000802b0fb200e44478a79011e471400e80450c7630b403b401d81d2008a00dc00b00121adc00980010282037407481a88033002c00486b70002042401c8a7906a9002e00c82050016002474481910d6e043c02086bb01f9002e00582050031002e21d80090032002c01780010742006c3508c230fee1fcc29e811880370064005800100120644017843b00ca16942e08e4d0fe619fc053401980121aec050400b8016006400486bb257d006600580091d1242f40c883550002025400c827b03360b5c01e81a2803317b400486b700020064088807302ea35d412783bf094610dc0d3819c803317b4256859b0b9608dc041400b80123a2485e81910d6e0004097810b029a007c0c3859b010608dc0558009032242f400f82048013004c00580f9027600240008087003206540fb81cb037e10b4084808b04420c7c4bf839b07d21aca00cc013001603e400c80db010e04ec0048001003a04140df902517ae2d4c00d8809168e0f141e781390eda25540c983731d26022c86192150faa0c7c3e7831b006e03c41a587eb08e22d8200ec00b00320024000810902b600a4021401980160064075801900160024009800100560e7c0ad80010056022c110801312aa0b64657813d03fa079402b81428033002c00c81950146002c00480010212056c000861f008a17240aa4019801600240008109011608840cc80010212022c11080d10026255416c8caf027a00840fe400b8016002400b80130711005e000801302123692006c00d002e28ba006c0850031002e004800b001a47743d484150002004c068810902f203dc3b0811f240100360068354802f1fdc3f9807f1c99003600b800b001a408431d8a5516de408431d8a08801b005c005800900020e8421d8109001a00742d287f70fe6170414d80f30065007651888fd15824344589902f085a012a006c0090002042421d80170016004c2db80510546471408d8141005a0e9452a89ad143605848158edb0019005e2e6800b0012000400e90210c6e00d40268ca9002d0136290874d0ee63fcc30e8517000d00d600989b3122a283c8528035204a006c414401d801600742db800900021bf400983a10876042402782d9116e04f40be91c50fe61fdc38d829b009a3b6c089814702c2122c2438073000e148430e404d94aa34fc063401d809a0074054404d800200240098109238a00745188ac1145640bc46f8d3f00970f144e08013134e29f44bf8d2b0d6619c44198410803b0004004801300c2187c0228f2b02a9005e08883bf077a053c916400b86aa007400b80090096002a00dc01300a9002e2e687970012004c005804d11c2471402984210035014e00991c500a64b4481280351052015604d81b1078e02fc0d4405380261e62026c8f5141a454c3378bfb126610b40c0400b801219e42d287f70fe6170414d803311c2393429e800b1055012e009800100921fdc1e388d7035101263a18f1b0326016c03688b70c3a00f62a18110803b0d5400e8017159601240098001001200ac02980970079012600b800900020184015803d80fa302c00991c5006a26c461b899c805702dc37180b902ee1d940748130803b00243a18193002e004c000801d238a00ac4d389c1204a0e7c53e80d9022a2f941cd880911c2407c3ea876d01e203d41b983c5079e00dc14e84710a620674058402b8012005c087908104c5007600487430326005c3cb8013000226f44d18a03195e00fc0158a00802f01240048001021200f400980170f2e10ec0248033238a00743f987f703a634fc00486e1000210ec3cb83a117524a7c093839102c203140944049802e000421d8797008600ce00991c500020e842d287f7025a1fcc7268a870a7a044a00bc355087600240008109002e012c00980530f2e00cc04b806f05ee004c8e2811a80670024000810900c201bc17b801d80120004084806f00220004004810908760e840e9929f1a7e0e4403d838d10fa21ec45580e5139636841134017802600248e2801d002e0d54000843b02d6019200bc35500121d0c6578013238a0004084843b0f2e01940168017143600ae110929f01de0124080402183ca015c071401d802626b400bc743000210ec08d801d06a9004600980cd13610026004801701d61e5c004801101b6004c07c8017020a034c0e08b4d05520dfc050813b0cce31340678391071a0f3c2e6887d113e008404584470b8a2a1c6e481c320c224f2010c105046606fc2cb40178012008400b813902be002405086670022036c09d80d31266416c6068afb0c8a0602010c0090142199c00880db027603540fb819503961ab40cb8563030233e200bc6fd0012))) (q (q (ReplayFast.packedGroup 4 0x132005c001034a0022002c009000213dc3ba8091000e00040ae84b118f6187c2f6816909f600146ba82211ea61202004c00700021242001c0010005001e000800709b60a2400540078012001c000843b001a002a008c111077e053c1bd813500e5002e1aa80010016004c008804911890046000801309b6048c00880010026136c091800b03261b2a009c0070002004c03282da80270004001800102462a2c000800b0e86054c27d876d0e2214840008123084a0494432804702fd002e000800b09b613dc66080010016136c009853f002a00fc0994015800221b2009c001000e002c26d8b310245004600088748017002c21d8001000e0024006c11b09ed002e00084f700160004006805b00ca03dc686843c801b0814003400b8002048c00084f7084a3ea40e988090f120e440008007043e3e0c00080070012087c76c896f0385002600084f4800f041c000c00b0012000400386c10d920354045810903260842003c00b0012001c02e80b700321bcc7a387f70fe60f1c38d80e302ca16fa003c0110032002c33c80090f2e005401c821b111e001c2d280130b7a1fdc01383e30019004e00486b7002600040a28743175205c40888073073e0562003c0110012005400c80390016005c0008009043600e400587f70fe60f1c38d8171000e) (ReplayFast.packedGroup 2 0xa8c0a2800d0016013c08f88b706120134058817b02ea045c007400d8c460502002c0090002001c0ae81090349000e00480010eea13dc6568001001213dc3ba800301220024000800702ba00143ba800d0026013c45b804d016205d400887690c39004e000871e801b0004003815d008e002c0278163116e)) (q (ReplayFast.packedGroup 1 0x11940048001000610fc0028cbd09ed00160008009000610fc36180050972240400380010012001425c815d02121df2002c3550002001c002815d0006) (ReplayFast.packedGroup 0 0x10012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464817 : (runProg 6 (evenMask 217) (s2464817,get4 s2464817 0) p2464817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h51 h58 h61 h63 h64 h110 h112 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u46 := (R u110 Z2329 110)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2464817 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u110 Z3204 110),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,Z4090,Z875,Z875⟩,Z1518,(R Z2270 u112 112)⟩,⟨⟨(R u71 Z303 71),Z3547,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1054 u69 69),(R Z1661 u161 161),Z2560⟩,⟨⟨Z504,Z3919,Z504,Z504⟩,Z1202,Z1847,Z2712⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3997,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1395,Z2014,(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3317,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4109,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u63 Z1543 63),(R u110 Z2361 110)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3661,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1091 70),Z1720,(R u51 Z2600 51)⟩,⟨⟨Z555,Z3940,Z555,Z555⟩,Z1269,Z1886,Z2756⟩,⟨⟨(R u71 Z723 71),Z4018,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R Z2063 u112 112),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3378,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z976 u148 148),Z4129,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1601,Z2389⟩,⟨⟨Z424,Z3757,Z424,Z424⟩,(R u7 Z1126 7),(R u51 Z1749 51),(R u51 Z2652 51)⟩,⟨⟨Z580,Z3958,Z580,Z580⟩,(R Z1321 u122 122),(R u70 Z1938 70),Z2779⟩,⟨⟨Z763,Z4037,Z763,Z763⟩,(R Z1478 u125 125),(R (R (R Z2142 u46 46) u58 58) u170 170),Z2906⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3441,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z4151,Z1004,Z1004⟩,Z1631,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨Z457,Z3901,Z457,Z457⟩,Z1163,Z1800,Z2685⟩,⟨⟨Z633,Z3976,Z633,Z633⟩,(R u27 Z1379 27),(R u7 Z1974 7),Z2797⟩,⟨⟨(R u65 Z830 65),Z4056,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1496,(R u123 Z2204 123),(R u123 Z3086 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,(R Z4094 u112 112),Z882,Z882⟩,Z1523,Z2276⟩,⟨⟨(R u71 Z311 71),Z3599,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1060 6),(R (R Z1687 u105 105) u113 113),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z525 u91 91),(R Z3923 u112 112),(R Z525 u91 91),(R Z525 u91 91)⟩,Z1212,Z1851,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u7 Z694 7),Z4001,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1415,Z2022,(R u63 (R u51 Z2824 51) 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3321,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z925,Z4114,Z925,Z925⟩,(R u63 Z1550 63),(R u110 Z2372 110)⟩,⟨⟨(R u1 Z376 1),Z3668,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1099 70),Z1725,(R u51 Z2610 51)⟩,⟨⟨Z561,Z3944,Z561,Z561⟩,Z1286,Z1895,Z2760⟩,⟨⟨(R u71 Z730 71),Z4022,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1439,(R u57 Z2074 57),Z2887⟩⟩,⟨⟨⟨Z161,Z3385,Z161,Z161⟩,⟨Z988,Z4135,Z988,Z988⟩,(R (R Z1613 u64 64) u160 160),(R u63 Z2396 63)⟩,⟨⟨Z433,Z3816,Z433,Z433⟩,(R Z1132 u151 151),(R u51 Z1760 51),(R u51 Z2656 51)⟩,⟨⟨Z609,Z3962,Z609,Z609⟩,(R u27 Z1334 27),(R u110 (R u70 Z1946 70) 110),Z2783⟩,⟨⟨(R Z787 u112 112),Z4041,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1482,(R u110 Z2161 110),Z2910⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3469,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1027 u5 5),Z4162,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1636,(R u57 Z2493 57)⟩,⟨⟨Z466,Z3905,Z466,Z466⟩,Z1176,(R (R Z1820 u44 44) u164 164),Z2689⟩,⟨⟨(R u6 Z644 6),Z3983,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1383 27),(R u71 Z1988 71),Z2803⟩,⟨⟨Z847,Z4061,Z847,Z847⟩,Z1502,(R u123 Z2216 123),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3301,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,Z4099,Z892,Z892⟩,Z1531,(R (R (R Z2300 u46 46) u61 61) u173 173)⟩,⟨⟨Z315,Z3632,Z315,Z315⟩,(R u6 Z1069 6),Z1698,Z2583⟩,⟨⟨Z532,Z3929,Z532,Z532⟩,(R u57 Z1223 57),(R Z1874 u5 5),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z701 7),Z4007,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1419,Z2033,(R (R Z2854 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3351,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z950 u91 91) u115 115),Z4119,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1563,(R (R u110 Z2378 110) u112 112)⟩,⟨⟨(R u1 Z383 1),Z3696,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1105,Z1733,(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨Z567,Z3948,Z567,Z567⟩,(R (R Z1294 u58 58) u154 154),Z1905,Z2765⟩,⟨⟨Z745,Z4027,Z745,Z745⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2081 57),Z2896⟩⟩,⟨⟨⟨Z187,Z3412,Z187,Z187⟩,⟨Z993,(R Z4140 u112 112),Z993,Z993⟩,Z1620,Z2404⟩,⟨⟨Z442,Z3866,Z442,Z442⟩,(R u71 Z1146 71),Z1774,Z2660⟩,⟨⟨Z618,Z3966,Z618,Z618⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u110 (R u70 Z1951 70) 110),Z2787⟩,⟨⟨(R u1 Z798 1),Z4046,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,Z2183,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3489,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1037,Z1640,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z474,Z3911,Z474,Z474⟩,Z1186,Z1828,Z2693⟩,⟨⟨(R u70 Z664 70),Z3989,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1387,(R u71 Z1997 71),(R u63 Z2808 63)⟩,⟨⟨Z858,Z4080,Z858,Z858⟩,Z1509,Z2253,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3311 u112 112) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z4104,Z898,Z898⟩,(R u63 Z1538 63),(R u110 Z2306 110)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3641,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1076 6),Z1707,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3933,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 (R u27 Z1231 27) 57),Z1880,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z714 71),Z4011,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1423 u91 91),Z2043,Z2860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3372,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z957,(R Z4124 u112 112),Z957,Z957⟩,(R (R Z1586 u91 91) u127 127),Z2383⟩,⟨⟨(R u65 Z399 65),Z3703,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1118 7),Z1744,(R u51 Z2648 51)⟩,⟨⟨Z576,Z3954,Z576,Z576⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1918 6),Z2770⟩,⟨⟨Z755,Z4032,Z755,Z755⟩,Z1462,Z2126,Z2902⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3422,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1000,(R Z4145 u112 112),Z1000,Z1000⟩,Z1626,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z450,Z3897,Z450,Z450⟩,(R u71 Z1153 71),(R Z1796 u115 115),Z2664⟩,⟨⟨(R Z627 u69 69),Z3972,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1375,(R u7 Z1967 7),Z2792⟩,⟨⟨(R u1 Z811 1),Z4052,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1491,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3052⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3522,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1045,(R u1 Z1650 1),Z2541⟩,⟨⟨(R u27 Z490 27),Z3915,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1191,Z1838,(R Z2697 u115 115)⟩,⟨⟨(R u70 Z673 70),Z3993,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1391,(R u71 Z2003 71),(R u51 Z2813 51)⟩,⟨⟨Z868,Z4085,Z868,Z868⟩,Z1513,Z2263,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3206 u122 122) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z876,Z4091,Z876,Z876⟩,Z1519,(R Z2271 u112 112)⟩,⟨⟨(R u71 Z308 71),Z3548,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1055 u69 69),(R u65 Z1670 65),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z507,Z3920,Z507,Z507⟩,Z1204,Z1848,Z2713⟩,⟨⟨Z686,Z3998,Z686,Z686⟩,Z1412,Z2016,(R u63 Z2820 63)⟩⟩,⟨⟨⟨Z35,Z3318,Z35,Z35⟩,⟨(R u51 Z911 51),Z4110,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u63 Z1544 63),(R u110 Z2362 110)⟩,⟨⟨Z368,Z3663,Z368,Z368⟩,(R u70 Z1093 70),Z1721,(R u51 Z2601 51)⟩,⟨⟨Z557,Z3941,Z557,Z557⟩,Z1275,Z1889,Z2757⟩,⟨⟨(R u71 Z726 71),Z4019,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1430,(R u57 Z2067 57),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3380,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z977 u148 148),Z4130,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1609 u64 64) u160 160),(R u63 Z2390 63)⟩,⟨⟨Z425,Z3810,Z425,Z425⟩,(R u7 Z1127 7),Z1751,(R u51 Z2653 51)⟩,⟨⟨Z596,Z3959,Z596,Z596⟩,(R u27 Z1327 27),(R u110 (R u70 Z1940 70) 110),Z2780⟩,⟨⟨Z768,Z4038,Z768,Z768⟩,(R (R Z1479 u89 89) u125 125),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2907⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3443,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1005,Z4158,Z1005,Z1005⟩,Z1633,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z459,Z3902,Z459,Z459⟩,Z1168,Z1803,Z2686⟩,⟨⟨(R u6 Z635 6),Z3980,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1380 27),(R u7 Z1976 7),Z2800⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4058,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1497,(R u123 Z2206 123),(R u123 Z3087 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,Z4095,Z884,Z884⟩,Z1525,Z2289⟩,⟨⟨(R u71 Z312 71),Z3602,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1063 6),Z1693,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z526 u91 91),(R Z3924 u112 112),(R Z526 u91 91),(R Z526 u91 91)⟩,Z1213,Z1852,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u7 Z695 7),Z4002,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1416,Z2023,Z2835⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3323,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z947 u115 115),(R Z4115 u112 112),(R Z947 u115 115),(R Z947 u115 115)⟩,(R u63 (R u27 Z1552 27) 63),(R u110 Z2374 110)⟩,⟨⟨(R u1 Z377 1),Z3670,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1100 70),Z1727,(R u51 Z2613 51)⟩,⟨⟨Z564,Z3945,Z564,Z564⟩,(R (R Z1291 u58 58) u154 154),(R Z1900 u69 69),Z2761⟩,⟨⟨(R u71 Z732 71),Z4023,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1440,(R u57 Z2076 57),Z2890⟩⟩,⟨⟨⟨Z162,Z3386,Z162,Z162⟩,⟨Z989,Z4136,Z989,Z989⟩,Z1614,(R u63 Z2398 63)⟩,⟨⟨Z434,Z3817,Z434,Z434⟩,(R u71 Z1139 71),(R u51 Z1763 51),(R u51 Z2657 51)⟩,⟨⟨Z612,(R Z3963 u112 112),Z612,Z612⟩,(R u27 Z1336 27),(R u70 Z1947 70),Z2784⟩,⟨⟨(R Z789 u112 112),Z4043,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1483,(R (R Z2167 u105 105) u122 122),Z2911⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3470,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1032,Z4163,Z1032,Z1032⟩,Z1637,(R u57 Z2496 57)⟩,⟨⟨Z468,Z3906,Z468,Z468⟩,Z1178,(R (R Z1823 u44 44) u164 164),Z2690⟩,⟨⟨(R u6 Z647 6),Z3984,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1384 27),(R u71 Z1991 71),Z2805⟩,⟨⟨Z849,Z4077,Z849,Z849⟩,Z1505,(R Z2218 u105 105),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3303,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z4100,Z894,Z894⟩,Z1533,(R (R (R Z2301 u46 46) u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3633,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1071 6),Z1701,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z533,Z3930,Z533,Z533⟩,(R u57 Z1225 57),(R Z1875 u5 5),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z703 7),Z4008,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1420,Z2034,(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3352,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z4120,Z951,Z951⟩,(R (R Z1582 u91 91) u127 127),(R (R u110 Z2379 110) u112 112)⟩,⟨⟨(R u1 Z385 1),Z3697,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1110,Z1736,(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨Z569,Z3951,Z569,Z569⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1909 6),Z2766⟩,⟨⟨Z746,Z4028,Z746,Z746⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2083 57),Z2898⟩⟩,⟨⟨⟨Z188,Z3413,Z188,Z188⟩,⟨Z995,(R Z4142 u112 112),Z995,Z995⟩,Z1621,Z2419⟩,⟨⟨Z443,Z3868,Z443,Z443⟩,(R u71 Z1148 71),Z1777,Z2661⟩,⟨⟨Z619,Z3969,Z619,Z619⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),Z1958,Z2788⟩,⟨⟨(R u1 Z802 1),Z4049,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,Z2185,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3491,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1039,(R u1 Z1644 1),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u27 Z477 27),Z3912,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1187,Z1829,(R Z2694 u115 115)⟩,⟨⟨(R u70 Z667 70),Z3990,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1388,(R u71 Z1999 71),Z2809⟩,⟨⟨Z860,Z4081,Z860,Z860⟩,Z1510,Z2257,(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3313 u112 112) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z900 27),(R Z4105 u112 112),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1539 27),(R u110 Z2311 110)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3644,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1077 6),Z1710,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3934,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 (R u27 Z1232 27) 57),Z1881,Z2753⟩,⟨⟨(R u71 Z717 71),Z4012,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1424 u91 91),Z2049,Z2862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3373,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z972 u148 148),Z4125,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1587,(R u63 Z2385 63)⟩,⟨⟨(R u65 Z405 65),Z3706,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1120 7),Z1745,(R u51 Z2649 51)⟩,⟨⟨Z577,Z3955,Z577,Z577⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1921 6),Z2771⟩,⟨⟨Z758,Z4034,Z758,Z758⟩,Z1468,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z2903⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3424,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1001,Z4148,Z1001,Z1001⟩,Z1627,Z2444⟩,⟨⟨Z451,Z3898,Z451,Z451⟩,(R u71 Z1155 71),(R Z1797 u115 115),Z2665⟩,⟨⟨(R Z628 u69 69),Z3973,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1376 27),(R u7 Z1968 7),Z2793⟩,⟨⟨(R Z814 u145 145),Z4053,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1492,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3524,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1048,(R u1 Z1653 1),Z2547⟩,⟨⟨(R u27 Z493 27),Z3916,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1194,Z1839,(R Z2698 u115 115)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3994,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1392,(R u71 Z2004 71),(R u63 Z2814 63)⟩,⟨⟨Z870,Z4086,Z870,Z870⟩,Z1514,Z2264,(R u110 Z3198 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u63 Z3231 63),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z878,Z4092,Z878,Z878⟩,Z1520,(R Z2272 u112 112)⟩,⟨⟨(R u71 Z309 71),Z3550,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1056 u69 69),(R u65 Z1673 65),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z513,Z3921,Z513,Z513⟩,Z1207,Z1849,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u7 Z688 7),(R Z3999 u112 112),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1413,Z2017,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3319,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4111,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u63 (R u27 Z1547 27) 63),(R u110 Z2363 110)⟩,⟨⟨(R u1 Z370 1),Z3665,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1095 70),Z1722,(R u51 Z2606 51)⟩,⟨⟨Z558,Z3942,Z558,Z558⟩,Z1277,Z1890,Z2758⟩,⟨⟨(R u71 Z727 71),Z4020,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1431,(R u57 Z2070 57),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3382,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,(R Z4132 u112 112),Z978,Z978⟩,(R (R Z1610 u64 64) u160 160),(R u63 Z2392 63)⟩,⟨⟨Z428,Z3811,Z428,Z428⟩,(R u7 Z1129 7),(R u51 Z1752 51),(R u51 Z2654 51)⟩,⟨⟨(R Z601 u5 5),Z3960,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1328 27),(R u70 Z1941 70),Z2781⟩,⟨⟨Z771,Z4039,Z771,Z771⟩,(R (R Z1480 u89 89) u125 125),(R u110 Z2154 110),Z2908⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3445,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1022,Z4159,Z1022,Z1022⟩,Z1634,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z460,Z3903,Z460,Z460⟩,Z1170,Z1806,Z2687⟩,⟨⟨(R u6 Z638 6),Z3981,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1381 27),(R u7 Z1977 7),Z2801⟩,⟨⟨Z845,Z4059,Z845,Z845⟩,Z1499,(R u123 Z2213 123),(R u123 Z3088 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z886,Z4097,Z886,Z886⟩,Z1526,(R (R (R Z2297 u46 46) u61 61) u173 173)⟩,⟨⟨(R u71 Z313 71),Z3603,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1065 6),Z1695,Z2579⟩,⟨⟨Z527,Z3925,Z527,Z527⟩,Z1214,Z1860,Z2736⟩,⟨⟨(R u7 Z697 7),Z4005,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1417,Z2025,Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3327,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z948 u91 91) u115 115),Z4116,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u63 (R u27 Z1553 27) 63),(R (R u110 Z2376 110) u112 112)⟩,⟨⟨(R u1 Z379 1),Z3689,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1102 70),Z1730,(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨Z565,Z3946,Z565,Z565⟩,(R (R Z1292 u58 58) u154 154),(R Z1901 u69 69),Z2762⟩,⟨⟨Z735,(R Z4024 u112 112),Z735,Z735⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2078 57),Z2892⟩⟩,⟨⟨⟨Z163,Z3388,Z163,Z163⟩,⟨Z990,Z4137,Z990,Z990⟩,Z1617,(R u63 Z2399 63)⟩,⟨⟨Z437,Z3823,Z437,Z437⟩,(R u71 Z1142 71),Z1768,Z2658⟩,⟨⟨Z613,(R Z3964 u112 112),Z613,Z613⟩,(R u27 Z1339 27),(R u110 (R u70 Z1949 70) 110),Z2785⟩,⟨⟨Z792,Z4044,Z792,Z792⟩,Z1484,Z2170,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3472,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1034,Z4165,Z1034,Z1034⟩,Z1638,(R u57 Z2497 57)⟩,⟨⟨Z469,Z3907,Z469,Z469⟩,Z1181,(R (R Z1824 u44 44) u164 164),Z2691⟩,⟨⟨(R u6 Z650 6),Z3987,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1385 27),(R u71 Z1993 71),Z2806⟩,⟨⟨Z854,Z4078,Z854,Z854⟩,Z1506,Z2251,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3305,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,Z4102,Z895,Z895⟩,Z1534,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3635,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1073 6),Z1704,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z538,Z3931,Z538,Z538⟩,(R u57 Z1226 57),(R Z1876 u5 5),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z704 7),Z4009,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1421,Z2038,(R (R Z2858 u115 115) u127 127)⟩⟩,⟨⟨⟨Z88,Z3353,Z88,Z88⟩,⟨Z952,Z4121,Z952,Z952⟩,(R (R Z1583 u91 91) u127 127),(R (R u110 Z2381 110) u112 112)⟩,⟨⟨(R Z391 u137 137),Z3699,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1113 7),Z1741,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨Z574,Z3952,Z574,Z574⟩,Z1309,(R u6 Z1912 6),Z2767⟩,⟨⟨Z749,Z4029,Z749,Z749⟩,Z1456,Z2086,Z2900⟩⟩,⟨⟨⟨Z189,Z3415,Z189,Z189⟩,⟨Z998,(R Z4143 u112 112),Z998,Z998⟩,Z1622,Z2421⟩,⟨⟨Z446,Z3895,Z446,Z446⟩,(R u71 Z1150 71),Z1783,Z2662⟩,⟨⟨Z622,Z3970,Z622,Z622⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u7 Z1962 7),Z2790⟩,⟨⟨(R u1 Z804 1),Z4050,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,Z2188,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3495,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1041,(R u1 Z1647 1),(R u57 Z2505 57)⟩,⟨⟨(R u27 Z480 27),Z3913,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1189,Z1836,(R Z2695 u115 115)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3991,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1389,(R u71 Z2000 71),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨Z863,(R Z4082 u112 112),Z863,Z863⟩,Z1511,Z2258,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3314 u112 112) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u51 Z902 51),Z4106,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u27 Z1540 27),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3645,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1086 70),Z1715,(R Z2593 u122 122)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3935,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1234 57),Z1883,Z2754⟩,⟨⟨(R u71 Z720 71),Z4015,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1425 u91 91),(R Z2059 u112 112),Z2869⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3375,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z973 u148 148),Z4127,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1595,Z2387⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3754,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1122 7),Z1746,(R u51 Z2650 51)⟩,⟨⟨Z578,Z3956,Z578,Z578⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1924 6),Z2776⟩,⟨⟨Z760,Z4035,Z760,Z760⟩,(R (R Z1476 u89 89) u125 125),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z2904⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3425,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,Z4149,Z1002,Z1002⟩,Z1628,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z453,Z3899,Z453,Z453⟩,(R u71 Z1156 71),(R Z1798 u115 115),Z2667⟩,⟨⟨(R Z630 u69 69),Z3974,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u27 Z1377 27),(R u7 Z1971 7),Z2794⟩,⟨⟨(R u65 Z821 65),Z4054,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1493,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3545,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1051 u69 69),(R u1 Z1655 1),Z2551⟩,⟨⟨Z496,Z3917,Z496,Z496⟩,Z1198,Z1841,Z2700⟩,⟨⟨(R u70 Z676 70),Z3995,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1393,Z2005,(R u63 Z2815 63)⟩,⟨⟨Z872,Z4087,Z872,Z872⟩,Z1516,Z2265,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z880,Z4093,Z880,Z880⟩,Z1522,(R Z2275 u112 112)⟩,⟨⟨(R u71 Z310 71),Z3598,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1057,(R u65 Z1679 65),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z521 u91 91),Z3922,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1210,Z1850,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u7 Z691 7),(R Z4000 u112 112),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1414,Z2019,(R u63 (R u51 Z2823 51) 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3320,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4113,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R u63 Z1549 63),(R u110 Z2365 110)⟩,⟨⟨(R u1 Z373 1),Z3666,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1097 70),Z1724,(R u51 Z2607 51)⟩,⟨⟨Z560,Z3943,Z560,Z560⟩,Z1283,Z1892,Z2759⟩,⟨⟨(R u71 Z729 71),Z4021,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1434,(R u57 Z2072 57),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨Z141,Z3384,Z141,Z141⟩,⟨Z981,Z4133,Z981,Z981⟩,(R (R Z1612 u64 64) u160 160),(R u63 Z2394 63)⟩,⟨⟨Z431,Z3813,Z431,Z431⟩,(R u7 Z1130 7),(R u51 Z1754 51),(R u51 Z2655 51)⟩,⟨⟨(R Z602 u5 5),Z3961,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1333 27),(R u70 Z1944 70),Z2782⟩,⟨⟨Z777,(R Z4040 u112 112),Z777,Z777⟩,Z1481,(R u110 Z2156 110),Z2909⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3446,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1025 u5 5),Z4160,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1635,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z463,Z3904,Z463,Z463⟩,Z1174,Z1812,Z2688⟩,⟨⟨(R u6 Z641 6),Z3982,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1382 27),(R u7 Z1978 7),Z2802⟩,⟨⟨Z846,Z4060,Z846,Z846⟩,Z1500,(R u123 Z2215 123),Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z889,Z4098,Z889,Z889⟩,Z1528,(R (R (R Z2299 u46 46) u61 61) u173 173)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3613,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1067 6),Z1696,Z2580⟩,⟨⟨Z528,Z3926,Z528,Z528⟩,(R u57 (R u27 Z1220 27) 57),Z1869,Z2742⟩,⟨⟨(R u7 Z700 7),Z4006,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1418,Z2028,(R (R Z2853 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3328,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z949 u91 91) u115 115),Z4118,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1562,(R (R u110 Z2377 110) u112 112)⟩,⟨⟨(R u1 Z382 1),Z3690,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1103 70),Z1731,(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨Z566,Z3947,Z566,Z566⟩,(R (R Z1293 u58 58) u154 154),(R Z1902 u69 69),Z2764⟩,⟨⟨Z739,Z4025,Z739,Z739⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2080 57),Z2893⟩⟩,⟨⟨⟨Z164,Z3390,Z164,Z164⟩,⟨Z992,Z4138,Z992,Z992⟩,Z1618,(R u63 Z2401 63)⟩,⟨⟨Z440,Z3854,Z440,Z440⟩,(R u71 Z1144 71),Z1773,Z2659⟩,⟨⟨Z616,Z3965,Z616,Z616⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u70 Z1950 70),Z2786⟩,⟨⟨(R u1 Z795 1),Z4045,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1485,Z2181,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3488,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1035,Z1639,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z472,Z3908,Z472,Z472⟩,Z1184,(R (R Z1825 u44 44) u164 164),Z2692⟩,⟨⟨(R u70 Z661 70),Z3988,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1386,(R u71 Z1994 71),(R u51 Z2807 51)⟩,⟨⟨Z856,Z4079,Z856,Z856⟩,Z1508,Z2252,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3308,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,Z4103,Z896,Z896⟩,(R u27 Z1535 27),(R u110 Z2304 110)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3639,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1074 6),Z1705,(R Z2590 u113 113)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3932,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 (R u27 Z1229 27) 57),Z1879,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z706 7),Z4010,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1422 u91 91),Z2040,Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3359,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z953,Z4123,Z953,Z953⟩,(R (R Z1585 u91 91) u127 127),Z2382⟩,⟨⟨(R u65 Z396 65),Z3701,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1116 7),Z1742,Z2647⟩,⟨⟨Z575,Z3953,Z575,Z575⟩,Z1312,(R u6 Z1915 6),Z2768⟩,⟨⟨Z752,Z4030,Z752,Z752⟩,Z1457,Z2117,Z2901⟩⟩,⟨⟨⟨Z190,Z3417,Z190,Z190⟩,⟨Z999,(R Z4144 u112 112),Z999,Z999⟩,Z1623,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z448,Z3896,Z448,Z448⟩,(R u71 Z1152 71),(R Z1795 u115 115),Z2663⟩,⟨⟨Z625,Z3971,Z625,Z625⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u7 Z1965 7),Z2791⟩,⟨⟨(R u1 Z806 1),Z4051,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R u123 (R (R Z3050 u91 91) u115 115) 123) u127 127)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3519,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1043,(R u1 Z1649 1),(R u57 Z2506 57)⟩,⟨⟨(R u27 Z484 27),Z3914,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1190,Z1837,(R Z2696 u115 115)⟩,⟨⟨(R u70 Z670 70),Z3992,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,(R u71 Z2002 71),(R u51 Z2812 51)⟩,⟨⟨Z866,Z4083,Z866,Z866⟩,Z1512,Z2259,(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3315 u112 112) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u51 Z905 51),Z4108,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u63 (R u27 Z1541 27) 63),(R u110 Z2360 110)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3651,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1089 70),Z1716,(R u51 Z2598 51)⟩,⟨⟨Z554,Z3936,Z554,Z554⟩,(R u57 Z1235 57),Z1884,Z2755⟩,⟨⟨(R u71 Z721 71),Z4016,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1426 u91 91),(R Z2061 u112 112),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3376,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z975 u148 148),Z4128,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1599,(R u63 Z2388 63)⟩,⟨⟨Z421,Z3756,Z421,Z421⟩,(R u7 Z1124 7),Z1748,(R u51 Z2651 51)⟩,⟨⟨Z579,Z3957,Z579,Z579⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1935 70),Z2777⟩,⟨⟨Z761,Z4036,Z761,Z761⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2905⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3427,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,Z4150,Z1003,Z1003⟩,Z1629,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z454,Z3900,Z454,Z454⟩,Z1158,Z1799,Z2684⟩,⟨⟨(R Z631 u69 69),Z3975,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1378 27),(R u7 Z1973 7),Z2796⟩,⟨⟨(R u65 Z824 65),(R Z4055 u112 112),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1494,(R (R Z2196 u59 59) u171 171),(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3546,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1053 u69 69),(R u1 Z1656 1),Z2553⟩,⟨⟨Z501,Z3918,Z501,Z501⟩,Z1200,Z1846,Z2706⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3996,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1394,Z2011,(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨Z873,Z4088,Z873,Z873⟩,Z1517,Z2269,(R u110 Z3200 110)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464817 ok2464817)
