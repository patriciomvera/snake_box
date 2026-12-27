import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2446800 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 130857454665904) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 3441023) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685107357) (lf 122059885166742)) (node (node (lf 647185) (lf 3449251) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 16912449543) (lf 58827831894059) (lf 58827831894059)) (lf 15235326147) (lf 1826911)) (node (node (lf 7822230220957683957892) (lf 3309867) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702701) (lf 116560715481146) (lf 11879702701) (lf 11879702701)) (lf 7969930299079227113608) (lf 15369789603)) (node (node (lf 10537361557) (lf 3490133) (lf 10537361557) (lf 10537361557)) (lf 1515577) (lf 16040714443) (lf 1071986469458690218))) (node (node (node (lf 873787397950718084) (lf 136904835801273) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 12080021509) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705583) (lf 136903762026649)) (node (node (lf 1187857) (lf 3244303) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 14630469649) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926090784102505085681668) (lf 140202833862863)) (node (node (lf 10330320810210796666888) (lf 3359035) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1482931) (lf 119860995244116) (lf 1482931) (lf 1482931)) (lf 120410416455883) (lf 128108474425509)) (node (node (lf 6375596059) (lf 3457381) (lf 6375596059) (lf 6375596059)) (lf 16711622809) (lf 123709085556937) (lf 15906726117))) (node (node (node (lf 1237127) (lf 16980345020) (lf 1237127) (lf 1237127)) (node (lf 11745435815) (lf 16643981317) (lf 11745435815) (lf 11745435815)) (lf 140200551866527) (lf 122610379350171)) (node (node (lf 5570224147) (lf 3162395) (lf 5570224147) (lf 5570224147)) (node (lf 11879686309) (lf 102264782405656) (lf 11879686309) (lf 11879686309)) (lf 8412670172895966150788) (lf 1585320401457250336)) (node (node (lf 7969822190145161576584) (lf 3162439) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538930286629) (lf 138553498501216) (lf 33538930286629) (lf 33538930286629)) (lf 7315529805) (lf 196819963920422)) (node (node (lf 53328528793629) (lf 3309933) (lf 53328528793629) (lf 53328528793629)) (lf 34638576115755) (lf 1794259) (lf 9298226494919463764140))) (node (node (node (lf 368669) (lf 140203706269886) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 12482723847) (lf 128105521160359) (lf 128105521160359)) (lf 104466222547104) (lf 121510733455565)) (node (node (lf 46732801155093) (lf 3195173) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 125355600674856) (lf 7449468967) (lf 7449468967)) (lf 44535120437257) (lf 1013431976714764448)) (node (node (lf 102815008776339) (lf 3342667) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571348) (lf 5436465223) (lf 61030211084331)) (node (node (lf 2885984291) (lf 3449251) (lf 2885984291) (lf 2885984291)) (lf 855787295844221082) (lf 121510330671253) (lf 140203773485231)))) (node (node (node (node (lf 548883) (lf 679987) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 57349) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 14564368537)) (node (node (lf 647199) (lf 3383707) (lf 647199) (lf 647199)) (node (lf 10994736881380318609451) (lf 10200743953) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 15235375299) (lf 69825498701903)) (node (node (lf 10268893331) (lf 3244337) (lf 10268893331) (lf 10268893331)) (node (lf 1450159) (lf 128655343566906) (lf 1450159) (lf 1450159)) (lf 8560262142083443753096) (lf 1876069)) (node (node (lf 12684894365) (lf 3440987) (lf 12684894365) (lf 12684894365)) (lf 66524279021593) (lf 8781650092566125297862) (lf 1071985919098699946))) (node (node (node (lf 303109) (lf 136904768684216) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 13422362629) (lf 125906229502117) (lf 125906229502117)) (lf 12819325103) (lf 136903761928345)) (node (node (lf 663569) (lf 3195157) (lf 663569) (lf 663569)) (node (lf 3020251173) (lf 15301640209) (lf 3020251173) (lf 3020251173)) (lf 117111478853827) (lf 14967070879)) (node (node (lf 10330428900450345582600) (lf 3178813) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1532083) (lf 136353669906516) (lf 1532083) (lf 1532083)) (lf 129207314784459) (lf 130307766132901)) (node (node (lf 10805829787) (lf 3408231) (lf 10805829787) (lf 10805829787)) (lf 101716973658265) (lf 8265082710607389065360) (lf 139104127639781))) (node (node (node (lf 40134926082057) (lf 2089087) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 17046683653) (lf 22542605918217) (lf 22542605918217)) (lf 12819341489) (lf 122610245066907)) (node (node (lf 14161191059) (lf 3490077) (lf 14161191059) (lf 14161191059)) (node (lf 15906218149) (lf 123155503644696) (lf 15906218149) (lf 15906218149)) (lf 5302198343) (lf 1585337444088807456)) (node (node (lf 32437539397651) (lf 3342663) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363464596172608782356) (lf 138553766936676) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 13758980293) (lf 15638241449)) (node (node (lf 10625756950164884652048) (lf 3309935) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 11584834534455804051482) (lf 14698569875) (lf 7449960495))) (node (node (node (lf 1286289) (lf 70927023808609) (lf 1286289) (lf 1286289)) (node (lf 128104984289445) (lf 14227767303) (lf 128104984289445) (lf 128104984289445)) (lf 4765294659) (lf 139103053766813)) (node (node (lf 83418980840616371454885892) (lf 3211559) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819243183) (lf 139649252048936) (lf 12819243183) (lf 12819243183)) (lf 1477220814650114056) (lf 1859683)) (node (node (lf 837756402579759250) (lf 3211601) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819308723) (lf 6375989323) (lf 61030076801099)) (node (node (lf 3422871587) (lf 3187075) (lf 3422871587) (lf 3422871587)) (lf 1548349) (lf 972894631594852500) (lf 16040960177)))) (node (node (node (node (lf 1335429) (lf 1728691) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 139269) (lf 55528894341157) (lf 55528894341157)) (lf 12685058205) (lf 16711885001)) (node (node (lf 1695889) (lf 3178765) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 12080021521) (lf 102815948431523) (lf 102815948431523)) (lf 55530236715075) (lf 12913153249393756454942)) (node (node (lf 1253527) (lf 3391797) (lf 1253527) (lf 1253527)) (node (lf 1450153) (lf 116561655005256) (lf 1450153) (lf 1450153)) (lf 50033081278531) (lf 59930162274341)) (node (node (lf 14832607389) (lf 3375457) (lf 14832607389) (lf 14832607389)) (lf 12416622761) (lf 12396576851988690042896) (lf 59930565189677))) (node (node (node (lf 1351813) (lf 70926889492541) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 14630469637) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1564831) (lf 52232909905947)) (node (node (lf 1712273) (lf 3211543) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 16643981329) (lf 4094009381) (lf 4094009381)) (lf 125908377182403) (lf 17114587295)) (node (node (lf 119307817394327) (lf 3309887) (lf 119307817394327) (lf 119307817394327)) (node (lf 12550824083) (lf 125358956118106) (lf 12550824083) (lf 12550824083)) (lf 129207314768067) (lf 1062977070778040484)) (node (node (lf 10671579287) (lf 3539303) (lf 10671579287) (lf 10671579287)) (lf 16711622825) (lf 5704933395) (lf 139104127639725))) (node (node (node (lf 110512261243017) (lf 1720445434923434078) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724719606218145828) (lf 1105937) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12819243169) (lf 999920078253867162)) (node (node (lf 7748434236364146507923) (lf 3244321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 138548666662936) (lf 3288719403) (lf 3288719403)) (lf 13490512067) (lf 123710025179345)) (node (node (lf 10404224882845128286226) (lf 3457353) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447603) (lf 139653681234026) (lf 103916265447603) (lf 103916265447603)) (lf 14832771277) (lf 16712016073)) (node (node (lf 15100813471) (lf 3424627) (lf 15100813471) (lf 15100813471)) (lf 105016045559987) (lf 186922681647124) (lf 8523735087))) (node (node (node (lf 1417349) (lf 3195139) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123428) (lf 15033171975) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 139103322218701)) (node (node (lf 117108525670547) (lf 3424553) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452267) (lf 119858847760436) (lf 16040452267) (lf 16040452267)) (lf 119311039013063) (lf 6778806307)) (node (node (lf 2214830107) (lf 3195219) (lf 2214830107) (lf 2214830107)) (lf 12819259543) (lf 7449862223) (lf 13355929156955920744490)) (node (node (lf 11476967587) (lf 3416479) (lf 11476967587) (lf 11476967587)) (lf 68723570860077) (lf 14967054535) (lf 15906709713)))) (node (node (node (node (lf 1597575) (lf 206716776947768) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 10200743941) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 136904298930389)) (node (node (lf 1433759) (lf 3293453) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 13422362641) (lf 129204361715875) (lf 129204361715875)) (lf 46734412161093) (lf 123710025195679)) (node (node (lf 1302679) (lf 3522869) (lf 1302679) (lf 1302679)) (node (lf 3557187603) (lf 128656283091016) (lf 3557187603) (lf 3557187603)) (lf 12175328513094859710530) (lf 13134568224772871192612)) (node (node (lf 4228128799) (lf 3514795) (lf 4228128799) (lf 4228128799)) (lf 1515673) (lf 14027448525) (lf 68726792429613))) (node (node (node (lf 188423) (lf 208915598770236) (lf 188423) (lf 188423)) (node (lf 3154452519) (lf 15301640197) (lf 3154452519) (lf 3154452519)) (lf 12819325103) (lf 1558295504352788506)) (node (node (lf 3422724115) (lf 3424537) (lf 3422724115) (lf 3422724115)) (node (lf 11879686315) (lf 17046683665) (lf 11879686315) (lf 11879686315)) (lf 125908377247941) (lf 53332689952801)) (node (node (lf 6789122479188201341064) (lf 3391811) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339638579221) (lf 139652607492186) (lf 31339638579221) (lf 31339638579221)) (lf 5436448843) (lf 196819964149830)) (node (node (lf 14966579351) (lf 3457387) (lf 14966579351) (lf 14966579351)) (lf 34638710399027) (lf 1745107) (lf 16980484301))) (node (node (node (lf 237585) (lf 140203773386943) (lf 237585) (lf 237585)) (node (lf 10920724719606218129416) (lf 11274616839) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 12416589985) (lf 123709890978005)) (node (node (lf 46731190509587) (lf 3424547) (lf 46731190509587) (lf 46731190509587)) (node (lf 3154468903) (lf 109962437656616) (lf 3154468903) (lf 3154468903)) (lf 1646665) (lf 123709890896033)) (node (node (lf 120407194837147) (lf 3195211) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447573) (lf 15906611405) (lf 1117020815994978472)) (node (node (lf 15100813465) (lf 3252619) (lf 15100813465) (lf 15100813465)) (lf 105015911276715) (lf 121510330785989) (lf 16040943791))) (node (node (node (lf 1679533) (lf 3293443) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034107016) (lf 15704342535) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 97322144410151951708749891) (lf 8265136760400524181660)) (node (node (lf 117110136316053) (lf 3162411) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715651750) (lf 136351522422836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107132035269) (lf 7181459523)) (node (node (lf 4093911069) (lf 3375445) (lf 4093911069) (lf 4093911069)) (lf 104465954128022) (lf 14966989007) (lf 131407411962059)) (node (node (lf 12013854883) (lf 3539325) (lf 12013854883) (lf 12013854883)) (lf 11658617006051033448476) (lf 122060287918278) (lf 130857723298000))))) (node (node (node (node (node (lf 548869) (lf 129757943038128) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 3473791) (lf 1351717) (lf 1351717)) (lf 16980091067) (lf 15101272277)) (node (node (lf 253959) (lf 3482023) (lf 253959) (lf 253959)) (node (lf 58827831861283) (lf 16912539772) (lf 58827831861283) (lf 58827831861283)) (lf 13624729795) (lf 53332690034767)) (node (node (lf 7822230220957885309060) (lf 3522861) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702701) (lf 119859250413626) (lf 11879702701) (lf 11879702701)) (lf 8560226109437932765320) (lf 15772442819)) (node (node (lf 12684861595) (lf 3539285) (lf 12684861595) (lf 12684861595)) (lf 31339638497305) (lf 14966972615) (lf 8781713157805590528170))) (node (node (node (lf 1089541) (lf 16712007896) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 12080685108) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705567) (lf 136904298930377)) (node (node (lf 139273) (lf 3260687) (lf 139273) (lf 139273)) (node (lf 1053944579064430763) (lf 14630920282) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97926681079912863791333380) (lf 140202833862815)) (node (node (lf 10330428900450345598996) (lf 3391803) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550840499) (lf 123159530176596) (lf 12550840499) (lf 12550840499)) (lf 129206509478091) (lf 130307497681093)) (node (node (lf 4228112407) (lf 3506533) (lf 4228112407) (lf 4228112407)) (lf 12416622761) (lf 14027432137) (lf 16980484331))) (node (node (node (lf 1368199) (lf 139104060407996) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 16644087928) (lf 11745419427) (lf 11745419427)) (lf 17114325167) (lf 121510733439131)) (node (node (lf 5570256915) (lf 3195163) (lf 5570256915) (lf 5570256915)) (node (lf 12685025453) (lf 109961363914776) (lf 12685025453) (lf 12685025453)) (lf 8412670172896167501956) (lf 1585337444088922144)) (node (node (lf 7969822190145161560200) (lf 3211591) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339638464533) (lf 139653010145376) (lf 31339638464533) (lf 31339638464533)) (lf 7315497029) (lf 1612349146315407398)) (node (node (lf 53328528793625) (lf 3342701) (lf 53328528793625) (lf 53328528793625)) (lf 34638576115739) (lf 1728707) (lf 1957999))) (node (node (node (lf 630813) (lf 140203706269886) (lf 630813) (lf 630813)) (node (lf 128104447402121) (lf 12483354682) (lf 128104447402121) (lf 128104447402121)) (lf 104465954111648) (lf 139103053766869)) (node (node (lf 46732801187861) (lf 3227941) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 128654135607336) (lf 7449600047) (lf 7449600047)) (lf 1477224663142154308) (lf 1013431976714698912)) (node (node (lf 120407194820755) (lf 3457357) (lf 120407194820755) (lf 120407194820755)) (lf 828761849185206420) (lf 6376005711) (lf 59930565173323)) (node (node (lf 3422855203) (lf 3473785) (lf 3422855203) (lf 3422855203)) (lf 855787295844155546) (lf 990910679573217476) (lf 1144045712696787118)))) (node (node (node (node (lf 548899) (lf 203416228479026) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 1105925) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 15101272265)) (node (node (lf 9961593105864873607174) (lf 3178761) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 96218878664867) (lf 10201735192) (lf 96218878664867) (lf 96218878664867)) (lf 8338874188302428700867) (lf 69825498701855)) (node (node (lf 10268893331) (lf 3309873) (lf 10268893331) (lf 10268893331)) (node (lf 11879686313) (lf 136351925076026) (lf 11879686313) (lf 11879686313)) (lf 1663051) (lf 59930162520133)) (node (node (lf 14832378013) (lf 3490139) (lf 14832378013) (lf 14832378013)) (lf 1405154423310975000) (lf 1712209) (lf 1941613))) (node (node (node (lf 565253) (lf 136904768684216) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 13422862408) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819325087) (lf 9150593986187708924056)) (node (node (lf 1187977) (lf 3227925) (lf 1187977) (lf 1187977)) (node (lf 7315234859) (lf 15302008932) (lf 7315234859) (lf 7315234859)) (lf 125907571876035) (lf 140202699612367)) (node (node (lf 88520954929301) (lf 3277117) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466531) (lf 138552693194836) (lf 1466531) (lf 1466531)) (lf 120410416439491) (lf 128108474179749)) (node (node (lf 10805829783) (lf 3424615) (lf 10805829783) (lf 10805829783)) (lf 136901614280873) (lf 1728595) (lf 130307900350669))) (node (node (node (lf 79790579942186610048679940) (lf 70927023726655) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 17046741118) (lf 31338833174537) (lf 31338833174537)) (lf 12819341473) (lf 122610245001371)) (node (node (lf 10403111059) (lf 3522845) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 125354526933016) (lf 15906349229) (lf 15906349229)) (lf 5302181955) (lf 123710025212121)) (node (node (lf 50031738724379) (lf 3375433) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363446580124630417428) (lf 139653278580836) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832738507) (lf 136904835899593)) (node (node (lf 10805829789) (lf 3482023) (lf 10805829789) (lf 10805829789)) (lf 11584834534455803985946) (lf 1744981) (lf 69826438324303))) (node (node (node (lf 1417361) (lf 70926889590881) (lf 1417361) (lf 1417361)) (node (lf 128105521160357) (lf 14228185172) (lf 128105521160357) (lf 128105521160357)) (lf 5033730115) (lf 123709890928845)) (node (node (lf 86321931657363) (lf 3227943) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 102266661453876) (lf 16040468655) (lf 16040468655)) (lf 1477224663142154248) (lf 827491)) (node (node (lf 981871590655615122) (lf 3244369) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416606359) (lf 7449731147) (lf 61030076801067)) (node (node (lf 6644097059) (lf 3219847) (lf 6644097059) (lf 6644097059)) (lf 33539064504365) (lf 990909030104334484) (lf 16040927441)))) (node (node (node (node (lf 1597573) (lf 15168323762) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 1187845) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16980091061) (lf 14564270233)) (node (node (lf 1302663) (lf 3195149) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 12080783412) (lf 129204227498147) (lf 129204227498147)) (lf 46734412128323) (lf 15101321435)) (node (node (lf 10671546515) (lf 3424565) (lf 10671546515) (lf 10671546515)) (node (lf 1466419) (lf 119860189937736) (lf 1466419) (lf 1466419)) (lf 58829979639883) (lf 1603340847750594628)) (node (node (lf 1302559) (lf 3408225) (lf 1302559) (lf 1302559)) (lf 12416622745) (lf 12396644407632502292496) (lf 68726792478797))) (node (node (node (lf 1613957) (lf 208915800236140) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 14630821978) (lf 1368103) (lf 1368103)) (lf 2089151) (lf 1558297154224275530)) (node (node (lf 1204243) (lf 3227927) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 16644186232) (lf 7315234853) (lf 7315234853)) (lf 117111747322053) (lf 9371954918371161129118)) (node (node (lf 119309428007063) (lf 3350935) (lf 119309428007063) (lf 119309428007063)) (node (lf 1482805) (lf 128657491050586) (lf 1482805) (lf 1482805)) (lf 981897982156300482) (lf 1044961022799544484)) (node (node (lf 12819095707) (lf 3359083) (lf 12819095707) (lf 12819095707)) (lf 16711622809) (lf 6107586627) (lf 16980484325))) (node (node (node (lf 6198790635083801870468) (lf 1720445434923434046) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920688686960707141640) (lf 1187975) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12685090993) (lf 999920078253801626)) (node (node (lf 1220629) (lf 3277089) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 139648178307096) (lf 3288719399) (lf 3288719399)) (lf 13893181639) (lf 123710025113761)) (node (node (lf 10404368998033204142098) (lf 3490121) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103915996995733) (lf 138555109113976) (lf 103915996995733) (lf 103915996995733)) (lf 15906513101) (lf 16712016041)) (node (node (lf 10805813401) (lf 3473779) (lf 10805813401) (lf 10805813401)) (lf 105016045559979) (lf 1531270608053633044) (lf 13503584176538449985582))) (node (node (node (lf 1679493) (lf 3219847) (lf 1679493) (lf 1679493)) (node (lf 8560081976655523119240) (lf 15033491552) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570617411) (lf 139103322218653)) (node (node (lf 117110136283283) (lf 3457321) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226791) (lf 123157382692916) (lf 12819226791) (lf 12819226791)) (lf 114912455614601) (lf 876643)) (node (node (lf 1946378261) (lf 3227987) (lf 1946378261) (lf 1946378261)) (lf 12013854871) (lf 100949364644900102929465414) (lf 13355938164155175485482)) (node (node (lf 12013838499) (lf 3441021) (lf 12013838499) (lf 12013838499)) (lf 68723570860061) (lf 14967054487) (lf 15906709681)))) (node (node (node (node (lf 1335443) (lf 206716776947768) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 10201636888) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 123709622493337)) (node (node (lf 1695903) (lf 3326221) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 13422960712) (lf 129205167055019) (lf 129205167055019)) (lf 55530505183301) (lf 15101321423)) (node (node (lf 1253401) (lf 3178809) (lf 1253401) (lf 1253401)) (node (lf 3959840803) (lf 136352864600136) (lf 3959840803) (lf 3959840803)) (lf 12175328519692063703115) (lf 1603340847750348836)) (node (node (lf 6375612447) (lf 3375461) (lf 6375612447) (lf 6375612447)) (lf 2039993) (lf 123709085573321) (lf 13429788191944845590572))) (node (node (node (lf 319495) (lf 139104127525053) (lf 319495) (lf 319495)) (node (lf 10846892702916925472774) (lf 15301910628) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12819325087) (lf 12765570287405265141786)) (node (node (lf 5570207763) (lf 3473689) (lf 5570207763) (lf 5570207763)) (node (lf 11611234469) (lf 17046839422) (lf 11611234469) (lf 11611234469)) (lf 7822338331541218279556) (lf 70925010329633)) (node (node (lf 7969714099905612644488) (lf 3195205) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661834789) (lf 125359358771296) (lf 33538661834789) (lf 33538661834789)) (lf 5167996997) (lf 196819964149798)) (node (node (lf 14966841503) (lf 3178861) (lf 14966841503) (lf 14966841503)) (lf 34638710399019) (lf 14698586323) (lf 16980484269))) (node (node (node (lf 368657) (lf 17114710238) (lf 368657) (lf 368657)) (node (lf 97318121824421) (lf 11275395112) (lf 97318121824421) (lf 97318121824421)) (lf 855787295642878112) (lf 123709890977997)) (node (node (lf 46732801122323) (lf 3457315) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243499) (lf 116559507521576) (lf 4228243499) (lf 4228243499)) (lf 44535120453701) (lf 123709622460577)) (node (node (lf 102814874558611) (lf 3244363) (lf 102814874558611) (lf 102814874558611)) (lf 103915996881045) (lf 8707854109071898132676) (lf 1925227)) (node (node (lf 8264866511433774596240) (lf 3375481) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911276699) (lf 121510599237829) (lf 17114718415))) (node (node (node (lf 918828892453732484) (lf 3326211) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1400875) (lf 15704580202) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 9298167940976811278492)) (node (node (lf 117110136348821) (lf 3195179) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 138550545711156) (lf 1450033) (lf 1450033)) (lf 128107668906181) (lf 7181459491)) (node (node (lf 4093878293) (lf 3391829) (lf 4093878293) (lf 4093878293)) (lf 101167016493206) (lf 16040730831) (lf 131407411765419)) (node (node (lf 15235080355) (lf 3359103) (lf 15235080355) (lf 15235080355)) (lf 11658900734477227884572) (lf 122060287918230) (lf 130857723297968))))) (node (node (node (node (node (lf 548871) (lf 811091) (lf 548871) (lf 548871)) (node (lf 29139809902627) (lf 3506559) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 14564368585)) (node (node (lf 647175) (lf 3514795) (lf 647175) (lf 647175)) (node (lf 10994520702001000833058) (lf 17046683655) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235342531) (lf 69825498701915)) (node (node (lf 1237015) (lf 3178801) (lf 1237015) (lf 1237015)) (node (lf 11879702697) (lf 123157785346106) (lf 11879702697) (lf 11879702697)) (lf 8560262138234951729288) (lf 15772442787)) (node (node (lf 14832345243) (lf 3359067) (lf 14832345243) (lf 14832345243)) (lf 66524279119913) (lf 16040714439) (lf 1071986469458493610))) (node (node (node (lf 73733) (lf 16712007864) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 12482723845) (lf 125905692598437) (lf 125905692598437)) (lf 1432179320012783646) (lf 123709622395033)) (node (node (lf 270353) (lf 3293455) (lf 270353) (lf 270353)) (node (lf 1053944579064422562) (lf 15033171985) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97926681115941660810297348) (lf 14967070927)) (node (node (lf 10330428896601853558792) (lf 3440955) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12148170915) (lf 125358553464916) (lf 12148170915) (lf 12148170915)) (lf 120410282221763) (lf 125909316706469)) (node (node (lf 6375596055) (lf 3539301) (lf 6375596055) (lf 6375596055)) (lf 12416622745) (lf 15101206733) (lf 15906726093))) (node (node (node (lf 1630343) (lf 139104060407996) (lf 1630343) (lf 1630343)) (node (lf 783718705347707014) (lf 16912449541) (lf 783718705347707014) (lf 783718705347707014)) (lf 17114325151) (lf 121510733373595)) (node (node (lf 10134659219) (lf 3244315) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 116558433779736) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 12987084341976450596896)) (node (node (lf 1269787) (lf 3227975) (lf 1269787) (lf 1269787)) (node (lf 33538661720085) (lf 128658162139236) (lf 33538661720085) (lf 33538661720085)) (lf 12249124497688531386436) (lf 16712016101)) (node (node (lf 53328528777241) (lf 3211631) (lf 53328528777241) (lf 53328528777241)) (lf 34638576050203) (lf 1728659) (lf 8523735147))) (node (node (node (lf 630829) (lf 70927023841401) (lf 630829) (lf 630829)) (node (lf 101716705222821) (lf 13422362631) (lf 101716705222821) (lf 101716705222821)) (lf 103366442483872) (lf 121510733455517)) (node (node (lf 83417800140907063963435012) (lf 3309861) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 136350717116456) (lf 11879702699) (lf 11879702699)) (lf 12101424440460528091144) (lf 1013431976446263456)) (node (node (lf 120409073901723) (lf 3359055) (lf 120409073901723) (lf 120409073901723)) (lf 846776247694688404) (lf 7449747535) (lf 59930565173291)) (node (node (lf 6644080675) (lf 3506553) (lf 6644080675) (lf 6644080675)) (lf 846779546229620890) (lf 8117540287063797563540) (lf 16040960233)))) (node (node (node (node (lf 9518817198302440767492) (lf 1859795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 1089543) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 16711950553)) (node (node (lf 1302673) (lf 3211529) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 11274616849) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 69825364451407)) (node (node (lf 10671562903) (lf 3195187) (lf 10671562903) (lf 10671562903)) (node (lf 11879686313) (lf 138550948364346) (lf 11879686313) (lf 11879686313)) (lf 58829040083011) (lf 59930162520101)) (node (node (lf 12684861589) (lf 3318163) (lf 12684861589) (lf 12684861589)) (lf 1405189058262794264) (lf 53331750412361) (lf 68726792478821))) (node (node (node (lf 1122437) (lf 136904768684216) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 14227767301) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17114325179) (lf 1794139)) (node (node (lf 1319057) (lf 3277077) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 15704342545) (lf 4094042157) (lf 4094042157)) (lf 117111747289283) (lf 140202699612319)) (node (node (lf 119307280507029) (lf 3162431) (lf 119307280507029) (lf 119307280507029)) (node (lf 1466515) (lf 139652204838996) (lf 1466515) (lf 1466515)) (lf 129206509461699) (lf 130307497435301)) (node (node (lf 12819112095) (lf 3457383) (lf 12819112095) (lf 12819112095)) (lf 136901614280857) (lf 6107603027) (lf 130307900350637))) (node (node (node (lf 79791760533807327459983364) (lf 70927023595583) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833158153) (lf 139271) (lf 31338833158153) (lf 31338833158153)) (lf 12819308721) (lf 999920078253867210)) (node (node (lf 12013756563) (lf 3178785) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 128653061865496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12027628456416746422278) (lf 123710025212113)) (node (node (lf 50031738740763) (lf 3408201) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464594523139899412) (lf 136355146301546) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906480331) (lf 136904835899561)) (node (node (lf 10805829785) (lf 3359091) (lf 10805829785) (lf 10805829785)) (lf 11584825526706189451290) (lf 46734814781461) (lf 69826438324271))) (node (node (node (lf 1679505) (lf 3162371) (lf 1679505) (lf 1679505)) (node (lf 128105521225897) (lf 14630469639) (lf 128105521225897) (lf 128105521225897)) (lf 5570601027) (lf 139103322218709)) (node (node (lf 99516071190675) (lf 3309863) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 109963242962996) (lf 11745452199) (lf 11745452199)) (lf 1477224663142137864) (lf 7181475939)) (node (node (lf 981886983818403986) (lf 3342673) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416508055) (lf 6375989319) (lf 13355938164705535475786)) (node (node (lf 87650737709102135901454371) (lf 3375485) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064504349) (lf 990910679573102740) (lf 16040927409)))) (node (node (node (node (lf 1204359) (lf 2039929) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1089553) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16980091053) (lf 16711884953)) (node (node (lf 1433735) (lf 3244301) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 12482723857) (lf 129205167038635) (lf 129205167038635)) (lf 55530505150531) (lf 123710025195727)) (node (node (lf 10671546515) (lf 3473717) (lf 10671546515) (lf 10671546515)) (node (lf 3959857203) (lf 123158724870216) (lf 3959857203) (lf 3959857203)) (lf 58829979607107) (lf 1603340847750594596)) (node (node (lf 2214846491) (lf 3440993) (lf 2214846491) (lf 2214846491)) (lf 16711622837) (lf 12396644407632502259728) (lf 68726792478765))) (node (node (node (lf 1105927) (lf 1711438235534458940) (lf 1105927) (lf 1105927)) (node (lf 25841275035683) (lf 15033171973) (lf 25841275035683) (lf 25841275035683)) (lf 17114325167) (lf 1558297154224275482)) (node (node (lf 1543675923) (lf 3277079) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 16912449553) (lf 7315365933) (lf 7315365933)) (lf 125907840344261) (lf 1843297)) (node (node (lf 101715631349909) (lf 3547567) (lf 101715631349909) (lf 101715631349909)) (node (lf 33538930286643) (lf 136354072559706) (lf 33538930286643) (lf 33538930286643)) (lf 1053955576194228418) (lf 1062975421309026468)) (node (node (lf 14966579355) (lf 3391851) (lf 14966579355) (lf 14966579355)) (lf 136901614182553) (lf 6107586579) (lf 15906676941))) (node (node (node (lf 7379382255801213173892) (lf 1720445434923302974) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724715757726105608) (lf 10200743943) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12685090977) (lf 990912328639266970)) (node (node (lf 29138736029715) (lf 3359011) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 98967321215016) (lf 4228259887) (lf 4228259887)) (lf 13893165251) (lf 123709890961617)) (node (node (lf 87421711769747) (lf 3539273) (lf 87421711769747) (lf 87421711769747)) (node (lf 99517816152213) (lf 139654620758136) (lf 99517816152213) (lf 99517816152213)) (lf 14832738501) (lf 15638012073)) (node (node (lf 123705863938201) (lf 3506547) (lf 123705863938201) (lf 123705863938201)) (lf 105016045559963) (lf 1531270608053633044) (lf 17114718443))) (node (node (node (lf 1417373) (lf 3227907) (lf 1417373) (lf 1417373)) (node (lf 8560118005452542083208) (lf 15301640199) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570650179) (lf 139103053717709)) (node (node (lf 99516339658901) (lf 3506473) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452263) (lf 125356405981236) (lf 16040452263) (lf 16040452263)) (lf 128107668906183) (lf 811075)) (node (node (lf 4093878299) (lf 3277139) (lf 4093878299) (lf 4093878299)) (lf 12819161239) (lf 14027448523) (lf 131407546245347)) (node (node (lf 15235063971) (lf 3473789) (lf 15235063971) (lf 15235063971)) (lf 68723570810925) (lf 14564253847) (lf 15906513073)))) (node (node (node (node (lf 1597587) (lf 25233924152) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 11274616837) (lf 99517413499043) (lf 99517413499043)) (lf 9298010295745849426076) (lf 136903762026697)) (node (node (lf 1695919) (lf 3162383) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 14227767313) (lf 129205167022243) (lf 129205167022243)) (lf 55531042054213) (lf 17114603743)) (node (node (lf 18143619751945) (lf 3211577) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959840787) (lf 138551887888456) (lf 3959840787) (lf 3959840787)) (lf 12175328519692063694914) (lf 130307766132963)) (node (node (lf 2080595991) (lf 3391845) (lf 2080595991) (lf 2080595991)) (lf 12416524441) (lf 14027448521) (lf 13429720636300764741676))) (node (node (node (lf 581639) (lf 16980476124) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 15704342533) (lf 96218610196643) (lf 96218610196643)) (lf 17114325179) (lf 122610379350227)) (node (node (lf 1812127763) (lf 3490073) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 92369177608216) (lf 12684992683) (lf 12684992683)) (lf 8412634141899923931268) (lf 70925010214945)) (node (node (lf 7969822190145161576596) (lf 3227973) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661834773) (lf 128657893703776) (lf 33538661834773) (lf 33538661834773)) (lf 7315497035) (lf 1612349146315407398)) (node (node (lf 8191210140627843104918) (lf 3195245) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399003) (lf 14295916739) (lf 139104127590605))) (node (node (node (lf 630801) (lf 17114710206) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 12080021511) (lf 128104447402149) (lf 128104447402149)) (lf 104466222612656) (lf 139103322218715)) (node (node (lf 29139004497941) (lf 3522851) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 119858042454056) (lf 7449468971) (lf 7449468971)) (lf 40136939708425) (lf 1013431976714764496)) (node (node (lf 120407060603027) (lf 3260747) (lf 120407060603027) (lf 120407060603027)) (lf 6936804533563976614036) (lf 1695823) (lf 61030211084387)) (node (node (lf 1335331) (lf 3408249) (lf 1335331) (lf 1335331)) (lf 105015911211163) (lf 121510599237781) (lf 17114718383))) (node (node (node (lf 253969) (lf 3350935) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 16643981319) (lf 58827831877675) (lf 58827831877675)) (lf 13624713411) (lf 9298154428528259072156)) (node (node (lf 6641530511650192507012) (lf 3244331) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 26941189365801) (lf 139650057355316) (lf 26941189365801) (lf 26941189365801)) (lf 128107668971721) (lf 15772459235)) (node (node (lf 10478020867438799962132) (lf 3424597) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 104465954029718) (lf 13893198023) (lf 129207851638955)) (node (node (lf 12013887651) (lf 3383707) (lf 12013887651) (lf 12013887651)) (lf 12685107381) (lf 118761350283414) (lf 1071986469257216176))))) (node (node (node (node (node (lf 286739) (lf 811059) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 3539327) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665309) (lf 16711885013)) (node (node (lf 385055) (lf 3547567) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 17046757502) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14161633475) (lf 53332690034719)) (node (node (lf 1252017190627065862) (lf 3211569) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11879702697) (lf 125356808634426) (lf 11879702697) (lf 11879702697)) (lf 8560262142083443769480) (lf 1053967672365564066)) (node (node (lf 10805813397) (lf 3391835) (lf 10805813397) (lf 10805813397)) (lf 66524279119897) (lf 16040845519) (lf 1062978719843958954))) (node (node (node (lf 172037) (lf 16711876792) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 12483338298) (lf 125906229469349) (lf 125906229469349)) (lf 1564859) (lf 136904298930329)) (node (node (lf 401425) (lf 3326223) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 15033573472) (lf 1417261) (lf 1417261)) (lf 112713432342723) (lf 17114587355)) (node (node (lf 10330428900450345598984) (lf 3522875) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12148170899) (lf 128657088397396) (lf 12148170899) (lf 12148170899)) (lf 129206375243971) (lf 130307766132933)) (node (node (lf 6375858207) (lf 3359079) (lf 6375858207) (lf 6375858207)) (lf 16711622837) (lf 15101206729) (lf 15906726061))) (node (node (node (lf 1122313) (lf 139104060407996) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 16912523388) (lf 1384489) (lf 1384489)) (lf 12819341497) (lf 122610245066955)) (node (node (lf 10403094675) (lf 3277083) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 119856968712216) (lf 12684992677) (lf 12684992677)) (lf 4899528771) (lf 12987084341976450596896)) (node (node (lf 50029859676187) (lf 3260743) (lf 50029859676187) (lf 50029859676187)) (node (lf 11363464596172608782372) (lf 136354743648356) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027432139) (lf 15638241481)) (node (node (lf 10625473221738958618640) (lf 3285391) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11584834534455804051498) (lf 14698569923) (lf 7449960527))) (node (node (node (lf 9887797121271134814212) (lf 70927023841377) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121808009) (lf 13422878792) (lf 97318121808009) (lf 97318121808009)) (lf 1597507) (lf 139103053766861)) (node (node (lf 83418980732527781374738436) (lf 3162407) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 138549740404776) (lf 11879702695) (lf 11879702695)) (lf 12101424440460528091144) (lf 1013430876934635680)) (node (node (lf 120409073868947) (lf 3178833) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163456660) (lf 5302214727) (lf 59930564976683)) (node (node (lf 2886000675) (lf 3539321) (lf 2886000675) (lf 2886000675)) (lf 855786745484361882) (lf 990910679573217428) (lf 16040960209)))) (node (node (node (node (lf 1204357) (lf 1859763) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 1106053) (lf 55528894308389) (lf 55528894308389)) (lf 12685058221) (lf 15101272217)) (node (node (lf 1433745) (lf 3227913) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 11275477032) (lf 129204361732267) (lf 129204361732267)) (lf 46734143692867) (lf 69825364451359)) (node (node (lf 10671562903) (lf 3375413) (lf 10671562903) (lf 10671562903)) (node (lf 1450157) (lf 139650460008506) (lf 1450157) (lf 1450157)) (lf 58829979623499) (lf 55531981545509)) (node (node (lf 14832345237) (lf 3342687) (lf 14832345237) (lf 14832345237)) (lf 1515701) (lf 53331750395977) (lf 59930565189709))) (node (node (node (lf 1220741) (lf 2072701) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 14228168788) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1564847) (lf 52232909905995)) (node (node (lf 1450129) (lf 3162391) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 15704662122) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 17114587343)) (node (node (lf 88520954929289) (lf 3277119) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550824099) (lf 123159932829786) (lf 12550824099) (lf 12550824099)) (lf 129207314800843) (lf 1062977070778040516)) (node (node (lf 14966595743) (lf 3506535) (lf 14966595743) (lf 14966595743)) (lf 12416524441) (lf 5704933443) (lf 139104127639757))) (node (node (node (lf 79791760605864921497911300) (lf 69826438225983) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89462576903014139050622984) (lf 1187847) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12819308705) (lf 8191345281055680184474)) (node (node (lf 14161240211) (lf 3211553) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 136349643374616) (lf 1433647) (lf 1433647)) (lf 113812943986883) (lf 123710025212065)) (node (node (lf 50031738707987) (lf 3424585) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608667668) (lf 138554169589866) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027432133) (lf 128108474212521)) (node (node (lf 123705863954585) (lf 3391859) (lf 123705863954585) (lf 123705863954585)) (lf 11584834533905444192282) (lf 186922681647172) (lf 8523735119))) (node (node (node (lf 1286277) (lf 3187075) (lf 1286277) (lf 1286277)) (node (lf 6789194545579406164104) (lf 14630838362) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 123709890928797)) (node (node (lf 117108257235091) (lf 3408169) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 116560312827956) (lf 12819226795) (lf 12819226795)) (lf 128106595147973) (lf 6778806339)) (node (node (lf 1286173) (lf 3162451) (lf 1286173) (lf 1286173)) (lf 12819259559) (lf 7449731143) (lf 13355938164705535475754)) (node (node (lf 11208532131) (lf 3391869) (lf 11208532131) (lf 11208532131)) (lf 68723570860085) (lf 14564352151) (lf 16040730801)))) (node (node (node (node (lf 1335431) (lf 25233981561) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 1187973) (lf 95119098552483) (lf 95119098552483)) (lf 16980091037) (lf 123709622493385)) (node (node (lf 1695879) (lf 3260685) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 12483436602) (lf 102816082649251) (lf 102816082649251)) (lf 55531042021443) (lf 140202833862875)) (node (node (lf 1237139) (lf 3506485) (lf 1237139) (lf 1237139)) (node (lf 3557187619) (lf 125357748158536) (lf 3557187619) (lf 3557187619)) (lf 12175256455500821782594) (lf 1603336999258325028)) (node (node (lf 2214846487) (lf 3490145) (lf 2214846487) (lf 2214846487)) (lf 1515689) (lf 114912858317001) (lf 68726792429645))) (node (node (node (lf 73735) (lf 208915800236092) (lf 73735) (lf 73735)) (node (lf 2751782947) (lf 15033475168) (lf 2751782947) (lf 2751782947)) (lf 17114325151) (lf 1558297154224209946)) (node (node (lf 1812111379) (lf 3408153) (lf 1812111379) (lf 1812111379)) (node (lf 90673421238059478307651620) (lf 16912621692) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125908377215173) (lf 70925010329681)) (node (node (lf 119309428007061) (lf 3359043) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339638579237) (lf 138553095848026) (lf 31339638579237) (lf 31339638579237)) (lf 1679437) (lf 1062977070777794724)) (node (node (lf 12819095703) (lf 3441003) (lf 12819095703) (lf 12819095703)) (lf 1531963) (lf 12470404363979179180050) (lf 15906676909))) (node (node (node (lf 7379454313395251101828) (lf 1720444884026638398) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724719606218145800) (lf 10201653272) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12685025441) (lf 999919527894007962)) (node (node (lf 46730922074131) (lf 3391779) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 102265856147496) (lf 7449485359) (lf 7449485359)) (lf 927851487757353094) (lf 123709890961569)) (node (node (lf 102815008792731) (lf 3162443) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447589) (lf 139654889193596) (lf 103916265447589) (lf 103916265447589)) (lf 15906480325) (lf 136904835670185)) (node (node (lf 15100813469) (lf 3539315) (lf 15100813469) (lf 15100813469)) (lf 103916399583387) (lf 186922681532436) (lf 16040943823))) (node (node (node (lf 1679517) (lf 3260675) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123400) (lf 15301927012) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644392003) (lf 139103053717661)) (node (node (lf 117108525703317) (lf 3522857) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040583343) (lf 128654940913716) (lf 16040583343) (lf 16040583343)) (lf 119311039013061) (lf 811043)) (node (node (lf 2214830101) (lf 3342675) (lf 2214830101) (lf 2214830101)) (lf 104465954128038) (lf 14027448519) (lf 130307900137643)) (node (node (lf 11476983971) (lf 3506557) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 14966907031) (lf 15638077617)))) (node (node (node (node (lf 1597603) (lf 206716776947768) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 11275378728) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 119311307448473)) (node (node (lf 927837191354318982) (lf 3211535) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 14228267092) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042086981) (lf 15101321375)) (node (node (lf 31338296188949) (lf 3277113) (lf 31338296188949) (lf 31338296188949)) (node (lf 11289668610479358230546) (lf 139651399532616) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 113813212455107) (lf 128108474425541)) (node (node (lf 4228112411) (lf 3424613) (lf 4228112411) (lf 4228112411)) (lf 16711622825) (lf 15101206735) (lf 13429788191944845393964))) (node (node (node (lf 1122439) (lf 16980476092) (lf 1122439) (lf 1122439)) (node (lf 11342766243) (lf 15704563818) (lf 11342766243) (lf 11342766243)) (lf 140200551866543) (lf 122610379350219)) (node (node (lf 3422740499) (lf 3522841) (lf 3422740499) (lf 3422740499)) (node (lf 15906218155) (lf 98966247473176) (lf 15906218155) (lf 15906218155)) (lf 8412670170696942895236) (lf 1585337444088922192)) (node (node (lf 7969822186296669536392) (lf 3342661) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 29140480991253) (lf 136354475212896) (lf 29140480991253) (lf 29140480991253)) (lf 5436448837) (lf 196819158614054)) (node (node (lf 1318945) (lf 3244397) (lf 1318945) (lf 1318945)) (lf 33539064487963) (lf 14295916691) (lf 139104127590573))) (node (node (node (lf 237573) (lf 17114579134) (lf 237573) (lf 237573)) (node (lf 128104984289447) (lf 12080701492) (lf 128104984289447) (lf 128104984289447)) (lf 104466222612640) (lf 123709890977949)) (node (node (lf 46731190542357) (lf 3178789) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 123156577386536) (lf 4228243495) (lf 4228243495)) (lf 44535120453641) (lf 8302034753247350751392)) (node (node (lf 120409073885339) (lf 3293515) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571364) (lf 5436465227) (lf 61030211084363)) (node (node (lf 2617548835) (lf 3424633) (lf 2617548835) (lf 2617548835)) (lf 855787295844221098) (lf 119311307415701) (lf 140203773485263))) (node (node (node (lf 385041) (lf 3416479) (lf 385041) (lf 385041)) (node (lf 58827026554915) (lf 16644104312) (lf 58827026554915) (lf 58827026554915)) (lf 14161584323) (lf 9298167940976408625308)) (node (node (lf 7822122132367603810436) (lf 3260715) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1369121227842879504) (lf 109963645616186) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 8560262142083443769540) (lf 15369789635)) (node (node (lf 10805813403) (lf 3473749) (lf 10805813403) (lf 10805813403)) (lf 104465551376534) (lf 14966972619) (lf 1071986469458690250)) (node (node (lf 15235113123) (lf 3408255) (lf 15235113123) (lf 15235113123)) (lf 12685107373) (lf 122060287819926) (lf 130857723101360))))))
set_option maxRecDepth 524288 in
private def p2446800 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x318c2198a49004e009435c88651982291409481bf04b51ae62728a41020a288463184331492107c02f8a11004e00940008a091036276c4ee89e313ca222443f8883110a27ec4bd8951117a215409481a50d72340e08381c9115e27a44664cbb8ac632ea680c3a318bd333e1d18c56998300ac01388b7117a21fc442897b13ca206c4328869148a28d42098cc11426008c2dc86030cda179c42380fb19b931ee19183fd06bd263e1d18c7a8d7300ac01380250d021ae434285d7146228b42e085fb0c0218142628cce914f263c43ec08b10fa229a67fc3ef079133f64c18cb7989e0d3a64fc80f0f0131ce0b386569813170465b44e5820a13941c08825181228841c18c9e98130e04412811b0ea631ca272c10517fe181c51684e5083e33ec4c08885122e0e6c64b8c8f1812289267dc02b004e175a35ec8090ba513963038a2d09ca1af45244c6b884e117a35ecc6b19f513963068a350c0e28b43088a290056009c01284e519f61af42eb897b10fe253427644e58c1a28d43038a2d0c2228a40158027004a33ec2eb897912f6222443f89fb129a215434086b90d0a139451884c50b82180267dc02b004e009409488b719f321fc4bd85d699ef11ec26b4cf58f9e2142679c7b500f523de2098840910f221c47b48f193c223c2678cc29133533be66c883699db1e2c41a4ceb805600a460d4ce9896e1cba673c7b9100533963da880299c722f444289e51039338621383e099bf075c66ec7b916e5336e2198c6299b32d9c4894cd796ce25f266ac6eb0e71334e375873e992f109c64b4cd1865210f41f04ccf89ca28a2666c9fb1112276c40b4ccb90a233266148990989b2174626885e998f0bcc04f4cc591022652661c981106e22144fb4b95972a27ea660c5d7145932fe34e885e9897284c5058c4a997b21a434486c7197715944284cb993e2244265bc6930bf532d63a98824996727c44ce4cb1825232be4f28cad933222f2655c751104532a63e28742994f12cc2f14ca59102277a460c9e91181328e42a857110a532860458153113e230e4f588c29897217442f86b10d5e312a64fc75314393276615885484b7282c217841306420e3c232835f06f607bc12d8244993721fc64cc9dd1039325e1948378992b1a845d64c938e8a208a648c4b900f5323e190839506f1323644188f29917202c644c90f13fa2732643c6a50a5e195a642c40319070ca41f044ad895a178a640c7bf00f531fe1d8882498fb19d441e4c7b8622116a63cc83718ef277463ac9f113dd31b6614890e98d731ac6364c738736282c011832117ba318c1798245003607bc1af8363082203fc638c607104d31be1ca882698db06fc505839b08660de41be846306560b9c1224c6b873e06fc219837d08c6097c4124c698b7217f2633c61110453196434868510a9318e190838f06f131862dc86030d3a17ea62fc31108c53176014802517db2fb412a4c5b8d52180262cc22706bd315e188846498a316ec6284c5590fe314e4ee881a98a319643284c4f910e2462610c3b1184131363588c4b8fba027a624c7b31005311e20a807a988b1d4c6054c4393ba27c4488834a98830c841c8837a987f174c61ec885130130ee38b8c398ba630de4d089cb12fd30d61a58c33930230c64cc8916985f27c44bd4c2d97362452615c9db185327f44fd4c278e7230965ea89da98472eac40e4c21862209da60fc9e3103d3076264873898371bac38b4c1992a2272c4f14c178b3e1b8a60ac43106fd304e4298c1193f622244ed881a981f282c0118c0d865a0cac01048eb93b223aa605c39b104930266018a20980f1d14412492191122482602c7b3107d300e18a8c018052009c1a54bff8736209a5f6cbed11e52ff63a384b70a11254e442895297f71ea441f4bf9874e20925fbc9d912892fd6379880a97e70e3c5ef4bf18b7218142fe4bef92a22fb644189e310392fae3d9884697d322245f3c9db10392f9640e8ba9975224425f1c08b113a21bc48282fe97c316b45164bdf882611925eec321072a0dea5edc413107d23fe4e388fe97b30c541f7834697af219440c4bd593fa269a5e9c49d0e2d2f463758714979f103c03d4bcd8b5a202a5dac54b17692f2e2dc86070bf52f2639987310aae1edc03d4bc78e661cc42ab84ba977716145dd4bc5853a1e225e1c86510a52f06376878d0ed92efe4f68bbd93fa26ca5ddc2f7013d2ee63768772976f1ee441e4bb58a9a20f25d9c441087e027a5d8c7bb107d2ebe3808812975b1f6c42d4bab933a2ea64f889dc974f2b240708af2974b272c4d64b6d96da00325d1c0d30ba12e86069834a973f059c3284b9d898a16225cdc88313412e6624e85ce972f1ab4355809e972b22244bc4b77801a08445bb4b938cce01ea5c8c7810f120b2c2a6807a971f1ebc41f4b8d8f461e025c5c7a310892e263f087df013d2e1e44f8b8580ce2e0e4398892970321b40064b7f8e0614c43c34b7d8e061c140104b7b81c62de60068b7780ce21b44f4889096eb27a443647b18f6222725b9c7bb00f51ec64f489668f5f1ec43d7807a96e30c8c1fe83e096df127458a4b6d811621c44f5889e96d7227c0454b6990662d9e44089f296cb27344fe89da96c7120423e877e96c3170c2e2802096bf04442fe4b5d81f217a25adc169001e01ea5acc02f018e06040b4808d00f5) (ReplayFast.packedGroup 6 0x37343c68ab708260d4c55983e901a63594549838717ca0d3a6e6c35315660fa40698d65155e1bb46e68a93070e35741a74dcd87d22abc3768715133e22044f9841310722ada6e5cd89093a30e21a9c11b00d2285c303810301fe0d4c00d801d01921c246e4c7071025371e3f188009b7b1f1439c4da599ae20e26b2cd65156636941d883a7151e083c5494da5840635945598da5151e083c5498709015e02b4036806b08ca118c20987c1016202bc048808f0ffe10cc3f14da5815e02ac3a9827896cf2d9c4cf4d6b872a36f26b2c13310fe27744d48203155e35ac6b28a8f0dda0e5c05780ab1b4937163e2873a9acb02bc056820f1526104c6b24dc3871e11926b5cd6b156d370624d87129b631e3441c4daf86420d8a099c133151e083c6d88dae9b7f0c841b24db78f1a20d26d8c38f152536be0998a8f1b5e2acc1078a9313de26741018aaf0dda36dc55b878d1b62180c553886b106a0fa46dec32106bd36c66dc8db107d220e26dcc6130c122a6c6c48a9e9b6f04cc547820f152625ec1018db71516184c3048a9b153e12746dc80d30bad36ee2d785b116f136e620983669b6f04cc547820f1526080c6db841306ce17744204db78236083c5498203082636c26dac325064e00826d9c6ed0f1e127c3894db180d2285c1af8367064e03fa6d7c133151e081c106899d12f62abc3768da90c2a181c5458a9f0e261e3c2eb85cf0b5e36b65278a130142035c06f8b789b570fa41af4da98c22181c54d849d153d35d605880af1ae9369e4f58870970f2e1c045473d8ee61dbc29e851682672abc05880af0122023c39e878b0f1a1e443c787110ffe200c55b87c30fc61d4c3aa883f107a04cc6cf4da388262a4a6cfc0af015a35a2099c3e915662a6c4bd8247139e2444376838104c220744ed8889134e1cec39c81df098e04cc331860915462a2c6cf880b1b460e445494da386260c5454b843d06fe17cc42f4d9f949e284c05088090b6a0034436886f1122237c03382131b3703741a441339536131454f8d9b0b9e16ac2d68601154604cc32e862a8e7b26741018aaf0dda02bc05680ab0e26123439e8a9b093a2a7c6cf8ab31b4e0e0413782331b461cec4d389ab111222044ed8a01102e36a454983871516186c2318aa7086621a455d4da9870202bc056832106be118c209841f08662adc5e18aba9b47368c5574da7955e1bb41018d9f156602bc055881d13b622244d383971b4b09bc119873b1b471f0c3e28abb1b4310cc42e4d9f815e02ac3a9839f04f11cf605880af01561d5440082730a0609e43e18233098a0e0439e89a71112276c40e839f1565367613987c304661cea6cdc49d0d4e2a8c6ccc5ad0b9d365e34086509b2b22440334d938d02215a6c1c6810d0a360a6c8c42708b5363e1c3881a96d32da44ef4d8d885a11826c5c0e10ba1362624e87129b0f346c3894d8593ba205a6c1c64d1545360661c87129aff12342814b8190de2e026bec41f1af70fa42304d6b815e02b440b881d10ca0e046b54d7987d211926bbcd7113c935d63c588029ae702bc69b4d71987a17426b7c9f31adb22044ef881a9ad72aec6b4c43308c5359e07083489acb20741c084649ac712743898d61986e173a643c5c1190d357e13e82830c6a18cc0a5814f0a2a143c5bc4d5d985a1c524abc9e912ad356e23e8549098135662dd865098fb355c62387b918f9355e420883f0cee3372672c5a519c9311e20b8c469aab154c2a7872e9aa717042dc867c9aa30e5c1bb4d4b9a96353e33887bd1079352e6408d4a9a9b075c33986e09a9720f441f8673188d35265da85329a8f156403d86730f8135162aa84ba9a87183459d4d418c22183458a4d3f8aaa130269ec0ad01622a9c30686e49a77010402286009a6f01ac03680b10f82200a699cd330f7a1efc69b4d399a661eec3dc8d37972601ec69ac417108134ce41e883f082a2e4a698c3831a5f01240944d2d8b82195c3268601019619a40b444f18bf613c43004d2b835606dc2304b938cd22e4a4d9c5b909621354245462f907227b444489b3139a1db4317880a9a5310cc42f4d27875e07640a04d258c4a1b92691c41306c124be497891098d318246344d218d361b7260fc25511e723cc4418c1e9a3f19ac2f14b73831615645b94d1d8622117268dcbab102d346640182eb0ff1345e11f837a9a2b329440b495193962542689c69b09a617fa62acc551221344651e878d1471343e61789dc9a1b0b1c03d43ad875a209a685c88913f6215a684c23306f5341e1c088249a0b10cc1bc4d039066330661489ec9897312c5204c5d8faa216a625c00114321854413800107422862504cc6d10a124be4f888ee917b2f544cd488599d628e2272c08b084a228c4e3892e84bb089c3a4873084b71eec20c883e80bf1bf44094001800229242198c4a800304142728a4104b60e1c02f8a11004e00940008a0904ba21fc45b89dd0252206c0cb88691a05097601480271222300c1a58a250626325c213839706fe28741198c5c84b7139452081051442318c2198a491426282c218842f013e0c841c7837b083e008c12d8389143a08fc5b0888510ca21a45228a350b3e0c44209869b06be180412e8bbb1001221640b89db13ba222443f89fb133a214c67587c5147228f411387490d731bf43d0873084b7139452081051442)) (q (ReplayFast.packedGroup 6 0x1704300811706520cac6968531004139f619088129cf708cc6a84e798f1639be3e187809cdb0ebc22d4be993e239b24bdc6cb016202b4034806d12f639bc3728678934f2fa44d34e6f9cf22acc737866d154e2a8c3658e7b1a522aea73dc8690d0a39dc72e4e07816202bc04780911c2a381c4014e3d815e02b471e4e7992f62ffa73bc0b1015e1f0c3ff87a30f8a2aba73ace0b10a139be365897b00d201b47374e7387d231e2738c41f06ed39be05880ad0dca19ea736c9ef106539ae3d0877e9cd3205c68785ce9ccf0244036801f03e214cc3c34e658e8e33a2731c7b31cc302c405787451005397e34288691cbb33344284e5b93c6272c4d68739098a39662dc85f899371ecc5ed497b95461b2c034806d19361ad469e86030c16183c5598a9f0cfa2a6c54585ad1c7625ec72c8aaa9863260461883489cb316b472a4e57891a173a72ace3b0f6620fc6ff8da29ca71ecc05880af0ffd25ee24e897b0b9d39466cf8ab297bf02bc05683a717bd393e3a388029c9b0fa441f4e4b9142022a724cb69102d309e61388169c8f31dc40b4e3b870e38ea64dcaa300d201b433c867b0c12326a722c7c31c8730444284c9b9936181c5594e41939626b439c4c9b993638e455d4c9b95162a9c3428c9a9c7f022c45189c711a6071a71ec41f1c69326e64d8e3b97e62a4a64dc869016202bc0568d8f13be2784500885110aa1f0c20f8c9b0ffd332666486c29c731b2c69449979332265a5dfcbbf0edd38de2d588129c6b0e6c2314e3387d220da718c3ef106d38be21e885c9c5b2abc3ea87fe9c5731e440d4e298faa1bcc5574e278e8e1bac5554b75801a2dd44664e1186460f8243fc3e908b521be07c81428d9721bc55d8e11156e1b2c559886510fe205a660ccc1106d27ee41988899982214243fc86f1c222adc3658ab31576219434080b1015e276c4ee888910fe27ec4f7885110661f0c712c78b0ffd1b2e3658e238c0e2ffa710c427152d387e36188371c3b31d44c94e19815a02ac08883a1028138463658091011a198c33686b29bf3331440b4ded86520f7a69bc41f10b924462628d3690e7034c4394891824a04142fe488381e60d92440c11118d121ce24685e890e3083c5e8486f9b421a9c551806900da1a7433d8de1155e2a9c3658681149e284c05880af015a02843e1885908c611841c083e91076100c20986f310062a5c549831507362acc1cb8a8f11061d1c54d881d13b627744ef888910fe22044d389cd1222265439d873910160d1c1a48239046e131c26485b5041600341cc886d10e22a2c437887301ba224444f80670116163c0e186c091072aac05880ab151e1d641078605068e243c48a88891106269c4d087391bda1c5a365c06d00d21b2c34e86a70cf11b2e6fc8a9f0d022aec3658aa71bfa1e8c7088e1910d22acc3a887530e8a20fc54d8a8f15560fa420184130dd62a5c54983151c3738241c08383104e18545454e199c221e8c05880af0ffe1f0c42889fb1112266c4ed881715661d443a98745107e2a6c5478aab082612743758a93041e1c5a1d6c615075938463d180b1015e200a6fecaaf1c222aec05880af10d22acc70c88251046200c1d886110f161ecc5478a9b1bfa2aaa70cc0b1015e02b4048808f0ea21d4c3a28a9b151e1f8c55587ff0f1620ec6fe84649c232aec7088e178f8a214270ac0b1015e2002708c0b1015e27ec4ff888910fe266c4ed8817156638445558745189138463ad80b1015e024404786ed1c221d4454d87e31c27127470687fe9c231bb43ad8d75104604cc6d487189c1f1f0c4284e0d8f161c4a6fdc6111051379e070834a8d972a7c3658693154616b46fd8ab3104e208c6378a930e8a379c3a98a8e9bcf2aac375820f0ea22a6c24e8bd31342220c4bf85d501c2379a705ca01135727844d54e09841e0d1c6168bd29bfb12741d383b315262a2c10780e11bae1c6a6fdc69315462a7c2d686cb1bfa37ec5494e078f461f8a6fdcdfb1c0637fc5454e05883e215a701c0ad015638060888399028137fe0708d77103937ee05680ab07020e1c6fd4dfd97e637e26fdca8b022205025f9c0af015a2fca6fcc06d00d219fc349867c9b3f0e6c6cf4df7873204e26fac01b003a1c1a6f9c81d1ad302bc05683811ad1326e41d846092f7326c4bd4cc5998a277a6f8c20f069d37be1078c1a9bdb12346f5c4c50a0137a61d38a929bcf0e845454de5871220726f0c0b1015e1f543d187fe9bbb1f0c3fe4db987d20d1a69bc7c30e7104de1cf837a8207040c5458615026d0d4e44189a117a504de0818a8b1a6e2acc5578d6502062a2c1a98a9f026e1bb43098a9b17a6267443f89dd1b710d4e0698353156e04dc37686210c3617745598aa71b72277443f899d0e2a37363c5883c9b73205c4348d9f15750d4e376878d1bc22acc1a98d378c1e2a9a1a9c86b106627cc440899f1b71040e6b2870906a637340818ddd1a6e2aca6f1c3ab104937863038da9153e375c38c4ddf83861b1a69bc0af015a11944108d369bbb2abc37680af015a1c54232899d0702326a6edc6ed1bb3346c38a4dc997561c52081c70902360d4c0348a171082177408180ff0036007406483271b912d964058b651039375e61b85d69bab19744204dd39aca2abc6e8c6ed0e29373e29a86569b9b0d4c3c58aaf0f1a20fc55b4353955e) (ReplayFast.packedGroup 6 0x2c9a75ec5a710013aee4328b2b0622100c22e4c59872e0ca41fe8c589d7312d43974eb787ce0f7c0c18b9099e71edc679494193d22502756c5bb0cc621046ac8eab8c9a0b2c0c18bb500f525164f98995128a20da754c5850ff93a9e33b867500f53a6e338867300f5358e40c8c250e7d34ee1b1835f031a03fa663c431021a0de25e3cbc7189b00cc39949818dd6358a48cc919130201040218bdd14bd2ece3a98de293033ad46cf8c4d088626025cbc9cf101526066cf8eb51301268610d873092333ad46cf89190d4e170442f885b1a761f744c0c445013d24661998ea31342260400b8019141e29dc3a287b3104a208c41e883f0c0e18340c88d451232102c33c8b5b0aa208ac132880293033ad46cf8c4d172e268475a8ea31b3e2ecc75489190c0e185441f87b316622d145838b25159616b4379831501c226042e84bcd8086331a5cbc7a30faa3a6c41f49a19b3e26843038ea708063aa24d0c6eb1d6a3a8c6cf8eab0f1620fc48c843f172e26845338a6f14d612742d685cf130326045e6899913a93aae75a8ea31b3e3ab4755843f8fba10fc42e4eab972e3aac4d04eb58d5e2eb2755c6eb1d553abe18387dd10013ab675486071d46246441f878b1b3e1bac7598eaf10be2eb45cb84371d593ace3ee8eb188862172757c6b10d5e1bac5cb8ead813e3aae5338a6f1d2229aa754cea3123220fc3d987a31b3e208c3a987e510b6217435386af0d623a9c221809f14ce29bc52d8a7b14ee29ac10786f30b5a3902753c5b91aae3a9601780330bd12e662d68b989d47184465549199d361f743ed87d51b3e246475186a70b82199c42f8d3b013e06cc0db86570c02120c29a4ea3882a246441d8c451d361f743ed87d50666367c69486b1013e005c5078a6714de296c53d822b188e31f4379855514d616b45ad8a771d43083c720c49d1c0d2d6e3a287369233367c74d87db0fba2e5c41e82cb0f661ee43f2882510460e0430a89190d4e170442f86510366060c5ad4c898b8219425cbc313062a2e5a48cc8151c821f541f4891916622b2c5a280e10de62f3464483489d37367c42e885b0d5e1ac474d4e9f8b72181c2f34e91893a3a445e64e9b886a105420b8449013e283c66e807b107a3a662a887fe9d2f100c4204b97972e268402080431b9d268604f8bb313412e5e5318e9693431ac442f4919907a1f9441283810f161bac1f48919093a382438989a1139624541a480e1073e2af248cc83d0f720fa43ee87db0faa28ac5338ac319ba03840c18349172e246458989350b5a260c2e84e418fb61f7474c883d1caa390474d4e89841e3a244384e9b94fe027c2dc85e71d3617aa74eca7f013d3a6e04986050d6233dc42f81b70c013a663ee87db14d63a5e04f8e958d62111442f4b97972e121e3288653090e14d2749c1830ca922764f4889c9d23274c4e589a10e253a2661683469d0711f429a4e7f8e7222f43894e55805e063466e4e418fca38e630388229c4f00bc01985ea9c2b0c541a34e078b9e30dc38b4dcf887a0dfa6dacaaf1b531e344194d3d8f1620ca696c2330e7d3036194837e96fb285c5298db492fb27844be499f986e1c4a450c329102512264f0899e826725ec69e8663153e04cc5598e070c2a2a2c2e084891026294c36588a1011a0c8454980e1142e39fc55786f3181a2aac6b28b7c981b34f40998e6315652df66d48dd70e2d12263658133156625ec2e088a10c02381c30a8a8b1a7a198c54f808d00d2285c048806d0dd2203c5be8dcf181a03fc37f8489155638546964b7d8d9625ec2e088a10c02285c529811716f930362e08601101e1ba430a8a8b153e02340348a17012201b46e7853501fe34b46068aab1c2b36a46b287171342272c4bf85d701c22a4c1ca840906c122860998ab31c0e184452980911142121426b48a192f617043658813114204cc5598e070c22294c048848309ad381e0998bff156522e64f088b89aff39045014d799b3e2aea69ec13315661b2c6bc86b51a7935e60998ab300d201b4711867e929f27844a741339c722aec0998ab710ca205c6bf83811c722aec55b8865015e02b44ee89f113de35e441b4dfd811e01ac50b8a531d1135fe71c8abb156e219405880af015a206c4efc9dd13be27c44f089ef140220cc41b878b07d21ffc3e18bc3083e11824cecd6f106525160bc86c2826725ec2e086cb026618042fd8e3912f617043658a530122381c27a84d7090a120c40988a19d06195a099ce3902222a2c09984c512f619745538663153e2aec4348e771c76206c4f189cb135a1ce440286eb1caa2aaa099c117128a044440a897b0cba198c2e086cb0bf218ac5538a9f1c722aec43488a1026525164bd8e3915761704365808d142e294c3e28e91155d228605880ab100a389c6bf8e68826725ec2e08e391576198c54f865d154e21a4088881713be278450089e3139626b44ee89f1133a205436585f90c56136452780a1011e024439c873b1d2637f43f1868b0d123854429874705be2aac045813311421c5c4ec8469128a1332749c97b0b821b2c08b808d142e294c748cb7d1cfe204a747cb7d10253a3626281050c01303650b8a53004230345d74dcf803a032c6e74e8b8efa0f9a744c1ff16fa0a82743c08d00d23a02742c39708c9303650b8a5318193a0e046806906523a0619681689cff))) (q (q (ReplayFast.packedGroup 6 0x1aca543c03118992a0e018802f06c529fe3828325102529ee35984d7037217f253bc5bd0e06204a539c4b30a0129be1b08367064a08b2535c0ab00ad299e531867b0bc5298e2f4818f0bc5297e08b8378942f006c1938a1694b701dc0b44a578e6a27a60f889e894a71bf43c0873103fa27a2528c20f17b1285e0798a0f86c60d84163822c9417065c44e49fd8b7614c4294863f097a178a4f8c531091527ae3bf82bf0f1127a615d822a93c308345e849d9826620f2010ca2f0041274e52389d293a328dc4e849cd948627324e5ca4b1395271e51f89c6937b28ac4de4999944626624c6ca1b1319262e51d898a930f287c4c34985944e26124bbca3312ed275e2138c84813f285c04f4975942e25d24b9ca1512e500fe016803e806b283401a4933804624ca4eac0311dad015e016805680a700b40294055805a0152026c0a30099012e051804a809f028c027404d806e0132025c0370095013e01b804e813f283c04f40198032027a00bc017013d005600a809e804329ac01049d3950600824e8ca730041273653f802093972a1c01049c794f600824deca670041266652f8020931b295c010498b94ee00824c3ca5b00412616531802092ef29bc010497594a600824b9ca510041025604a80208127024c0104045808a0082021c043004100fe01f8020806b00d401049339416008204bc09700410106020802080cf24cc033400d92660032045c98d011521e64c6887892bf26344af4897938e225a43dc9c710f521de4e3887692bb271c4ae4947938e251a46bc9d911ad21d64ec887491c7276447148b393b222ca455c9d91155223e4ec888e91bb27ac46e431f93d60c7a4b8c9eb137925664f5895891f727ac47d48e193d62382454c9eb1151236e4f488da925b27a449648f993d223e2473c9e911cd22be4f488ae926f278449b48c993c223224b7c9f1172d11e64f88478919727c4465496593e2261a491c9f1124524364fe890c8ae727f42b948d593fa2352451c9fd114524d64fe8984856f24d415b48a5926a22920bec93502f9249e49a8926917f24d445f489b9332226a4b1c999131515164e5854483db272c0f6480b93ae202a49cc9d5101524de4e8880a921b2734405490393a6202a2dbc9750b6d23764b885b691b725bc2db48d992ee16da46bc9730b6d15ce4b285728a8b258c2a24479927211e246ac93708f10c7e486831e856f240c15b41ed91b607b2465c8d703d9232646c81ec914b23740f648a391aa07b20bec8cb02f9226e464817c8117229404548979146022a033c89b00cd225644a806690f7225c033400d90f6003243cc879001921de43b800c90eb21d40064bc58e0a2f1278ac6ed1d2139fe3758e7e9e27206c59f4b73815a2dca6ffc3871bfd21b6014886c9ac71bac6b14e6783ea399a654c6f3195131fe3a68c7e998f0e6466349b38dfe26ca17fc0a705fd071e05281c6839302940e440e7804e039a074c02701d1084e0148212842b00a410a41078072041a11dc03b0475133601e84cc894700ac25144a180561282252c02b09490136012804c8097009402545938152164a2c8c0a90b2116560548594809f009402740e5804e03926fdc74b1bf53b5e15d8ed69e230e9c63d4e198c2a386267bc04519ed35160198d449a7f00cc69f44d7808a135a25fc033097d015e01f80568b5302c42d440fd805e03f207fc02f01fd0406017810080a700fc0294055807e01520edc0ad03b52eee0228bba897700cc25d424580860912260c033098112f601984bc898700cc2614231806208c2116c031045908be018822e845700c41154ec5815a3b1276cc02f1db13a0e2a48e829ab700cc6ad486d8dd61bd437b800d042a21b44f488de96c3109c5b04f0f80a20502786c52f0c993c2e297878697eb076437349cf93e2273c5fa4f0983ae1192783c7a3107d3c16297877e9e07074c2324f018b0e15e44004eff8ff615ec4014efd8a5e16224dcc9cb137127be4f7881a9adf35bc6db4efb80a2050a77cc22504f1244e4f08912936b27c44da489f82fe117a449ceed0f96022c44f89eb112620cc3ca879300cd3bde255848a93df27bc4ee4ef5836a0f82779c5a50dc52dce41f8b7310813bc63d287a700f5227644e808a9ddf0afc1504eed87ee20da775c68b10a93ba606e83f706912266033898d11313b9e40287129dcb1b6c40145538ff6154c4004ee3835e118a770cec90bf13b7e0eb84609dbb1bac5924da79b4e00325c1c0671706241a4d6c9e3139626b44ee89f1139e1bac39c880b08e6133264fcc9f07bd24f64ec893c927727ac49d4edb880620fa76cc0c70302040276bc1f104613b560fc81f707bd3b4e40786fd0e020a841ef49ef93e227bc41a4ed185760f7a767c2ed07cd3b363ab8dfa8f6316443d8808a9d970a741ef4ec98d022142763c3e904060d1a762c1a902fe076a761c3110e921fea65acc25102d2d861cb8b61196a2ca275dc25f08c53a3e26a85f896c30e5c19483770482325c5358a9f0232027c5b08ebb165a2e26357885e96c3205c4f189cb135a0e5c19483770466325c08c8a6b153e090404f8b89165a28bc11f8b611d1e1cec37586f3164a017c5934ec18a5a122a747ca6b072e0ca41bb8c97022e28bc11f8b610f8a3a3c5934b8994d62a7c3578b889d7f06e442f4b8990c61f0c5c4873b0de6) (ReplayFast.packedGroup 6 0x31f27b3c385062a172c40c89dd13b632cc65c8c2910aa214421184210f963d9c5988a6d15422c4c376820f112e243438b834b017612442db4f67870a20644ee8cb912ca32cc7b38385062a1bb41078715068e1d7c1de86369ecf2aac51d8c7c846b1e0c5ab8b3915fa08d434186871ece3f245a586ed062a2ba41078ab9150a29242dc8385103227744f18cb3197221cc6468715068e1824302878f0f220fb45698b1f1b2a0124793889d05a6095211acafd16ae08d47e4ce2316a93f1e26d86be90e732cc65c871710e60d2a72dc0d30bd108d618a8b4b15d2083c55c8a851492172c1c2881913ba278c4f28cb31972265c1a583471ece0fb41f586ed1f821c544b787170f1e16d444a8d9510ea22ac49e82830d7e1b0c07384a103da16340e1823511391e0e7d887831cb62d0c5a08a37154e2b7c5978af31f5e1a343478b3d167e0e145528a3514e23e5a7e2c5b90c123f0e08885fa9cb71e0c3408fb11f861a14345868914662b745518af1166e2cd41c28faf16663f1430287c50de6396c40c4fc594662a8c7d78b33070a2c4c40d89dd13c627945d28cad19720c545508a6d14621f143798dc50e7225bc11c8237098a131c7258875018202ec72c834b0c1209240928ac69f871e0c7d88a4b16aa2aec5ab8b3915fa3ebc341868716a22ba41c28ab9150a29247cbc81b13ba3e5c4f14fc18df23efe2d9896e9f6f071c3644f97974a0c54379896f0b6a16cc7ca873b0f92392c43a8283040a07b27cac239046e2db23c1c7831f2e2d5a6a4c30f0b161ffa3c1cfb10f062d0451b8aa715be2cfc5798faf070a2cf453dc7c51c851e0e7d88d4915f62a0455a8ae716a60e1440c89e313b627946468c29132e21544288cf5083e108c21087c30f8a22745a786fd0f4239943d08a45156a16e41db8b1d1f2a2b443048399022217f41bc85fb06561e0c2c18a7a9f2b1afc2c5858f0ffe0bec3618f951e4d35267cd8d491f6e28044ff8a05135632944918997102e2b9459a8ab114fa2acc5218a41062a3de47cf8fbf1f762c6a7dfc5b9096e18142f186751d4e311c3df883e9f7716cc2da86f30f8a0c546e28739047208dc26488751f5a2e047df8e4a9f6f21443e187c50f66394c3fc87fb061e3eec5438fb69a933524502899713fe248c5008ca513560c542dc881715ca2cd47bc87c50de63e7c6e28739047208dc2628fc1096e18145f88a630bd2045c08880fc9f8316cc5208a7d0b6a21d45c08f65062a2c6c2648e4b1f5a3efe21183c907da0fac7decd951f1b163c35f4d4990aa214467a842308421f0c3e28e530e8e3e347ce881713ba278c4f28cb9191a265c6a48a1f1f5e2b8a6a4ce531f760e146018d489f771bf451f8c7c9a93394c2dc8d491d4a31f26a4cf650f6618246a48f6b14f2012444e86bf0b16163c3ff82fb0d8609647cac1c51f293ee63d987f89f6f3a9c6aa8c47108d3ed608883789f670fac10583469a931ea46a4883d12f63a9c2ed80310e693ec63038c929f5f1ea46a48ea710793eb62da85b3029a2db26a4c7bf0dfa20fc16382bd0e6a1e043c384b10b0235227d5c6fd0f521dfc41e883f176a3e9a7d4c6fd0f5220f441f872f0aaa3e9e0c886789f4b1d143984fa3876620b27d0c74518153e7e37987c512de27fc4284f9d963228ac54d87ae9f37288c5498c7c9f331f1472f4f979576292c63e4f95841636527c9cab3148631f27c8c96f1b093e3e3e28b329f1b21443e28f789f171bcc5a24f8994762aac42887af1f0f1f145a24f8590aa21443e5878f0f220fb47c1c4231f0310845c34f7f901e0de27bec38510353dee3d78b329edf2a3c50f8f6e9ef3290c55987af16993dd612a8f7504b13dde169890705fd3dd61698f7397060bfa7b8c14f16f13dbe3d78ae29edb18847ad4f6b959a2a2c50d87ae9ed30bec0df84629ecf292c55d87af16a13d9605480a50d8d3d8e3d1883c8f5f3d5433b86750f5e311c41f4f619546006400a801712ed3d7e5188a6d15422b7459a820f070a206c7a489dc9ebb0c544b74f5b8766209a7acc197017a05c40a843a1874220927abc79113c13d5641e8841082e1eba7a9c32b04893d464b789fe9e9f2ed424585570aaa20f27a6c1c710f6234a7a5c1c70a3225744694f49862a30bc65c896f0696385437786f101c6036c1f58f47970236547a2c49f0b9d3d0e28c887512b53d06375896e9e6f1bbc79b4f3f94aa2a245648ac71e7b16b435f86c31976225c46981c702e205dc31a85d112fa262279ac8551e7a26544c9891312ca3cd470a4f3d90aa108421183150d7e1b0c65d81bf16d6117c4ac83e9188e385429b890f126a243431986ef0dda1462636cc6d10a93cee52c8a1d151a21542118421102e3ce64ee89e5185e25944b789970ba218d431986ef0de21afc05b855f16d93cde3788b6c9e6b0ef431a4f33851e1e12798c5e908f617f2797c6af0d620062796c5790b06141a795c29d1d6d3ca607d841106c13c9e1c4804904b13c960d781da9e4733cc03d84b90e693c8614e8ef10f013c7e778877e9e3b02742bf878913d60a7a78dc07300de19ec7134f19808a01042fe4dc58de63712642cc851e2f2d443c68b4a9daf06d40b44c8596a226cc5a54c4d82062aaa5cbc6eb0f1a1c4a533c9c7131626ce37687128f0716e437e84b10bc6299c2ac854b00f21e0c4d9829f0132)) (q (ReplayFast.packedGroup 6 0x18cc31a8ad10296053c0a686151ed6324c5a442b7862a0adc17e86850d161a245908a3114da2a8459a8f6f16623eec5b58e4b113a22cc7e68ac7070603843a58a071b16082c4bf898312a2313c1a483ed1b2a324c3088b131fa3012424c858f09d91d2e344868b0d0a1a042d588050b5e16c43a54fcd8c2a324a3a5ca6d1462369c1028315070603841a5874b122e18446568b130092041c0924fbb8842214c3e187cd1f562cca3a5caa114da28c441185fb0bf21d2c08284c5162601247ca873f024a22fc4d84f9b840a082c6dd4f6f8d0a0c547bc820f070603841a58917187a175c24e8ea316253cfe616834a85fb0c5442887c305fa2c8459a839b1c2e209c59986150c223eac5638b1316623cee1c18b7581c2083c24e834b1866175a17ec8510f8621542108423083e0c5417e8b29148629f455885ad1e6a2b3c088839906f20df4408832b065a010c5ba86131e7a2c6c4ca899312fa24dc4b285cf0c6612743b48b471f562d325bac5fd0bf61354359809904890bf642887c310aa1084211831505fa16b45ba8f3517fe18545658f3f1f5626544c98acd126e25943b486329e6b16b418a838301c2362c4bc8983126a313c31a83bd06912dd61078bff0c2a18445038f3f1586265424e897d0b9d281e1c1892f81c230d46c542fd90a21f0c54f8a2f145a2a74534839b104e18543088ac516220e0c02487c5164e0bf47d58b2485fb215420f820f1e6a201417e89950d8606fc231845f05f60fa412c892f1c290bf610784890e2e126c79d42b7940a265c4ff8965140225f418a83b716ea2ca45208a7d15622cd42d68685126e362c31a86330dd2052c0a7814d0a163dac5a382b7169a3eac3d4883f107a1e1c0c882bd05e219e414f855503e21cd215bc47713fe25945038d5f0df6143c28987631b4e2e046ca8b6b07d6082c17e82b69ed711dc37686f11b4e00344678961038e1b1429c855f0a312dd65008b750d0a2c847b58b310e8a2a845368a31122625f418a8823104a18543088381158e2c4c070834b0692081410583ed1b16175c7bd84991b292dd65ba8b211ed62cc47cd8f6f16653e6e5508a6d146228144cb8a0112260c5464986150c222b1c589838301c20d2c1a4820504160fb47c68d951f3e3dee2d785b117013dae500897d062a3dac4028d8b1ef32b1c7bac6151eb53dae1078a01091227fc4b78f6b0c222f4c5894f6b9226122441383810e2e17341a54b75940225f47b58b751eea16b46c58bff0c2a2b347b78aca9eeb2c945938f6f8e8a3ea25bacbff0c2a18445ba8381070620943a28aca96eb28044be89ff062a3f04502899712ca244c6008f6f0b5a24dc31a8d8b0d861bec0a5814f029a29545ba81c69edf2804489831518022c447cf8a69140a265c7b289ff124628044d58fba9ed728044be8f6b07020e0c41386150c222b145cc8ac29ed7083c50089131c2a0fa43758a0109123f4438a4f3b922623c470a83ed07d63dd23c1c31515ce2b6c56e85ad0d0a1e0c5728ccd10a21f0c79d8ae11f563e7c5714f3b8d0a16b479d4f67822204f23c1cadd0d0a2b6c2d68a59143a2a3418a878315c63d9c4bc89351852243431a863310aa21440a7814d08ee10843e1856b1f56392c57086f110e93d9e7b5882707663d9a7b5c6151ecf174465ec0e115791e0e18a8f9e846b16e43c18235168629c45a08a35154a28dc5538adf165e2cec579820f062a388c59f8385103227744f18cb31972323470a83ed07d61ebc59e86ed1f0a21cc38a868d0d1e1824302878f15922c5444a8d951e4e3f34169889c846b08d47cd8afa954716d443a4235846a1e0c7b38f6f1ef23dec551820f070a0c5440c89dd19720d1c4f28997195a276c61489e3191a16e442a841f084610841de8cbd166e3f4c7b54fd7841e1bac4388cf51fab1c5c5b5854317093f4e1c28315068e0fa4304860515a22c7479382fb08c23e760df86c29ed7259443988050c6932f6107838519720d1c1f4834b0b723f4c30486051eca3e747b580491e4e035412a82fb007611840df8cbd024e392c45981069fa732e41a580d3196617a4246871b1fa31e2c41f4f999966083c37588710e2e150c7b28f898f3e019c4e14f7b96922aac51d87af16892a8e3428a3315463dec59b4f799f12388c7bc4f6f9ece3dbc5734f67846a3d9c56e8f991f9f388c5724fcd8dda0c544b78fc10b6a21d410488cb8506232a7b3c2350f063d9c59b8b490d0a291455a8a811f0a3e267118b529f0b083c3768385103227744ed8cb3197230a438a8f851c293d9e18a85b91ece3e24340868516622cd4376820f0c0e17e441384c5070221cc4d48dbc9f133e244ff8e169f9733747e4c30f0ffd3e267b38f89041e1bb418a8cb3197225bc38b846d1f960d2c05d8fc89f970e046388f929f93083c3768cb30e2e00ac38a87910f1e1e2c65c875b062a16e41db88731c2a181c30483e907da290c5598a7d1562211c44a86771d4e21d418781dd045e0b341528099085e076c2304f8996622d1c3038f89104628044ff8a051356248c4cb8fc90ea22c5a7e4caa914ea28e418a8fbb1f3d3d9e18a85cb070a3d9c3428b3114622a84376820f103227746598cb912de1c5438b8347069602ec3c7879108da0fb446d8d949ecf3d9c3028385062a16e440c89dd1f921bb410788729f9316e43028ea51556) (ReplayFast.packedGroup 6 0x1be46b84fb38b76080c7d98b4f0dfa204c195832d13a612c47d44fb3936a1bcc7c7c76f0a7a1dca4d6c6890d161a045738b53070a206c4ee8cb91ede32cc5228ab515020c545a4820f1ebe0fb479c89db1852278c6468ab51502214c210889d10fa24144a48fc505fe2b4479389ac9d5b2b9c5a98ead16922cac57383851036276c61488550842108c42889dd19723dbc4f2899713c62544491862d156a2a0418a8fb31f1e0d1c1a482051f761f147e98cf516d53f4e46188fb050e0f3405b81529f772154210842310a22ad4540817302ee1f141e686c5050e32ec47d8b6a9f1f2154210842307da3e3a7d9c7c30b762adc52382030696034c3e28b4f0dfa27a43c487810a521eb4396807b0cca17aa7d5c23304a13e3e4288cf5148a2ad45408b6b113a2e1446687c5169e1bf47c78fa98f421cd27c7cf8f16553e6637e87ad0e693e3e24684b70d862c740e3858f1f0b01242764ead96a60e1440d89dd19723dbc4f28997148a2ad45408f5f1f0a0fb47cc4b599d5a2d627c0c6ed0f1e1dba79cc20f0dd621c43e88fd49d5b16ec3318e271d5a3d0c1c28f389e873ab4331884107d220f47a18f5f0f6616ec3318e27155634e27afc20f18aa38527a1c5bb0cc6389c79ccab31a713ab633185bb1c4e3aae5478d38846b021411a8e2316550bf67d08b48846b0edc11a8abb05fa2cb211ac23516b1328616e8ca09d27210441e8eab0ca1365e6e88b2696b328bc54f8d38846b0c541db85bb0cc6210441e82cb05fa01b474f823516b2365a17ec663108220f416585bb1c4e3ab417e87a90f7a01ec0c1818d0caa17ac636c57f1d050bf63318841107a0b2c2dd8e271d5a0bf40c6807b176a19540638ed685fb0b2c2dd86631c4e179c2f5861d0aae12f403d847d1d2508d616583e91c4e181c74f85e3104e034c0c68557070201ec1a48e3d18d9021611a808515fa2bbc5798a2114ba2a4457d8af105fa2be479c8af5102e2bbc5798af10b5a1a144ee89db12ca30a431a863310aa21441e187c312de3eac3b48af69e7316b4342881713ba276c4b28c290c6a21540a6842107863ce217ecaef15e62bc417e8ec99f422bd217ec5ad0d0a2a4452e82fd0ba225e461789351852264c31a86331c2e215442886bf029a15ac21083c30a7221f448689610dde146217ec5ad0d0a297451082fd1d9221541e1863507362624413897d0c22173c24e8aec9d930c7418d85ad140227fc502897d12ca265c2e786330d7e125c24f849d0abe2e046a0c9670b210bf62d686851522297451082fd10aa214421184210736209c30a8611157e2bb406b849d0b9e25e449a890d0c661bbc378856b16d90bf62d68a0113fe28144be893712ca265c2e786ef0de21bb431a86330d7e127c0a7855f1e85021611a808516822b7c17e8b3f070a31546a04ec78f863b226a0cb2315be2cbc1c285ad16863d7c6a08d779aee206a6a0cb2f0d1e1a345918adf1a822cec1c285ad01b62a9451a8a71062a206c4ee89db185e25bc61485cf0dd212342378d71167a1ea45fd8ec70e6935c637d8da71ae22daa7afcb23165e2b7c7b78385154a28d45388b43062a3d7c1a483ed1e8d3d7e5918b2f15be3dbc1c28aa5146a29c45a180e31e8f16b440d89dd13b630bc4b28c290b9e18d4319885510a2053429d856b1f0135c621087cd10a535061c285ad154a28d45388315041e20644ee8c2f197225bc7b7834b0dde1bc407180db1e8d0bf611a808516462cbc2d68adf0f060bf261acd71122d24be7ba8ac88f070e041c188270c2a2b2217ec2fd1f422cea17ecadf062a083c1cd88270c2a3504564849d01c230d42e74085862a08d40428a49150a2ae45748b57165a2ce42d682fd16aa0e1440d89dd13ca30bc65c896512de265c6c585d10b9e3dbc37480e301b611bc3c18687125e2d2c7af8e1507d22fec5a886fb10ee2e044698f8f1b293d7e24682030f661cd2497c20f1e911e0e23786330d7e14ec2af8d9512ae2e0437d851885fb2cb42d68ae915722a14524831505fa2d2c7e68ad3070603844978d8b0f06080c4bc89830d02243445f86e91926184458f8049024a04143a28733178e170c23d86008f0716b418a892f1b1608141058979185e24d448689930c6a18cc35f814b029e11dc29c8b7885fb0c541078a07056f3dd45694085846a1e0c15b8385010a1a143458689164228c45368aa1166e3d7c598881b13ba278c4ed89e5185e32e44da8c8d1852265c7dd8b6b1c962274466890505fa3dbc6c585cf0ba2038c5c28f8f8a7e3eda7b7c3851ed70c547d942fd911e2c845508a6d14620e1418a88050b5e16c443a82050696385407180e107d6071c5c286c90b16163c29c8b13009a0bfc3a3824f1f523ee40f38b330f861dca042c783070a0bf440d89dd13b62794614899710a202147af8b31166e1f0c7d58f8e9ebf0e1440d89dd197232cc40a8315041e3d7c79ac34b0e9720142e68716810b215421084231eca21444b28c2f062a16b479a8f3d12de18cc2e785d10d86001404287690a76038c7a542fd8f060e145908b2b103627744ed8cb319722594614885510a21d2c17e8b248e971f0c7d587c5164d0bf61c2820f1c2a0fa41de883f0f1618d44028714856f0adc5958b3716a61a1417e88551e6a3dd456842fd8d0a16b45228a81062a28044ff8a0512fa24dc4b289971b16)))) (q (q (q (ReplayFast.packedGroup 6 0xf1c42a885303420b7434086890b822dac4618a071a62048c58e81050c2217ea503c1a1038a054c2d88a06817b02f40834f69883e0e6c1c18c0b0ea22c740248d311ed209627a6c2fd1e993f9637e87309e9b0e0c07083150696245c6568915191a0fa41c1839b104e184458e80491a6209640df82fb08c93d260708383148a2ad454083150c5a363c4ee89db197230a45ac8f6b069608147fa424f83ee0a7a0f5cae703d60e1412742fd841e0bf20f5c62d15ce07ac127cf7516a507ae40d89dd1972046c5228ab515023f9c70a8a45156a206c4ee8cb91ed62a0408d8fe71ffe108421189db185227944cb8b591e9a1a2444e8d9511163f941cc841f13c63234617831507d23d244b7845d03d60bec12785cf093201327f3c81b13ba32e47b58b5913ca265c4ed8c29040a3fb47f384230842213c7a64f49900a206c4ee8cb91ed62d644f2899713b630a408d8a45156a2a0418a8fff083e108c21083bb1e9a1a241cc81111fca0df411988a2810708d404280831e91322e1a586ed19153d2655d8a4b1a71020e04189ac8b1f2b841c38abd0d02170408885fb0c262b6424e881713ba32cc61785cf0bae20141a18bd28107163c04183851ff5163e04183150c5a26b47f78ffb103627744f189db13ca32e46468c29132e30045ac8f6b069603847a48ff11fe63ffc21184211e9a1a2444e888b119a24146ca81c70d92163c02682ff04b13d367a681c70d853ffe18a881b13ba32e41a580e101b63dac5ac8c0113ca265c4ed8c2913c63234491885310aa1a2c3448ff71fca22745b5888b119a24146ca88c3038e054c36483cf0b1e079c02682ff049d3d2618a8cb918023ff47a48037007609527fec0a3014e09627fdcab3148634e27fcc49d0b9e20145e94ff785ae0b841284fef8c5a00a4107820504163fbc40d89dd13b632e46148b591fe23fcc7facfe71fda213c211842119ea3f9640d89dd185e3f927f9ca0d149e34cc53a4fed9036276c61488550d121a2c42989dd19722d644918c2f040a00a418a8fec9fe328540508d3315513fb67ee8fed0b5e173c237c46f12dd3fb643b8875118e392c0a98fec9fdf290c5598d33168d3fb616e83ce9fd7206c4ee8c2f1aee175c7bd849f1b29210e421865107d205141e44fe9913a365424f85d69fcf206c4ee8cb916b2276c6148c2f10a2214c345868908423f9644e8e4b1b2a124c7ee88749e9332e46598315041e3cd47a44fdd8b62036c6bb44938b5e124c2e74fdb891a1cd27a6c8cd113a38f665d86be810726b404183831c323f8c69c4e199c322a2a26dc4db0d8d35763148bfe810726b40418fdb1e9a39dc18a8e3d0f1634e47ba8a1b01c2281c1a588051ab93d3618a883f107a10540998b931e9a3e8451d4fdb8406083c7ee8e3d9fb239dc69c4083935a0c5404186811fca3f6c429841f1c7a3fac1cd8c0b1fce3fa40ca874514753f9e41f883d1fce10540188b929fd70c547a6878b1fd624545cd88709fd70c5470a834b07d20384420839b08ba0b147f18b929e9b20fc41e8f4d082a245c5c98c3d001e0044009839b104e18543088a1b137a03847efc49d0bad3f6e50089131c2a0fa4420883f02663f6c50089131c2a0fa441f878b108204cc2448315180227fc69c8a0d142a3f7a7f2c0830d0226b418a8203041e3f94429841f1c7a0e6c6058fe71fd23f640ca4fe990761fcc22e4fe7873620fc41e8f4d082a24545c98ba5006628ec39a880f0dfa0ddc51f82331b893f964d6820f01061a0418a8a0113fe244c4918f4d1fb234e409988410b820fa432881451c7a0f227a6c83f107a0fa420a813306922e4c0708fe2832b17047494083935a0c544288a0113fe12244898c011ed63d3403e8083032a38541a583e901c2210441f81330f163f7c7f08d331fc73dd450d4fe19eea2b2a7efc715100a3d220cac42310a20c54502899713fe248c101820f1fba3f7c42083e9079206543614fdf841e04cc7ed4fdd907a04cc7ef4f4d935a2144500891316b20c546008fdd1c7a3f8470a834b07d2210441f86691e993f86101820f1fbe3f6e7f08841082e3f6a7f0c6691fb53f7e41f883d082a2e4c0198b5b14753f7631689ad10a228044ff892312262d6418a8c011fbe0fa470a83490792083c10280db02a6231420a84171fba293c0998aab10ea20f47d987a9155d3f767f08205041e080c5008913062a30040198a0d147621d42d789371fba1ba439a4fe199ba2e4c41e4fdf935a2144500891316b20c546008841107e04cc3348fdd06963d36070878b140a265c50084891fb61c6c24f8f651e9a1b0a7eec20f1fb733747ecc7b314753ece2d786f9126d3aae38282930f012d6618a83ed01c60d224d6ca1f1d5508d6042823516b226b45ab4ead835e1182735c019002a010a4d6cead165626b4344868b0d0239ac7d94fd5869205cc1e44e6b8f862cac2dd87c5169e1bf4409832b065a274c2988e6a9f77012412b4fb395ce2d4c59583851036277465c8f6f13b630a44f18ba5124618b45228ab515020c54429842116d63f145688fb3068e0d2410280d501ba3f4c6d386f912de11cc39c411d823a095a7d9cb2b1f8a2b4455a8a8110a610845b58ae716a632e47b789b5070a16ec52283150c5a0fb41dd8b851f660d2c06a8fbb169e1bf4409832b065a274c2338da711ba1bdc4b74fbb9f1e) (ReplayFast.packedGroup 6 0x27b445c8913124230a470a8f6b06920f241e3885310aa081405b82dd0d16054c46288c7115622cc47f80e7020e0a1c3b5893711ae001481c80a50146049a7e7cfcf206a40aa7eaceed13e627b448989211fa940ae5348a9d0c5a0c54815903b207b40e4800d00110a940ee7768cd91dd140e6344868b062a0fbc71889f313da244c4908c2906920f241e3885301aa32827e7d009165105de17e808302ee2b6c8058fcea06f27dc4cb86c29feb1824634417785fa020c7fa8e2302ee40d61c1902aa0672e1471e8b6aa0631e64817cfa116493fd604183b705fa05dc1c28b2907062b3c2868ab114fa0e042108423083e20bc7e9ce3113da27dc61489971ffd31a6088837918d20df4195832d0bc611ec021450d8d023f120bbcff502ee388c54e4177883e18b481788b911e205dc2868039006e00ec093839b037e118c17d82568a1b0fbc18a8913069203547748e15040a3dac6008e3113ea27b44fb89b9124230a44cb850d10a21084211831507de38f45b587c51fa514362108423062a0fbc344884f1c962dac43a8b851fa614343c986f90ed940a61cd8dfa82ef244c1f78315069218b471889f7132e40b481881770d861a047119028a06338c44fb899713da30a44908421084638f41f789131c2a081418a83491ed6225c5b588ad1fa6039c05d86f3126d40be4f98e308003009c0128001024940b65348f6d14a940ae7ba8ac4a053230c5624ff59c6227cc6528ff510362ac27face3113e6244c4fb899713da30a449089f5137232944d58ff4a04f12dc39b5025822204fa7fac3ef062a0d2440d90251dd205dc56786c307323fd2812c81b16520fbc70a8205062a0d247b58c010c5a29f42108423062a0fbc71e8e4b16d62e147e987931c2e29f4340884f1f8a2b3c06a88750df214343b6502389da2a62810c917195a049280fcc551801407625b85e2a03738547b59019840a2de2806c4b10bc53f8646381528f07001c00585b68b1f31547b742fd81060bf457482b78b1e0e141c182b716a9163e71889f3194a244c18a83ef10360d245288b5501c22d2c7e68ad285fb020c7f0858f15be0bf48068783062a0fbc80d88552032280280dc31507de06841e489252033244c1a48a5101c22cec7e68ac8a01b40343e8900110a5403617e8adf154a29c431687831e26328c800d00313fd3c4e1f78897118e38c418a89f313da244c490901907910bf656f831507de2cfc1c28f5f16763c4c4ee89db18ea248c6148835078e214c3c5876104f61f0c17e87811679163e18a83ef1c6227b44908c2907920f1c429885505ba163c71889ed18522154344868b10a60fbc18a8921078e0b741e489f7132e27cc489897d0c5a33ec8099001151a296444b8b6b118e054c071834d0ba207847a6500192fa404c42a86890d161a0442982dd122618b418a90010706230c5448a552019405e071834ca01b225c5b588c7202d40064be901310aa1a2c340885305ba244c18a8e1516b23dac1a4820501c24034461c5c10c2a3f0a2c7c6890d1638c44f98ca5122625f4316831507de40045468a5915ca22745b5881b11be230c80981530b1e01840718709069a078410a50018c5a400280cc31516b20d2406d8152a00338c44f9891312fa0c541f78cfb20020e1453e8ab116d6230c809901782a6038c1a685d1040a3d32809c5b101b61742800ce3113e625f467d89f7132e27b46148ca512260c541f7881b1c2a2d647b5834914fa2ac410280db1e913f8604190011fc22b7c3c19012a02b1bac7045013862a0fbc7ba8ac901c20d24807cc4f13f238c27f0c421084618b41f78e3113e627b44fb897d1172244c4908c29132e403c7f0839b14b228745468815062a38f444e8b6b1c96246c46188b3071a03846c5834d0bae16c47a6810703c208241e68ae102a637ec0e28ad90d9213840904fe194b22874546842108460c5470a8b590692036c0708c291fc208241088f4890571d4441550118f2e2de2807d00f070638c44fb899713da30a44f9891312fa12242108423062a0fbc67d8e3d1eea2a2452a8b6b1f422b2c107834d01b607ac3a589369fc3302c3a28fe0a01f38c44fb899713da30a44f9891312fa1084211831507de300470a8b591ed60d2410280db01c23dd4806ca8914aa3d22800d00115ca402e7238e30a003400459f9009870a401e40d900593ba400e63a8e30a0031084211841f105e0edc71889f313da27dc4d58c29132e3da41c08385070629f45588acf1fea3ffe36188510d7e06fc2b2845f08c6227416188cd083a05bc0e34ff5883e1a0442785c102220df43008233098a1d027b4ce3113ee265c4f68c2913e63294489897d0842108c18a83ef1c2a2d647b58c010692081406d881b14fa2ac47a4c0851c7b1a2471e4085913a3da45b54083810a020c7a447bf908220fc3df8b9281b322745b58f4d1aee173c24f84971b2a03646d34ff3893a13a27f8cf4d1cd13fbe3758bd29e933d2457d4fed913a2dac7f38f4d1aed3f9e06f80d71ed336542498da69e932a4c5118d38940f25645b541eb8de21bbc6d34083810a020c0f58b4085fb1bf411ac7c5167907ae5538a371a71020e042823501062b9c5ab81eb15a23d245a982fd140d3d362d785b11b4d281e0708315070618b47a48b531e9a0d2448b8cad121e30a44908915191a2ad45408f690792)) (q (ReplayFast.packedGroup 6 0x294a08ecaf315aa24bc57c811d140227fc502848912fa31d44cb8837106624147f383e907e20fcc81d411d925e2be456a811d18aa2bcc5488a5d1bf627cc4fb89f9091225f44a789971c7a048442988551f421a2c3e88af51ef2227438c896700c6037c0e285d70d9212742c841219c7a29742118a910842392c4598b6b117225f42448a211d923d2c1f980df038a17440be880510123d341e280bd0242093412588c89bf72b54579892f15f224147f3885498ab24bc62a8af8925f04745798ad5071237ec6668af315222974510885310aa1a2c40b89dd13ca31d44cb883710660fc41f9892e9f6f151c2d44dfb9c8e294e210842315222974510883710660fc41f98d15132a2804249411d95e62b5408e8af91f9a3ffc4f989ed13f212244be88b9129e30a4429885519461a044618abf15e61a2c5488a5d15aa1f4472588b31f422bd47bc8fb70e332bcc3458ad514a62a4452e8a2107361f445b58719170a2bd46fd8fd115d93ffe5798ad5023a2be47e6883710660fa41f883f31ffe21545008a05091225f44cb903b94422a4435f8541170a25a436181bf14ba0e6c22f842f086240d42ae8fa115ea0bf42c850359526005400c801713313ffe5798ad5023a2be47e68fe694a72bcc2e086890d161e2c5488a5d14421f0c3e88b6b170a1e5c3c98af515ee1d1437e8a5310253f9e57986890d1620cc41b83f307e22a4452e8a2107360adc5c28b6b0fa2214c500848912fa3e845488a5d14422bd417e8aed1fa718444154fcd95aa24144f989ed13ee27e4244897d117230a44cb8c551c7a297421084231522392c4598ec91e963ede1f980df038a05f405e81229d933b247bcc20d0f322f427a5ca5d15222dac5108b85056e3b2438ccb6b170a22747f4849f01ae3f9c0f582070e3131567ba8abe920b0e6c2108423083e2a4452e8a21106e20cc1f483f107e6117c0df82b7170a2dac34486c3132230a467a42b78f2e3b2208ecaf315222974510881b13ba278c4ed89e5185e31d45d28c29132e20dc4198e3d07e20fcc15b885310aa1a2c62a87d1103627944cb89e3191a27746178b6b113a3fb45c28905000e002c2a0854305fe1b242eb8f950239315640d89db1852277461789e3174a27944cb8c75106638f441b83f107e60adc42a868b10a62a4452e8a21125f1f44249ce3d113a40cc46685411f6d0bf67fc849d0f2e081c6dd85ce856f2a4452e8a21084610845b58b85092615042a186bf0b9e213c40285b11f2a1cea002c083000a2ba415b8b2d208a2ba471889f3194a244c5288b4b10363e845aa41c788ee1b0c35f81c70abe233462a86fb1701001600283b7010620bc16e838105fa2b7c5468a5915ba3da4718841f084610844f989ed13ee25f46148997125e2b6c81a8adf15ba1a1452c8a8d07020e1c7ff492f8d0a0e042d68d8b1ffd0bf616e800501060e141c182fd125e3da47bc8b3485fb0b741c1838505fa24be4978b3e85fb0b741c183850702001404182fd1c460b741c083850706020c00282fd1faa1084211841f076e20bc53e8ab11fa50bf62108423083e0edc41782fd1c6227cc4f689f7126a30a44cb8f790d0a21447a58a9d14d23ffa7a5c68512fa108c18a85ad126e18cc31a856b0ed211dc0a58c558b9e1b0c35f853f1e950bf62108423062a2ca459a8a7d156216b43428e3113e627b44fb8937126a30a44cb86330c6a21442b5876908ee052c43e889712c2234c28c81c70a721b1216ec005062a020c1f782dd15be2a3450e8a5915ba1a147b48e31084610844f989ed1226329449a8c291c2a0d24428881b15ca0e6c17e8c7115b50bf62d680db126e18cc0f282fc85bb020c16e8c55167e3c4e71889f3194a2f5a3b5c9dd17ad0b76002808305ba3da4802881b166a403c7b48aa114da1dac5288b311f9a40f456342dd85ba388c2108423083e0c541f7882f076e3c4c71889f313da27dc4898ca5126a30a44cb8c011c2a3dac1a48205103629f4558904b20760354826504f8b7217a2826c6851c7a1afc5b58b851b4e14e42d98632a0972ac453e8685159e41261cc8ffe9e930e647da4f13a00e2cd216ec31507de3d247b48a6d15422c8471889ed124230a41e3885310aa328c16e868b1e253da634290009e933da47a48e3113e6244c528902e9e930c541f78e3113e627b44fb8913126a30a44cb8c011c2a2d647b58349040a036c7a486850b5a214431989370ad61da423b90470a3225840338a4d0019411e29c86be9e93036c71889f7132e27b461489f312fa10842118a6d15423d227b4cf692087401c59442fd8ad611dc5b6400585fa00145748b2d208641161c2838316aa3db4569504385fa00145968ae90106401c5aa8e3113e6244c5288fb11695410616f82d504ad32860d18199024d001617e8083000a328456f503f92262492650cb2319420e141c18b3f1f9f3db45644ca1a00e2cfc62acc0b1c6227cc4898a510e8a2cea0bbcc550691001617e862d010605dc0028adb19420e047e788551402329440b9034a073005c4c34fcf87023f3c81acc7115c93f3e1c3850d15793286800876b14b22a3418a83ef0d161a2471889f313da244c4908c2906920f241e38853016e3282002cfcf000a0e141c18fd5200140ae00b89cc9fab388c47fc50d159d0016002876b862a0fbc7ea40058c5a0c541f78e3113e6) (ReplayFast.packedGroup 6 0x25446148cad20ce225c04588d31216072417f8129068a3c9a0cac195142a028455a8c7d153906561c2841f000a06547af83c516562a7c5178b250f6641a43aec8471d360c3c23086d91c8a1ffa1e2c41f000a0edc3ae879b148e0f1456881d90732118c161841d0cde31a21e2c3851ebe2d2455b8a810842108c35a811b00a6165458e8049103227744f189db13ca32e44a88c29195a071c42883c5112e22d44698a528f3741ec3658c7c8ebb107c3ae90710ed341cc568475d9efa046c1c28f5f062a27744f189db19722544614834910a2034c3e19071148e2adc5a480530b7216542f385e9163a19bc335848d009213b46798d4900f516562d38bfc832b0c541f4851d0a8a366c0ca4545870a407a28eca8120e229a2252c4610fea1b9a0cacf7d094a28044288989077a0fb41c2831513ba32e40ca87cf049622a431a85b50b66039c2498da6832b277465984a5140221443e2842108460fac1f683e9070a3f5c0ca84d91baa29ac83a8ad0894b12947be4195832a429c2a2851c894b28044c483bb077a108c18a89db094a16541258635100a16d42d98da7040a3e544514595940233d2252c85107d60fb41f4842108461ad40ca87cf04963e0c43e8897127625644b8896d116a234c0e490a910a20fac1c28423062a1ad42524545908e3d0c3d98b308a3b2cdc5a49065163912964ee8cb90696083c4f28cad13c634c40918595020e002406084a512de14743ae87690a8914763cd851d0a8942a606990a8832b2cac54f8a2f16421a4c0ca50ad85fe09426eac6cb1ba942ae45888cf020e072409150a9a14e229c4208b36a14f19b432c8b36a14b03846c790a397520d22850c1e105520a1a84fccaf024542760f2821498d316e4634502181c20492625c027004a312c60090211431426e0ec8f66a13327b449a8632924f249c4fc4f6787323d9a84bcc3d127142560ec86e0a1271bd44b7509189de11ec25e48a78b7619642f34691914e1a426ead0911baa2cca848cb8f10821974519508f94762e3c5a24c339866174a7aac8cf03912e3e7aa8673171d423634f869b1cd5422e5cd8902a113180c2dc8d4d20f217ec843c11701f9421601b803b14ea083c12a508381c234c2840c0ad016204cc3714c818f7a320283fcffd041e2aa283ecac520e707641cc845ea0d741ac37e87a9006200cc39a46cb8d9641ca83dc02f006628bc33685ec8d9702b405886cb0dcd41e633690778b72179a529c1c914a541d60ec860f1c01065632e8194971f3d545c784151d3541ce05680b10dc941c63368840a0df096412a82d305fd41b6033896ca02f0c541f69016a0d72fec834c4171a95419e65d856d09d5419632c85bb2039418e1f988368e330cac38c4fbd932a25147de506185ae0b8412b505f98222f0a82ec7951069416e2e090598c263f0a82bc6f7046e1cea82ac47d20a7152425e4e1d9c3a1b2281bd0371c6141460df904d932e1b12825c88f112941262dc86050bc5411649e84a0a07b152432a4d678706359a66cccd9069135fe3e784c91afe33d281dc4b70bd13ffe67b85e89fcf009c014834c9fa324d44c84fcd8706071c7b58b84917322e43264f4b8f421cba79ecda704953cde39a89e90f0d3b2619688129bf72d343768b469b3732947be4c5586562ebe382881294a70124698812701aa041a497c32b175d24160a586349193012427448b9836a1952459c10502491c6612183768b1f060406380fc8abf1ea44224493840a0d2a0e3c31507da366a090c5c11f8504761c2881b17522d62041c3850b1d0016041800515fa047457781211c462b5457c8ccd15f22bcc5788685105e0edc42a84230842071c4f989f7194a265c15b8855083e2a4452e8af320922afa0e3caf315e21a1442a842108462be45488a5d144220cc41b82b507e6071c1c48bd7198a09320e3caf91522297451081c715e511de1f8883505560f1a125c42308422daa090c00501062bf41258120878b32ec2b784ea849704747118aee824300140908a01194a092a15bc3891035092e40b8af88243001457c808315fa04745778a9114ba28845798ad502420e2440d89dd13ca329463a899704962514126c8550842108c41b88330d7e38f41f88541170d092e344868b15aa0e2440d89e5132e278c4a889dd18ea2a4452e8a21106e20cc1f483f107e61e2c12588530f861f445b58b850a821e5c3c9854315ea2bdc37e878113d21cc43a38f8515d9092e3c586890d1616ec5488a5d14420edc20f842116d62e142a087970f261b2457a8af7037e1bf4230881306120c3c195832d053e2dfc4cc412195f2391c57c811d15de2a4452e8a2115e620dc41983f107e6048442a84230842071e6fc84928243143455f411d952228845798ad5023a2bc434285ad02422be40e38a0113fe281463a8965132e20cc41b86350c660ad429e83f3077e019c49b896108ee1d8c28c855f0d7d071e57885ad15e61a145488a5d14422154428842308423e8457a81c7106620dc15a82b707e60ef45c2863516d624d44c88e3c838f27cc4f689350c6a18cc0a783c30ad63cdc49b41218b5a1a145488a5d1442092c0908a0113fe28144be8c7512ca265c41b86350c660fcc0a7814d077e071c49b424b8b5a1a141c4881b1aee277406f8c751e8e0fc441b41218d0a215421084231522297479e899318ea))) (q (q (ReplayFast.packedGroup 6 0x27f62dd88a70cb2163c32889fd0ca9375684587129b37089c3d687ab06be0d8c0c6807a9ae32a9c00b801513a12dde1048b769a9b0fd4690c7991069337e378831712dd32461ca8376991700f45c2879a986b0fbc5e7cc350691253e1d28c7a8f3715b40d38b6a8e53035418c83488b2b179c2f48191192112967948bce878b1ca4395855a877b0e0c18a85a7078a0ef407084a5041e0d2c4878917189e30a461e89e710aa1a0436e8f7d0ba22d4c2d6865d166912963658b47169228ec7be89db1852215442986810f861b746a68fcb1d350ef62d386cb070612945958b29145e2c94107881913ba276c6598c2918d2215442986810f861b741de87fe894b169c1c183150b2a3dac0e3879b129e12948388a80929f1b2c5a48a3b0cda211c66f86e68f370fa470a820f0f362d222cac90f189e30a44f388551efa1a045a9866d0db912962d38c0120e22ad45a98f7d13ba276c6598c2910aa214c65186810dba429c3478f38878b169c36587470b2a14242468033096a0f145a98b2b01c23df467c89dc878b1ecc6238847077a200a02bc3c5000a015c80484a50c1e2b3a49dc01700320102252c3ef062a24ec3018b2880af253c00283b7078a20bc25286cb07de107c6908057191534866b8894f800a0edc1e2882f094a1b2c20f894f1a42015c5674d4b83b2050a4a7c3c507de0c5449d8005078a1b2c08d805307060fbc18a8d211652165458d80491c6227cc489894f17b20d2410280d301aa352a6cbc68d19e9352e5588a7d148216e42f4848d09d213242638f3c894b107c00284a51a9634861c290070789129625283c507de0c5449dd00f1acd12961e2800512761292645cacf15960e147af493b883e24ec301907c9277180c64544a5800a0f141f7841f094a35c449d8d211ebe352a6b8c3c50706403c5288f13168d129600283c5083e12946908f131a9741cc5674d2187020e1422f81d9159d12961e28383094a3c4c52144a5878a403c2524a338b3e3482252c0050d96046c0298383078a0fbc20f831517b23f9c1a48203040a034c06a8a33191612946a585e70bd219bc335807b061e118436786d90ffe39642c28cf69a9716e464544a58d9633cc33784a499170e0c8214a338d96108c20f85a70e8e16542838a9d14d2322c3c587a119e612945198835164e197c0eb89f313da2c843728937126a30a434086f90c6621442b58d709917200c3fc87310612161437e87e2946729a454e86cb083e1e2c3d08cf3094a20d4593865f03ae27b459086e5185216cc3408da710a21f2c12543c5800a047404141958c322ffa08ec60d17fd020e18a8005032a0f141f4808316a60e143018b2b214a183c568408387d20c5404184171f262ca408e8b47041e2acc5218d39171e2cd45a685ad0dda24344cd890f1ace2b3c3128a0997a62c6a08ecab31486352a041c3e9062a0e147be8f5f13ba32e41a48a0901c2020c3078aca810728243d98385062a0fa47be89dd19720d2406d811d068e08146008c2f010610842118415107a19744bd8e9b141a28545198f470d1a02125fec0a90146408a504c3e9070a3d7c50486031649282652387698cda19c432e897b145e311a3aec091011e1f8c72943c58846107c18a86b5078a2a045228b530ed20e147be89dd13ca32e465681c70c062cac070875c878b107c18a83c50c062ff459443c594120f1420f88410dae19744bd8461061e3a6c6028a3a98d31e2c3d18d969413107c420866d0dae19744bd8a2f08c20ef61878e9a832b107c18a8005032a0ef45218ab316a62ff41f48c470ce216943dc86dd0dce1a0422b81d90ffe2b3c3e18a091acd2ff68398acf01c20e0c5598a431a722e3c59a8b4d0b5a30145a3820f19150ef620f8315076e0e141de83e9214a2ff455b8ad100af07641cc8463058610740c8818d0dce050c2d3805697fb0c541c283e9214a3d7c63486cb14762b2c20a8bfd03b23a6c6a4c5a50dcd31a63658315070a0fa48528a470ce22ff6623802d005e286c529c1d90732050a523c7b310790ef61c2841f062a0ef47af90a50ed2301449dd07315950ef61c28423083e0c5435a83ed077a2a04522876901c23df44ee89e5197232b43aec34b040a03847ee8d771e9a42aa252c4a519e50ef61e283bc894b075c25243c5870a0c54107881913ba32cc65c834b0e963d021dec6cb077a0fac1f683c5180a28e453a8a3b1552423c69c8b310b5a1a347c1850f0c72366c4c44545861e11821e2c3851efa0ef420f89dd12ca210432e851d16621ecc1e2451d8b5a18d21e2ca330eb906560ca8a4315662d4c63e8b28832b00141c281950d020f145958a9f145e353428e8f5f1a962c9228ecb2b070a0fb41f583bb0a3a2c9440c89dd136a28bc54f8a2d14d22a744278d39171e2c84593868d1f023e0a28eca2f153e28b45348a9d070a108c8358d33164e2c843468f96878b0e141e28f5f0f362d2440c8ab515021a041c2842108460c5435a89dd13ca32e4656834901a6229c59b868d112e22d446985b91f8a17a456884b7038e294c58e43c5870a1084211841f062a0fa41f683eb0a3a15141e2820f103227744f18cb9191a0d2c7fe90710ed2035418a8cb90696034c4538b370d1a092c0f585b910e50f161f4851d070a1ad48388ab5156e2d243b4811b00a6165458e80491032278c4ed89e5191a) (ReplayFast.packedGroup 6 0x16bc2d88cb31b12299c38a8db30b9a3c141cb8a1e9e0b0e0450a8a0d00260044011800f1b92081c1068a231fd6369c1d28969131a16440e286c89dc7203c01980130022003c64ac0310e6a0b763c587b31066274a039c0130022003c683881b139901c60098011001e341c4e6836f07020c4c50a8a0d004630a464a807113a6198c854866d12ee21544288a3705c601cc3c5883b1fb21e8c51f881b0dda1f2c4ee89e5121a32cc7e089970b6a1b0c0df819908c22dac1888da7130e081c38a4073802600440078849070220fc76d8351144e26641cb82dc80e32f5461488111d4a004c008800f1a0e27341b78381101e00cc018882f103627744f189e5194a31d46468cad132e20cc41b878b056a1cd451d878d0f2e271c0398ee310a2180c340880f006600c439a8a3b10223a940098011001e0dbc1c08a15004601c43eb86050c121bac39d84d7131a1ce416f8601191604140bc817b02453b8e61488111d4a28545068023109e0b8c3018a370d8638f44a28199170d01ce4088ea510a61f0c3018071901e1e043bf803300621cd451d88111d4a0dbc0098011001e341c4e6807100e63c6c29786050c1228ac2d4898d0ffe1fe417d826d0612261c14f8f270646083c4cc4c9590223a940098011001e341c4e6836f0702203c01980730062107c226885510a642a43e189d31036277463a88330f161cd43ff87fb14761b5427e878d1e3616a478289c686df004c008800f1a0e2734190899917ce292c1b789d310ca205c4ee8c751c6241f21b7c0110026003c190836f00422f9c5258d07139a00cc01788110bd642a43368a3710d2205c4ed89e51852265c42a86c3083e06fc231845f0622100c0028a2697cf10cc42e885f0fba1f6c358809e950f24341c38be686df0dbc5258a870866217442f87dd0fb61fa4771809e950f0dbc52585cb150e01bc039883d192a10cc694885d21621f7433c86ad013d2a1e543880f006600c439a8a3b06de292c008800f00260c844cc8d07139a01c403789d320220e1450f8311065210cc20e845ca023004c008800f1a0e27341898a15141a00b40118031103a27744f18cb319722e941a38349041e082410880db01c6287c188908b0eaa09bc5158233093a1bac39f8713098e4042543c36f149600440078013064226641f4883f13a60fbc4c2842d087e217442f845f0fb606bc04f436f802600440078d07139a0c844cc8313101e00cc0188a8710ca274c1b78987070a42dc39a883f14760fa410790b997ca0d1a85bc0130022003c68389cd0f161e8c51f8fd9216b0e1410790b38dda3fe6611871486df004c008800f1a0e27345438869146e21944e983211332203c038802d00620c44845875504de1d24515823314761274375836f103a27744f18cb3174a1c4c6e2873b0f16271c3e187811db60bb414f436f802600440078d07139a0e1c50d836f1cf307642314a87802600440078d07139a0c844cc880f00e200b401890b313ba278c6598ba5150e0e1450f831121161d54194826f0e9228ac1198241147612743758dc50e760a7c3898e79138d2a1e008800f002642cc4f18ba513ba32cc4078071005a00c45438ff90e920c443aa8a3b04de28ac119849d0dd6371439d8713138e1f0c3c5878105da0ca414f4ff98022003c0098321133242cc4ee8cb918ea0c4c40780330062261c7fc83e9068e083c51d87350f161ecc41a89d29ff3004400780130642266485989dd13c6323454389871ff227946568cb9062611940df90b5131a0384698834b137a083c3a38a3aa16b004400780130642266485989dd13c6323454389871ff2119442490b69ff332e46178cb30626203c5068033004600c417d87f30e6a28ec107834b04b2038406d874b12de07ac4468ff900992a1e008800f00260c844cc90b313ba32e4189880f005e00b45438a3b2116261c107834706960fa40708a1b216a076422f8371027142d60098011001e212485a8998a16f076485ac2dd20f9422e0168031211542ce0098011001e341c40b89cc9b93083c6e48818992b01bc0398bad192a1aac33c50b190ba217c3ee87db215f1a8c04f50aba14a2632854c811006600bc0098011001e17ac331866d12ee1a1451b50718fba41c2683cd0720f5429e3068c6ea11f3dec46f8212a0e71bbc3788b809867083c6194cf999f226a2619c49d17a60d2c4028c32a03f004c008800f0ea637bc4c34c319862175a683c0130022003c6839073203e28bc8548a3b214e341c1898fe301c2423a854c7451a0d423e24e85d71306313c1a5820f211d429e8538381104d4096017802d2049429e68380130022003c30a898d0706423e3a98a1e9a0f341c633880f150e28ec80f8a2f145612748478917187a175c80f90a7145d423e80f8a2f211e429e07083a11435423e4078a8714760c4c01680310696083c50f83b121170c4413c507d8652261283dc321144541ce3a889bca0e31f6c04f50698dd6381a833c49f092e2de2832c90d13d9410e2bf8654a04700bc01681cd021a04e280fc8110c0e3a927f3c60320ed37461088dd08f5b1eb43d5807a9faf03e41b04fcb80ee01d43e04f978ea2142220cc419083601ea686c83f107a1cc40c88d0c9f2716b46c54f8182be19527a3c3e1057a0f9a7a1c2d903ce0a1279ec2270e613c4e24489131ca71c54722c807068d)) (q (ReplayFast.packedGroup 6 0xb746f78a3aa22b124437787169a13041468451118b3e1fe2887c4c709d1408e40f8ebf9d7e27cc4f68ca51852205c521910f204643341c090c0a21f0044007801307023afc4f98ca5102e290c5418999131a0e0c8708a1ea21b185481250c1a21a28da811c381221d3afe008800f00260e04541899900e24304525843306f2408c4c68383143e3afc8885023870201c4219837720464444889c85d0022441a888c38100e210cc1bb824110be2174885c587013d430688590c11486109c51388490022003c0098381150626644128753130e0e0c50d90cd0009442e008800f00260e04541899900e20de4888910b130d44468608a430ea60e04845510b8706044450d50f78d02217a541c0711505430640b90f7146e442c50d89db185243041c08011001e004c0188071005e0d744cc8385143e3474886d02300de004c008800f083e10cc213842f149605a404f885510a61a144bb8c870f8a28fa860d10b14360e040098011001e44344cc8385143e443c0168031089243041ba826ea21f01c47da510d87d2004c008800f216220dc4e9510b870201c401780130022003c0188387144642c41ae91019c66274a87bc38100e200bc0098011001e00c487b898d070e43ee1b18a22a1ef00b483a4d4b8c4a352a86dc64d0b0e1dfa855c199033621527d4c3990ed3044464b44478222183c60442dd802600440078fa1139a0b7422389d321ee219452584331f51111e0098011001e3e844e682dd00e228545068033004600c486d87b3130e1cd439b90ab0dd21d1c41e883f14560fa487d91010806111c4cc8a27103a0c544ee89e313b632e4491896f174a30a41a480bb0e761ce411984c709920ddc7ca841f08660f2452581a110ad111e1f48013001e00444c390ab21f6100c1cc84471332289c4c68fa9103a0c5452589dd10d232e451b8d670ed14426179824485bb0b747d08a42a20f0bd412251058732076422d510384660dfa87fc31912dd3ea6038801110ba217c83887dd03723256122837e85bb004c008800f21ee261c8558033006220644ee89e313b627945d28c29195a3ea464a86e9101a1ce439d82dd0e6e1d1c51584c7099243fc20f843310a6292a87fc2330022003c00990fb133201c450a8a0d006600bc011837706fe0e64082898d0092049409380d501c23e5401081c30bd2180c51b42dd98ea004c008800f05b932560098011001e43dc4c390ab1032277463a803319293ea63e191011f5243fa880c7c30dfa43fe51f87c51b42292a87ec3e90806385451350fb80e200bc018838f06c542ae0388381070a42aa87cc1a709c91b7e0e886dea1ef0e5c3a4908aa1b71ecc86d50f583d2077c1a350f38ac2164a878c6c90ac61642877c48f16f142be85788609f5300cc0188fa8a1db192c3c250af8d4242ba827c609209d43ae14d83e6a1d315b439c501984164062873c85519461a42872c123037e1b8286ec75121b9433631390cca1c7336441a50e18ea6422a533ca3b002600440078a3f0f1a299a86fc7971065054605b8150a1bb00cc01685a70c16142286dc03300621d2439b50d9945e003c00980111a0e25da86bc033005e198c86ac5bb0bd5434e34288550c6a107c0a283e0a1a30fec43d892aa19f181c752c5b91d4943361d98d4b805e00b46a550cb8c4e352a864d08b143d431e1b1844706c943162358516a1870c2423050c1805e00b42258447027130d62d68c34a17f21ec49583f8a17b180430284d6986b038461a50bb90d6206a85bc42d216b100c1ef50b180e200bc018841306c942ae5418a22a1530ff41ef4eeb88463baa83ec0130022003c32e89771fd716b42e84e278c2617ea683c5ad1bfd17361f789ee86df0904217837c86d30a6c3c0435186262d92038c36f00e2292c1a887dd0fb63a5404f435186d22172038c36f0702004c008800f1a0e27341898811101e28545068033004600c40388e27145e0d444e988651036277463a8cb920fa1cd451d85cd143e0e8c1d78999131a35340708ee9069608247f545cd9476004c008800f1a0e273443283811036277418985cd20f731d480888328b9b004c008800f1a0e2734432881b13ba32e463a8c2f19660c4c41988370f321e5c85487110b9a41ea854c805142a283401185d70e2e05ec1038dbaa0fb004c008800f1a0e27344e9886507023b8e3c5899c86a301c40098011001e341c4e6836f11ee20f44cc878b0f661e8c51d8a3f072e42d44c34071802600440078d07139a0dbc1c0831300e2219443489d3146e19b432e8a2f12ee16b47718a3f06a21ecc51d8f058dda2d921a8c0130022003c683835113993b8e1b780130022003c68389cd0f460d4641f835113320e646ff898c80e71e8c76d407180260044007836f07020c4c50a8a0d004601cc4ee89db196630bc63a8cb900e228bc7718a3b1e0a274c4198837056a1e5c808907d0e22175c0bd83451b2a288c7bd83a3040e261a83ec36f07020c4c3a5907b869641ea808cc2f12de1c2c2e74fd986963c6e38885d69e0b004c008800f1a0e27341b7838100e6276c0388a2f06263c1441f83e906a226641cc90aa9e0b0e040098011001e01cc4ee8c751dc628ec4ed83130f161e8c51f86ed121a16b44bb865d146e0e040098011001e341c4e6807313b630a44f289971c7a0c4c4ee8c751dc628ec51f86ed121a) (ReplayFast.packedGroup 6 0x440169075131a008c16e8a3b048e375c4e6838910fe292c432802f13a62074301860b216227745178a2b133232cc0708b7490ff1a742198a1520e22182017c013001e00440169075131a0e2416e8a3b004600bc43289d3103a42c483c89dd133228bc65c820f10fd375e30690dd0736375c4164ea58ea620b264ad00f17b130e60248f8521e613a2619c7e70dc52a0e24e8c3916e9288e26b860094371274464435d93ba32cc5e942d78b4e1402037c049221d00ce18a8e8880470b7451d86eb00663afc038806f00260044007839b071e0e641cb89cd133226344c388171b9227744ed8cb318ea32e461482d7004625dc1ae8985084e28540b589d722020f8250ac0710022026408c8c9486bb292c6cb80130022003c4c3899900ae0d74506c68f10a9008e0098011001e00cc1cd89cd071e26641cc898d05ba28ec1cb8987041e3afc40b89dd1972008c0098011001e274c86b8a2f10ff03841a588091bfd008e00780130022170475f8033071e26641cb898705ba28ec1cd89cd0dd6372440b89dd19721e2c0388a510f1a26144e3842700460a6c3ec887f21da0f9a011c00f00260044019838f13320e5c4c382dd14760e6c4e6881713ba32e475f8a51130a109c0388245004604641bf487f884e0e5c1cd82dd05361f6418482f90ff61ffc1b684f10eb1008e0078013002200cc1c78999072e261c16e8a3b0736273440b89dd19723afc5288985084e1bac6e48cb313c62e9416b8a4b073226344f28cad13b630a463a8071048a027c1bf855d020a008c8558123024e038402480211d4a26f216bc43305ba28ec0098011001e0b5c4e9878d138e166e3ea885c89bb10cc87b402385ba28ec0098011001e27343758999130e37241078a15141a0d7426e80230e76214c11c84e489bb0b7451d80130022003c15a8d4d069e274c0708a1a8047285450687d116d625c43e282dd1476083c60d854300463ce43cf83bd87ee03741a7435d9092004c008800f139a0b7451d898713322854506802300ae071c7b78f3910a50b5e16e8a3b041e21c43c590fd107d00ce0388033149610cc1bb911304be1372019c4dd0066097e3aa908a8067004c008800f130e00cc4f184dd20460ef2019c03309ba3afc03880130022003c12f8985084e0ddc1198fd3139a408c4ee89db18ea30a41ae82d713310d76038802f00620ff41ae42d785ba28ec6468a150046083c86f8d4d1dda094444c890b05fe0b5c16a8bc284bf137412f83bd9fa6290a12fc03305ba28ec75f881b13ba32e45288a83144500ce26e8ebf05ba28ec01680130022003c4e990b11332352c525825f104a273440d89dd13b632e46148c33131a00cc51383152116261c002820f01060ef41a5861701c228ba019c0130022003c12f8825139a3afc6a58a4b1036276c6148c3313ca32b44ee8427192e275c20181b100663b1422f425f89ba097c3a88a4284bf352c52590b109ba3afc40f89db185230cc2cd901f04be109c51387550009097e03781db1a96004c0078011131a42c44cc807106ee21fc513825f00423a963028ea490ff100c22f425f862a0014852825f10fd407e03884311ebf04641bc4d4b80e210cc694901f03720de22cdcebf103e276c6148c3313ca32b44ee82dd147600440078013216226640388033086207441bb845f08c60fa4201825f144e3d7c4c34033985e13743058013001e00444c690b11332137475f8071005e00cc2cd8379020a41e451780e120fa43922cdc011001e004c8588999085e027c2cd86dd0cda197486c40338d0200cc20f8854806701c4019802d06f20ddc2fb869b0a02027c36982e708c530ce26e8d4b1865407e03884331a520ddc42e82f5221530ce03890c11f69286e86b802089bb28ac26e8a2f002600440078c33139a01c401780311436409480f898c997f10cc65f4a1b9456137451780130022003c61989cd00e2286c1bc8111131a01c40178031203f43ec16e8a3b093a3afc40f8ebb93ba30bc533c0e10bad286e16e8a3b145628bc24e8ebf0026004400789cd103e276c61489dd185e01bc20f8427085e10c42198169013e292c42a868114ce274c8588999143625dc2e086510cba43043154a1b8b5a1a142e98a3701c2183c50d4a679d7e207c4ee8cb305ba004c008800f14ce321c4bb85ad1cd1137675f84dd002600440078c33139a207c4ed8c2913ba31d454189991d4a180c51b8ebb083e109c2198a2714962154342897721ae38c44e94ebb9d4a180c009800f00224464541807100de0de41bb81190be6076c42f901f13a6435c0b589d7144e3aec002501f9c66117a619c4dd14563afc0098011001e28fc8678020947f0b7451d8011001e004c5418999093a43844c38a3f1ac230ca6ebc2dd1476004400780131506266451590cd131a0654517849d01c2375c009800f00222a0c4cc8195145e30ce16e8a3b093a407a5bac20f1866201c5e944dd89ba20945214a3f85ba28ec008800f00262a0c4cc880916ea443450d44dda19201c4017803121f63afc16e8a3b103e276c61489e3191a2774659820f222e2f4416e8a3b041e0ccc515878b222228fc16e8a3b00e213741198377083e10cc525911b8f8a214a888c2dd147628ac123807122220ddc11984dd9ac6137412a5111884e10bc2188433144e027c00287d7222144663049024a22f))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbf4303882685fb209c54f82fd0c222a6a17ec8270eba1ba417e8aaf1aca2f4c4cd8c29177a1dd44ec8ab70f1a42da3bac8270c1a2a9c557870902661d74374806b00da1e2c3e0891915761f14428876d0a16360a17ec75d0dd202c405782fd1b8e1ffa17ec7750ea62a3c413849d02661d743748a4f0142284c3e187d50fca1de455d883d156e183455390b71b061e643cb88511c3228044be86150bae0bf406f8a8a8eeb1d7437480b1015e35d43ba87fd1b8f1e2c3d190b7156d1dd605880af0eea200a6bac75d0dd202c4057808f012235d485b8ab71232371a770c4810981360e4068d829bd3059c32a482790461d145558823104e04cc3ae880d0dd202c4057806d0ea61d445478a9b1bfa178c54f849d1dc22adc85b878b0f321e5c3ff87c31c321c5c1078de8a19f382c4294e198ea22a6c3a98a8f1336268c5ea8c3d20ae1ce42eb8e19098e36b2770d0cf157604cc3ae880d0dd220f473b878b1cfe1c4c262899b18523b82867c8230266203403687450ea22aac54d8dfd0bc62a7c8678919156d433e3ae86e9216e38b605880af0f161e3471650b7893a1c4c731cb9b13ea20ca6fec4810979363605780ad1b191d7687e8ab7026620f43d190fd156e1d745598dfd12322aea6fed0fd156e1d7455988491cc62aac099883d0f16210405880af011e02443f188010ea62a3c1f4808f011a02445ef84031eea40d454b8a8b1beb0c541c18e888ebb43f455b8df51bfa1bf43ae4dfd9bea2aec4348aa7219e43f455b808f011a02445558133108220f447b83e908061e2c3d19035152e35946fe89a5189e38543078387151537f637487149beb43f455b8df50f6627626fad0fd156e04cc41e878b10820fa46f08df51bfa2aac407880d0dd202c4055808f011a02446b488f7216e40d454b83151d122a3c61187130e2a12346b285e3153e362454d87550a1143f687e8abb22162acc4358aa721031a74840510ba1fa35e2880c463085a107287ec86510ce2acc55390fb8c1a1b2a710c3151c4143b63288f60a1cb02b405583930281124e18b8492a01b16f480650e1891a1cba86ec5910d8d436607c85e6a1af1c5c403834aa19f21a43658aa68f571eac257877f0b0a122a866c427219206045b850c9871e0d82860c3110ff5414e5b19052806300c41bd50b1803a03fa857c29d0f0d42261b1835f031a422284fc32306be4236202840700f5422e192870106c60d7c3988733031a155c844c2cb00f5258e4b18a04a0e316e4838507d8e021cd2838c6070bc517c62e286550c9a031c2f885e4a08715640c8807a954716cc55150258d0a205c4ee89db13ca397c73489651852265c24f849d0a3a215471e86bf033e0b8c3d85023a04619cc69c8be7081620fa811c841107a10345f3501f8b5a2d92807c5a70c2e1b726e0c7971b813fd67f1845f039601ea7f1c30f08b924b61f783f5084a24b46ca4faf9f1a1afc361858d02f22e1a795c31110053c8e32c8fe69e43169c373471b805600a438d4f1f80ce270c3ce4e458e1a391278cc5bb20863562778ca8b002e006400a898c894b13ec6a240c986c6032466e400f801e129220cc00f08313afe007908c9277003c49d4c81801e32023d6c00f0f591ebe00787ae9b37003c6cd4d0d801e34322cac00f0b293a4e0078e928f7f003c3df4eb7801e3fd2735c00f1cd53a9e0078f229d37003c7d74dd7801e3c826abc00f1e55025600780949a97003c78f4093801e024a020c00f0081025e00780968087003c0214d47801e3c62022c00f00892dce0078b729a77003c7534cf3801e33ca69cc00f1d3534ce0078eb69a1f003c7784cdd801e34ea63ec00f1aad311e0078d4697cf003c66e4bc9801e31f25d8c00f1a652e4e0078c469723003c69c4b8f801e2e4a5bbc00f179101ee007807a96eb003c5c84a4b832206141f14a438a9214ca51fc00f12ea31f251dc18302d128de336883c94570aec14f435188262ec42098841001e28ac1d389cd07460e044ba8d3912ee104c75380210b5a20fc3d18cdd0f66271c0c7898b045a1bb41a88364945f062c0ed4a2b92ea104c5158311061e20fc0078cdd0f6629bc0c788409457003c2098b7308c9289e0078b8e943f127c24b8b7690871bac43f8843142a287a421cbd113c2210a50fcf9516d609441578b84942b08e47fb873a90ff0834421c20716f10b76007804300820c4c18a8dcf1309097e10483170695027e2198071872e0df2018d10906f100be1c380e1005b2074011cd0f0ba5004e0708a828023188c415400f8046004c008800f005a28dc01789d310d6219c5218a4b0736352a017c00f002600440168a37004600bc4e6886917ce292a017c011001e004c8588999219e0e6c5178ea318163f8c8708a2b147e0e0c4c3402d80460b7451d802d00260044007803120ea26340178a1f072e0c44870825f04de273451582410dd6407c04f869b00e2107c2138433144e292c43289d3216242244cc8a2f070e207418a80e113ba25bc6598c2f124616ac2d68d8920fa25dc3c5884280e30044009800f005e287c1cb901f005a00c4188826f048243844e6802300e2274c4328a4b20e242ba038c0110026003c0178a1f072e0c4423181bf00e20de4082802d006209bc120901f013e1a6c87089cd20ea26348589089133228bc1c3881d01c2427a017c013001e) (ReplayFast.packedGroup 6 0x42dc54d510b99720d3a87ec49f1cd1394e17e8aa7011e023404886810d0a3d847298650a1f715043644e538a62394a876c6eb0e7542f61908c90a1030ca4836c5c110253d4e6668bc29db31e343768db70e2a0fa4101835e9d8f07bc1164e8784f209dc0f782309ca702340348e5300360a740b44e53811e01ac4ba8167053d386624184d69ba71a047214db5803605a24efc0b1015e02b44ef4dad8932173a6d1c3791ea60df26c3c43310c131263758d88985741ec2514b9f8b922e7a17ec2fd21f62aca17ec2fd156e420455d88651b0a31d409982fd156e02c405780ad10ca20cc40b878b13b630a43718ec70ffd25ee081865110260c8c743475d819a3a1c19789748e3b03fc1b246cb8a62193217ec6cb21f62acc17e8e3b0c1e2a2a17ec75d05fa21046d190fb15662aac17e884107d21c743c586cb103a27746598cb91ca61e8c6b2475d8f661c7617e883c890b30ac42942fd8cba25ea085c49d13cd040e3ae871d15560bf45598c490e3a2aac17e8ab302062a7c0858ab702661d74374881713ba32cc2428a9b13b337346c4470786c6031466e46bd870e429407086bc890b042c55b8133107a1ba438e82fd15661d74081881713c62e940368ee1016202ac28084c50e7e1ce44ec85f7090a14240858ab7015a361c545814102761c1c081810b156e04cc034801b02020d644204d878e3a2aac17e8ab30eba040c54f881713ba32cc3c58bd103be1ba43898497093e30bc047808d0122361c3828aaf0f8a1d5455d8a8f0d4e08347b08dad1fd5361e38e810b156e1c1e3d1870693b30bf4559810b156e1d7440686e90bf2131440b89e3174a1ce44ec87a31b0d367e0e186c29b0f1f0c55787c510b62aea6c1c48509ad35d605989749893205c4ee8cb302162adc099883d0f161e8c6e9426186fe09841bc41038206123417e8ab30e3a2aac0858ab702661d74374883d0f16361a4f3c81717561c5a081c71d1556042c55b8133101a17ac2f18f6302051c760858ab70e3a02c40578c488e3b1c744ecc133021620f455b410b8266042a29ac16707c9042e17e8ab30eba346c406810b0a6a2a7c2f189d91aea2aac240848d13ce1ba4389878d155e1c144ba80c50bf535d640685e30902024480e84d71cb114d64f380d313b20bf4559875d101a023c046809100da35d437e86ff0a6a19347b08d831fd535d64f380d305fa2acc3ae8d750ba2360e6178d849aeb1d7417e8ab313ce27642e58aab1a2a27cc406808f011a02442d688331ec21e343288aaf1b063b624f3c2fd15661d7440786e91aea2a2c4f38381070e0e245498a8f06c20d8c1f48203044e2aac41b8d8313e62abc2448d9d8f1a1c52612c49d1535279e17e8ab30eba314c4ec810b101a17e424285fb1aea2a2c2f38a9f0eba023c0468091185e31d46128975019619447b085ad13ce20cc6c58aab0f1a2a4c6c18aae984b1d746124d7593b202b4085880d05fa2acc3ae80ab028604ec1c081091036277463a85f9090a25d4612c7010e0a36d45554775984a206a085c08d011e024440689d900da1dd437e86ff0a6a19347b082fd15661c044ba806b05421d74407810b151635d440d89e713ba2a7c63a860509ae180441b80c501960fa42f583e50e4a2a5c1b28e31206935d637f870112ea0bf4559880d015e02ac0488381070e0e245498a8f022e089c30082790e9e135a4f3c5ad05fa2acc3ae880f0dd202c4057881b1aee27744f180d301c230bc63a8ba51526173c41b88330a860fa415a878b06ca1c8411387fd151e1f0c82b873908d236b23bac9d905fa2acc3ae808f011a02446ba87050e0625d440b89dd185e32e43ba83811b3e40d46ce8a9f02162a2c0708feb1ec2279c54b831507de0d22085c80d0c26042c5114d9d8122023c0468d9f206a01ac6ba870504623674381897513b220342f580c50e06203485e4d9d95561d7417e8ab3102e278c5d289dd19661ba405880af015601b42468dfd0e261c5c27d878b041e2a3c6ce87fc9b3f35d46c1c7030e0a25d43ae82fd1566205c4ee8c2f1b061dd463a880f00d60e8c1168e3306c9279e4068b9e8eeb2aac3ae82fd1566205c4f18ba513ba30bc65987030e0a25d4407880d0dd202c405780ab0eea279c6c183630406376438b878b091a17ac54f8bd315361d5428189110ff9360e4ec880d011e023404880d3018e03cc3288a9f1fd63d824f3c9d9101e2034047808d0122285c5078a9f01a6031c7f590ec8eeb2aac3ae82fd1566205c4f18ba5191a277465c8cb313ce1c0c382897501661d6c4ec880f101a1ba4047808d00d6024481a82310eea1e5c3cc8d83151e09141c28a51041e1c5c50a848d1b8e367c24b8a9f0bd603141bd4d9f9426028444a8a4f1b3e08dc43a4dc798ea3bb26cfca4f0142284c44a8d9510ea23e418b82891149360e4ba880d015e02ac04882790eaa135c08b86008eeb1d7417e8ab3102e277463a87749aeb2aac17e8ab30eba1ba45578d650f1a37624ecc2fd1566276455d86810eba02c4057881713ba276c63a8c2910a21f0c6ba87fe9af7203c1cb837893b31d7417e8ab3102e277463a89d91aeb1e2c3ba49d985fa2acc3ae80b1015e02b43ff8859102e277463a8d7b106d209e83685908ef325a42c847758eba20ca17ec2fd15561d1405880af10020bf455586fd011e02446cf87e285fb)) (q (ReplayFast.packedGroup 6 0x1a4048806d153e12ec33f847f08fa39a42d68f610d4e1932099d0e5015a2a4c5ed8ab7157604cc55982fd154e21a440b89e5132e276c61489dd18ea38b40568a93149e0284509897b10a21f446b4c8370d860ad4545d0ab1f5d25ee17e8aa7011e023404886810d0a3d842e0897a92eb1a1435f40ad815a2adc3aec13321ca20f2056cab305fa2a9c4768aab149e02c405780ad0142023c5098e2d10d61e2c3ae8d690ffe200c40f87c31c521f543a489dd13c62abc5478c7519722e943ca879320ae1ce477684c71b2a2e04219889108c241c4545475d85fa2a9c559886b1576205c4ed8c2906661d740028a971bee0ccc5598abb05fa2a9c4358005152e38b43c580ab020604cc72987c5155e1e0414e89751141394e716878b05fa2a9c4358103011e023404888511cbe1a047b085c10c9a3a0c72987809bef0bf45538103011e023404887c31cbe42047b0475d85fa2a9c4358abb102e276c6148e2d0f1602ac4768aab020602c4057808f011a02443a487fd0f86214472f81330d023d842e0864d0ca211f43ae8812815702ac4768aab0206439439740ab91da2aac08187450e922acc54790e501560e041c2838915262a2c19081111c421cd40f78030815702ac6fb8a929c430c84088839306f537de4768aab0206439439a822112ea040c73e40aba1ca23b455587450e9202aa448c1110732368a055c333223a2a7c559881d13ca32b44ed8a8f09b223b4555810300d601a404887350456006c00f810109ae02ac2d585c11cce2abc6ff86f31516388448640ab815a02ac44881111bed224654f82fd09b22a2c31580e10092224288ec13311da2aac081806b00d216e439a85e30bd608ac3049119803603f2872c8ed15561e2c3d990e4a2231f0c714873aa2030c8466e8707003600c2872ce2d156d438e3a28bf8a16f219c4194ee790d62672728c3ef21c538ee1f7883490530e8c1af43b5876a20a2716ce2d22222aca716c8ed1f422aaa6bcc6eb216d23b66bc88ec9c3707c41164409881221126f9c87509961ce26e6c49d04062fce2eb80d306cd276614e878091db2acc4ec8a8b05fa2a9c05780ad17e62adc6e6886b11da0e9423283e91c8e20d2476c8ed15760244047808d206a35a417e8aa7156e21ac4ec8a8b1c360ebc5478df318a5386e05780ad00d601a488084649be732e463a8dcd11da2aec5288ee710692fce5f98ab29bc330bc6598e1a9acb08fc1bb4c25803604025f9c8ed1576378455786ed0266276454580b1015630944ee8cb317e62a6c41e878b0e261c542468d650a121d545478871152604448724bf391da2aec6f08c2513ba32cc55786ed0e1204cc41e878b0e2636242468bf3153d30964768df3157527664768abb05fa2a9c4ec8b9b13c6309455b8d731ca137364768e2d157535ce4358816984b27645cd89e31af22acc71d881c93b31bac61289d9156e23b455d8e2d0e2927666128ab711da2aec047808d012238b46b989d9206a083c547875315660e1c6e6507187d21ca24ecc6eb184a2adc4768abb1c5a1c4c24689d905fa2a9c8388ab310d64462838c13320e144666128ab711da2aec71680af015a35e4559881713ba31d441a83e91b8536361fe8d8ca2271f547174dcd85fa2a9c43585cd1dce27ba612c9d90dd623b455d87090266378441e878b0e2612345f9c5b917e5276609988ed157630943758de1016202ac4ec8a9b1b9a2f443898d65091a14243aa8a8f10e223dc54949d9953e309437589d8984b2a7c37588ed15762adc8898e2d1ae61d4461287129ae723b455d8709016202bc40087d51ae5444e4768abb156638b4888c2fd154e21ac7244ee7952e0fa46c64d7991da35e2722c01b03de33724bac5c50b8625d2626c01f09812fce2f18c4d0bd52f7e37881df0e29277e2198d5091db2f7c5598091011e02345f9903505fa2a9c434884911da001454b8a8f1dce277465988710f16277c55b81331c07100c42348ed9dce276c61489dd0122023c0468bf3206a2f7c55982fd154e21a438488ed076e0c54375896f0b560e5c05780ad1c06215420f84629c0704cc17e8aa7015e02ac047808d00d601a404886810d0a3d84328864d02d2006c08b82310bf6180413c84f51c3136463448cf491db2f7c55982fd154e3b9c4f2899713b630a44348a971c7a2f7c5598091011e02345f9903505fa2a9c7018a8b070e3b9c4ee8c7510d2444455b8d4d1dda091c4f28997195a276c61489e3174a32e452780a11426444c3cb806711322e144b688ed1b220fa4722911716d6070c34586c710aa1644270cca109c2137c4f3873f041208ea88bc7d117860b7c876511385fa2a9c434838713de0fa46c851118806364605780ad072e3642701d111153e3b9c4ee8c2f015a02ac1cc8e03022204e430980d31fbe2a6a710c3131c423d22888c6091c0534861f88d2097e72fcc4ef8ab69ce739cc40b49df97be2acc17e8aa710d2277c773cbdf15660bf45538869102d2f7e7518bdf153e1c24099806900da3a7c30390711eea31bc25e8e77803a03f270dcee70b9d2f7e048808f011a39dc55b8bdf206a1bac05780ad0736118c2328e2107d220946228751151e386c54d4e779cee0e6c17e8aa710ce02bc056846308ca107c887c3e9221b33044294e778dd60bf455380b1015e1f0c73b8ab710ce1ffc400878b0ea2) (ReplayFast.packedGroup 6 0x38ec49383c8a3770cac04951b982220e641be51b78c0a40ca8dac05504dd46ce120837ea36317a453180fca35f09041be51ad860a09ba8d2c5310efd46868d091a4982b046460a51ab837e41344f251a9917e22cc1bf51a785d21ffa8d2c1bb0b0e0bdc8d1c0150032272a8d0c58703760bdc00b519f822e1714300519d886202bc190838f085e24ec1bd519b8c062cb2471c8e311294666298912aa32f10440ed5195831e03fa879c4e921e613b28c9c321072230d28c8c07b0972178a8c7ccdd01fe01d4116518d8712012440f8caf995e049260fc3890092307a8c5c61b2262179a8c4ca6b02813cbe79785c30c0142be34c90aea30f0ebc0ec813c9997332c3625185864e0c944e551838ab2460c230845d03160ecc03d82bf07c60f7c76281a9066219740b551838ab20b1403d818514960f84172832f0f460a828c0c7850efe07fc14f517f8732325a8bec869149d45ee21f885d0fb624ea8bcc83b06c203d45f351778c4a0c8471081111f6a331c68980aea2eb1044207807aa2e716b46bb5171846638828b6d16d0ca145be2dd8d5922db19340af91658a5201ea4f5c80d0f1227ac127467598fa459433a4cab8c3a32aa33ac83f107a19d420c516b879e0f2c18d831d07e60fc45bc516984361cca73ac7c51cea37128b3c66f1a1d45963dc8418a2c712e48b0c2210e69457e0298500a2bb0a6400b515b8852005a8acc40107fe01ea8abc40d081601ea8aac50f170d2efe3768db70f1a2efa8a9c42706ed45461ee9122a29f1f5c3ec80149feb3fd43818705130d3fd63bf878705e21f5c81c406980d23fd2821c0692085427e034909ea04701a4811508b80d2422a513c069144d003e034800e883301a420c4ebf80d23afa640c06919011eb603487ac8f5f01a43d7506b80d241aa6cdc0691b3534360348d0c8b2b01a42ca4e9380d23a4a3dfc0690f7d3a9e0348ea69d3701a474d4dd780d2375a6abc0691aad352e0348d4a802f01a400b401580d2005200cc06900313cbe0348f2e9a7701a469d4cf380d233ca69cc0691a7134ce0348d329a1f01a46874e5580d2395263ec06918f9311e0348c4697cf01a45f34bc980d22f225d8c06917612e4e0348b92972301a45c84b8f80d22e3a5bbc06916ed014e034805280ab01a402a4bbb80d22eea03dc06900f52dd60348b74a29b0ad485f514b8a8622528a4c21117a20ad41a351478dd61c4a8a2c0690cca198403d4d9d8dda36728a1c2c7046145061ce8fb4a27f1bfc38089cca05701a400c902a9d3b01a435586ad1d3944ee034913b0d621abc00a513d8f1a35e289dc0690d621abc00b8f2f1399422642e8ab306fd3cf603482271e7a1ccc2ab9088a11b01a4846513981ea0e94537503980d2006481c5137830a36f277ac1bb1de944d6264858d09d544ce2f385eb0c2e12f2898c0690cd619bc03d512f865a006c5ee8395018a283a896c6610ca944ae3c3877f05e20a7a894c069002e005400c8984a24b1dfc8928784a24f22a445851258e0a448e177829ea243063c1b0511f80d221a44328af3144e2bea88ec0690f663ae4686511180d212dc80e872f0e66298c2ac82c900f53a961d88ea4a1cb007c29682a0a15f01a4294807b0cbe056432850a5822e0dfa812c5ad204936f60d88dbca0f31274271507182be0f92819c4d30bf13ede18682769f371d542834f978eaa3cb27cac7c515ed2ade3aa8ab69ed3076437241518c7218cc0d081509e631d544014f1d846643b275bc30f08c939fe03487fb0ff20c3c2d28d391726211a735c1b701a1399e2ba8fb69cc301a436981d71a1e1ffa729c2411aa138fe13d876e9c5b127473f4e2992de27fc42b4889911236a270cc2c707bd20ae03487510b4e188c41586dd07660ec40298f970a0e11ec69f4df7a0ca20ca6e8cb07041e2b5a6e4c0750cfd36f60658168927701a400a893a96f716bc1048b7a9b1b356c32b864d030a35d62aa867e986b09041bb4bcd873e0f9c0fb82448fc3110c3f047df8d5e1f7c42d47e18fc221725bec069002e006400a89d29577014413c4ab780a209da559c2f501592abe08c85fa815b01a40564aab808601041bf4aa790ce40ca041c3330105015e1998056953f0e1c8524a9b90ce3da2527c333149d147e381851e952f1e446e84a5f865a297a549c069030201ea041c849010524b61fb892c80af091c02b487f805221fa50fc029143d2a3e0148f9a949f212400247ab80763e5228fc51f0f5528ae18a8c3494270e146e4497b814a38fa476c86b200d1e6e2de8f308ebb16e475b457d8b0e3c7223fc6f31b790dbe01e879a85fb1c1485742a3872e0dba0cec60320f102f60ce80bc849f0bb412741338afa3862081c1f1145502c628285770a1102be0348bcc815b005c73540ab917e260a034c069016202bc872880281430e3c21983768123107c429408f87d2034c1b0406991da2aac03487471535023600d822119b901b6197881280d3439403488ed1cc22aaa035c5b9102501a60568a9311da2aac055806909622df43ae8ab71c5a1e2c17e8aa7156621ac0998103149e02c405780a1011e01ac50987ff100636343e18e290faa1cac3a48a9705462abc54787930f2a205c4ee89e318ea2e9483187392222415c6ca84c704662e041008d7480d30bf45538ab30eba2adc43581330156123426c808f011a))) (q (q (ReplayFast.packedGroup 6 0x49ec6b7400f86420e3c007835e9adf33c46b08d6f097216ec32691cf1d0616042ba926d02ba49ca92cd2230d2a468c00c801524b22df26b7cd610e8a35842198d6f19e247e493d527f8b0e15e422487fea4f710bc34986a52346006400a9129205646746b889990e9245f26b7c43323f235843958cf11ade20442e385c924f6272c4c289cd0042274c021804113320fbc18a886506f62a7c1cc898c9adf358438f8cf11add49f62a4847d0975499e2fd9267245d49ee915838f0a9236bc9298652a4f3152423e921ea4ef2c2c57c8315079100060008a18a4eb1c7c73e51f981363a0c9204f518de63d4488d4c03980628926b7c8130ca21934066926c9ac333c420f848d1ac216ec9268d6f239e059c1ea884524da1934214842d23f1342e3e28d0aa4e73f2403d51f98d021a4c35291a300322df44e889c71316219c8fc52718c0e351a936ce8308fa025a6b7c83d1add497e6e88aeaa4bb180c9354d6f9ade49746b0924d19e2107c246842f032a497c34086952346006400a8b7d131640ac4e3886523f31bb43c691f8a4bf35846b785bb201e49b290dc38f141d35be92e8d61249a33c420f848d24be486c21786a50c0e182400c801522522df48ce903524463bc44c5902b138e0fbc1c38d6ea4371a045ff921aa4df1a9400c80151a8d48565008489194a4852936d0550c9949ae2fd8e5924d324ec933c11709aa0112368c6d10ffd499692991cea3ff21948ff52618f8a2d3a92ecd610b76473c0d9925324c21aac42c869724c6469c00c801502d201dc92e526389f2153c2d452619ac2497e8e781b324a616ec326854908fa497691284bca4b708bc1664d61884e358292cc8651399491640b8bab172d3586678842f107a3582691c3211a4535866ad9241083e12346b0925b248a296c90e864d0ea2496292dcd5b0b8219526b0cd5b24b6123452d8d60a4b71aac326921d8b8e172404b4d61a43a195400c801516fa16ac01089c7131635845cb4a5b8032005452d84c0a4b31a0434a921aa4af2d1c5a68da916a54956101826ea4a7031c91e5245897e130c00e8a5aa46f13e42a784c2a2b713bc23d84be99e349146789237249a456a928c21d059949166789237249a005c922872b015e005c177870106560802926c1bb03663562922d2452499493e4f38b4aa49b026491b85bb0036493427d85e7247a473a926c099246e007c00d84bd00ee05a48e752458e0a491a91bccf1003e48dc92287010e56493400b81650376194c7418529243d493619782f324970a5c1005245a46e33c46ad92450376456a924c80d108a0f5432a52458ca605948ad523799e248dc3a39244a48f0bdc1778780a48b33c491b84f91ab6490400b924385d20bdc3ff5237803e12fc25d87010e5601dc2a49237248306ec0d98652a46f006c00b80af02d20bbc32a8811040133c62138cf1246e13ec04d85bb00363c6491e85e6a41f293c5868ad7160e483c584523f865648ac07d821d00f548f60c08168a46f33c491b85bb125d48ee2c087fea44748045aa922316ad48e6614911aa46f026c2138cf1003e006c25e807702d23c6291acaf310ce2bf2919cb571cea2d3a912c4fb0bcd33fe18a8cfe99e3007c67892250a42487a011c023102d48c6379873aa45f17042fc522d97262112915d17524530e3c1af464f803e006c2e0864f02d201dc25d922789f613bc2fc52258136109c678801f00361d1c25d807702d21a94329522390d62d0a910c8171699487e3a384ba99e3007c25f8751084e026c00d801f098201dc0b48cf0a43b1aac3294cf1898201e403b8d5b083e12348f886530caa1a0434a8587101a16ac8f58b9119e2482290dd20d19e3480467852199f16485e38b8b9715ee083c5714cf1a3f633c290ac817169a2d1c5cb8b52a40348549008b52a42b21944348b40a4270e947eb521196aa2ba45a88b5716962bf4907c78d142533c65a68b4716a6446c6788b96a41b2d545ab8b4310d6205c5d58c84a4171f145a6520996aa2d5c5968b4310d639a2902d20515f947f68fe8b56a3e31aac3ed91f0a40f21ac4f3520596aa2ba45a59203841e279a900c867167d47fe5a68b97168d47f65a18b5515d22d2c78b8afd10d6284a7c5c6eb1f1547ee6668854a3f321546788712a3ef08fc10051f586be0d941d480fea3e71bb44f351f18c9a16ec26084bf0a9e13bc2c451ef8b7240728f6c659201d47ae03d85291a9541c68469070a3d306dc0d883e6a3cf01dc03c841c8eeb1dd487646cb8b8e1b2a8f2c3a306cd478e1c3881ca3c320342fe85fb0b06360a8efc1c30d8647760d28126a3b708e43e4873aa3b308dc85651a183b2183c1d291a108ca333c184830f23ae1b843728d250b4a29ac03d818f0285475e34f869b234546861d2860f03b245d420785a51a921b94821869f0d36468c184846323421ffa8d1c0172345475618291d3885e118a5bdcbd32026175c5bd85cea3a32e3c20a86690cba275c213816508ba11841cc81daa39f16ec78c8e830ca9320633185bb0f7e20f43d48c810306063478c86551d0617aa8e6c7d70fb224ea8e5c1651ab105b62e085c5030a354c0b685590a960bf2692c5a71a49472667b85f8a38f0c7448651c5901e0d8a08ac5c5022a18028e1c5b90c1243628e0c22306cd46fe07c904e9ee3052c7b851bd8d621abc056492787de) (ReplayFast.packedGroup 6 0x49e42f08360a52313ec27c86dca51f415425e85550c994a361078afa9bfb0c243ff46ad8d561ab46fe528b802a05a2944c6970dba4a1632c8d3ea4f31934943809b1d0548862448ca5172e48826f4c3d3091a217c35686970d5636843ee8ab312760dfc5c88d619ac20cac19689cd012a024c6f489d2a4e3171c24088a087a340f41e8526f8ea2130a81ec32320793d4e3a28f52a48f0bbc17482cca34f0a543c3515b8e921d5425e43d3884e0f4a81ec32f045d3a76353922e881b0c8c81e43dba2b634fa1ecc1b712750f461ec83d105990f4e1e9840d0e3e0f6c92391a70e8a3a728d3c01f07aa15f40dd80189d3b10341e98e9d0b76456a74ec3d3094a0f6c206871f248e469c32c914524e206ec74e926e894b176c252527188660f6c206871f07a6456c2ed8663228a491c73e87492446107c0028b0d16162b5c5878aeb070a2f5c4ed8c2910a61f0c2188eab24d5498e5858e3115f10f562e383d4a493204c53f832701250f5600e853107a90f6e206874507b521665748afd1ace2b4a323c005161d0f6e42c840d0c8e0f6c1e9872b0aaa2ec40dd841f0e923ccc82f86950d9a490c00c52458cbe01ea42cc64707b606ec34b86ab0032498c9214647881a1d1432383d3234e198c20686590e56155420f800f0e92417a323c3d3234e451432c83db0d56498c42c43db8c8e171c23e83db07a5428e4328b0f15a62bf459680e1070e428c8f1524193e627b46528c29102e214c5aa522b831e06441b25215872236ba323c64707a6469c206872b0e921d1420f86590cc6417c2aa800ea0bf488c0028b09161a2c2c56b8b0f15d61f141c2905e8c8f0f4c206871f234e16ec2218646a34f10341e9915b8e8e3512891c44f0dc93cce190922a9e170e4c6d746478c8e3584409485990b23f2274ec293002e1c14785463f8642486a206c40d07a615548488e9d037618fc3528f33003224ec2608bf109793a761e9855521223a7427d922e9d3b17042aa84c320aa19942ed8e9c8abf45d41b0440d8abe1a940dd83d30aaa424420685bb0bb617f449d82f70cb2498c7e491448abf157c3a891228abf103489184a90abe0f4c2dd86630cb210bc2f087551bb615548ba86471ac24322891c3d30aaa10342dd905507b612f2829c7c3242a214a6edd223000a2c245838b0d1616497c3c68dda9d3b17fc6de86568abf0f4c20686630cb21554246855f0376216435592631d3a469c00c8f538ea212f274ec6ab10b206ec8d38dfd96fa3a746f4c019002e00546b889c7131633c643592448abf10342dd83d30abe007423e83d48abf10342dd83d3228a155425e84f90abe33c43234d6186560cb404b4cf18fb63f22323c6471d0600541ea4647813606cc74186568abf13e4921440d87a615548ad8d3f1dc2130c27d85c720da0dc42fe43db803a0f5632b8185036605a21e9c41f19e235846fe8f530e3e1cac92383d30c8e12c492683db07aa37a404b928c87ab45bc6ac829507aa1e04205c7ed05990f6e2dd83db10b21e041ec881287b716ec6ac83db00bd0f4e2af840b081a0f4c03d85490f0d191e7a9874720a606ec6fe8d611ea61c7c923864719e2107c93e921d0b0e006494646479ea61c7c6fe8d6120a6216490e87810c8e0f6402f50539bfa35847a9927920a540f684683649ea737f489185bb1ea62114205840d07aa40f403d4f53a492448c9268dfd1ea649046f48d6119e2107c93884a90ea24a02938d24d1bd216ec20f9055243a161c00c927125154926891924d1bfa3d4c9208de90b763584678848d10b21aac34b8b63243a498c294905509f620f44c586eb25122df44c592850bcd490621c8dfc9ea7448c92685bb1bfa3584678848d0d962e7c8b78d590c9a02544c5809700f20a541ea9055108a13ec27c8b7d24823d4c3c086e90bce1d44815900f25093d4e4e58095012e2df420f87c30ea240ac4328f52a48310b46fe51239bfa3584678841f1ab649046b790532246487442c858700324a3c924878707a62112947c681097e1d4492c927aa43b1dfc3c2880d07ba1952891c2f716c60252829c64d0ca620341ee87869bfb37f482984b9245a37f482984b119e249346b0871f248e1cac25c91230afa107c90e928d8e8a4a2e00a9280a43b414c9268d611bfa1c7c9238cf10e5612c425c91230afa216434b878124c60a7c15c87fea24716ec923841f1ab21934786814502d214bc4c280750306448c422878113a61f0c3ea89cb001e40d467f892313fe2f0c3a289cca0a735846fe871f248e33c490e81bb0afa006482952838b8249ba90ecd611bfa1c7c67886cb20a71d1c78c4f0d8b923c3400a4f19a4fa4a0c25d4dfd885e33c46b0921d249a16ec9438dfd003a005478c858724a648948294dfd885e33c46b0921d249a16ec6fe84fb24dd37f682a865502d201dc03a8dfd22554a263a889cca50b00646b8801510d6279c3aa8987041e40d407d9272a0a7414c94284bca50f16ec326865120aa494c91250a3862a428a90ecd5b24823ccc52d921d0c9a15f42c38ee1250b01e48924a5b9ab6296c00c865509822034941c07922553cce17b8f3322494a064e58681139a49648fd4e0b9c16446a6b0c4271ac149ee4e691fb139547e65cf926d0c9937a600a857f1adf17246f44d61907a35843a28d6e910745d419388829adf10cc6b091f919e2)) (q (ReplayFast.packedGroup 6 0xf6c2dd85e701e603341ac894f06460f4c3a89055251e1a94609494f8646102638f881286b3033420483db091a0d6427d85df129e41546b78a0b14f533c619183fd242529ee191875914f63e2c6788203043227344c589d3240e2742678d2ab0eb129ee19182fd139a262c4e989d110d61bac4f382032555282e1ed860306b1253e395871d897210321acc0cd07b616ec24683d3081243642f380fb01e60d64069871d129e15248968ec509661d641fe898e929f0c8c846807b07be0a4414a89cd1316274c4e88cf1138d1c762dd83230e3e1cac25b84b90e923a9c84f908d054e0e041ef8291052a27344de8035126625cc4e989d123f226344c389c710d61a0440f86f3009246344f189e5194a25445d28cad1f7a44d48ed8a0b02510d661ed80cd08120f4c2dd85e70e3a03cc86c894f20aa1d6402a928f11721a541ac809507224b321acc3230432005c14b823d060e0f7c1ac826e929f16ec2f380f301f6436419184f909661d5496a908d00f60f7c7088295051a0a440b289cd138e47e44c6898713961a0492c838914f51c7607980fb0b760c8c39584b9213e423403d838107be384414a828d052205944e689c723f21a0434b925914f6272a1edc3db129e033425f83d320be1d5438e52d9972e2d9c6db471d9ade130403c80770e3a0c8c11681f121514b5e88b8b869827323c1ca8c132365492e9258016929f1cac06683d320be35bc3a384bb00ee1c7619183fd129e1c7296ac6970db949b63ea91eaa0bf0c8c2a48d5b211a1cac1ef8e11081a059c5498295052249b2066c0cd20be3a043a88f5320aa155430385bb2526179a95dd2ad006149d65b38712a4cb0c841ca8daf102607d4507505f819a3a043a884be9d031d14066464f9022195445c8e80819b193c25280cd0e3e1d1c6a285bb10260cac1968d469d0717e4262847e8c9f2e4432746d18b821a4c326464fa57603343a487471d061b4439583d30c9e49949119275000a417c5308a9516162c2456b8b05161e2bac1c287c50de63df472189e3034e1a245d291db09c949d606685c124e9193e32786810d26488c96a80050c8e2c2c5848ad715d60e1453d52d5871e4b4e1908fb52201193e25d807724fa170432786531b7a3a04300837f09ae027412252d18f8a11fc6e28851007a0b7c2b681a70d214b3e4e78c98a59b02b449d837ca59317ec95bc58309ad4a5660c8f84a4cb499479150dba2ea20a278cc3e901a60d92764cdc51611032e06580409d071b44066874701363a0c60984d718b7170462d4c13837206c432946d1819a1c7c78c85bb21b612e495d87490e560f4c96486d124463ccc0028c1322524a8476480948da316ec86d8f3318261e0495092b71ab21b447e482bd061e1b4c23046d1853e4a5418486d10bcd304e3e187d9229e005c89491a316fa40e481a89cd070a219402b8c12a56f4adc753828f25154b26066871f1e3216ec8dd8812a5331a646ac929b035245763f586e29e3303343a3871f07a649f478c877f0f0e07dc3eb915d03fa4a64964837ea31703dc8c550db8a5e436a965c28f06020b32038c041008601c2964c1b90ca54b1e1908828a36b0e5c00a824105460c1408491b4a58b14bc34a864ca587194432a86ab1d054b061e683c905b60a1a95fc3d310bd4af63ea886098033004510489f8306227a95dc3d30d4e217a95cc86b16f94ade03a815d012a0a7a95ac0e100454ace7b28aa4a563117423083af1d894abe4718212a55b031402052ab87460d8a954c77f05e21e1a94fc21704014a461478780a3770cb48dd4a5b96ce38ea431c86314b61932942c22306bd483e1b0826b06c9296e2c08e82819b2e4406683d3091a296c40688110b76172469f84c1097e356c03c87550efe1e1c89587d50fda1f5c0f8915d241e1a64948520fa50e0e3c23181cd19b9296e1e9848d241e296c2aa8d3f228a4a148ad830f250e49e68ba838f08b9296e90780cd091a296c45c85291ab641548ad84fb24f21fb43bd92a7250e4a7c2f352a783a23c8294fc0fb01e645d403d9251012549e60668a5b1172415427d852922b6356c907848d253635642f38699250e03ec0799278a50f4a1c94bd22300094a1e5858b0715ae497c5868aeb161e0e1494b4a5b819a0f4c52d915b0eaa01dc03c8549251e195476b80cb003635ec8954d6d87de0f3252dd20f019a0f4c94f87c30fb2453c3eb8ab3239a005c8d18b7d139a296c43292870d0235b2952c38106f94a7e066875909f213bc27d929f0bce4a4c29792a1254717f40628d46a5431c148ae8780a53f13046ad80790efe1e143828dfd053d4a5e94b8bd6a53b1c141498786a53705640b19279a4f201ea94cc1b102c60dfc0fb8092a52f2eac60d529580f60a7c0788094a52719346b08654a4f33aac049520f819a36863ea8da0819b170406651b386f20ddc0208243127503365c880cc9ac306d492940cd9ac21a4c0664d6d90a20df450083811ad937a6151928a9bb730a470740cd9ac237a41e980cd09f613bc3aa86811bb649e491191b316160e3c00251b39f16488c90791b2a4f31a9435485fd14be24ec38c8d46a3670e0440c89db185221441c78f949bb7123490640cda0aa12f425f8077225a3b5c6de81b5019a1d6435291b3251535866f4928f0eaa358494292909ac34a3c6c684b3091a35846ed9175071e) (ReplayFast.packedGroup 6 0xbb404a837f2372122c0828ecb898a11fc7654dc980f23722769c6ff0e0202547694ff58c9a04cc7fa44fb89f618027fac6010bf204443154caf90ca2cac5738b1d15a20e1402491e301c232ba7a9cba518523b86968911a9d972c645718b271d962bda76bc60f21293a763ca8b869ab73a742e087470da204cc5cf8d5b0c013b2e56680e123193a7e2cf91229d3b17043a38e9d0bf23024099865702ce356a74ec65b22b2383e2138e9c9bdf04cc63980449ab713ec840463d858e0f8a27dc6ff0e020102260c47f169912068ba82cc87a7171c00c81650cad033606683d310be12047078d5b03fe155426085c7019a13ec32b801d0cd23a7c0b4809901362e3c31e8b7f057a20fa31ed2370c7936365728b471bde2be227dc1ff0aaa120470784c10b8e03346c6865f1ab6195c00e84c309f648dc74f816903521b9274fc1ff0aaa12047078ee12101383e5c88e0e9d3b197c36b854500f53a0640b87c50909383e06692bf1c1e3a0423e85c7019a195c00e81ff030a05a40d484810aaa01ec23d83d31d3a2d8c5bf87ed057a118274ec657030a05a404c809b0fc615540c2867f00f636f42ff86d51f913a2e36c84609c1f1c7c840463d8fc63f22252c7d516c5120606681ff0bb615542409091245d120638f84b120bd0dce02280410bfd08be8ac829509de08bc100c30f040103360ff8555019a0dcc3a2926e86e703340ff85db17fd0c0e8ac83e2819b2e4434980cd18da07fc2aa83030cfe06440c583d321850dae0cc8fae860712940ff86590cc6451433285db019a12a4258848108f618f41e98e9d18da0c0c73e848d0bfa0444409836b06e60154792928704de0b1c34b4cd196ce3672641caf916a62c2c1f79206894b0f4c0ff8641228a0ca47a340cd83fe0f4c0668555094a487c26044a58c82129431e914519063d1c1988d4699070cbc14883e698db1a94354801897eb1a5434c801894770c8c40949fd963a2cac5738b491e762b4245cc1d915a50b961ef82e508b9218e146807a897f001458641ff83fe11f42e384bf0c9918661018f32897f0f4c0ff84bf0c311a5e188839708b5186600e847d0b8e195476b817f117228ec35290c30031166e577820f15b5152612082f889f33e1c72e44bfa4e207fa205c30d00f50d662bc85870ffd08068ac82cc83ff17040ff840b019a17040ff8359107a13e41e9859b07a60334555820103fe0d643a287511ea6415425f854f1ade274c4e5886713a218645fa89fc840307fc2e0840b040203341ac85c103fe13e6636865502be35bc3a28751097e3db407e8e9e840307fc2e08201081719342a48f5284030f4c0668aab03fe1d14066875120aa35bc4c58753130e12341ac8999041e306c4cd8c29012e025402080430b824a3c34088b91ea601e403b83d3190507fe10081ff0b8203341e9840b09f20f4c06685c103fe08042058aab0d2e35bc32a88b9012a0f5c3c2883d0faa496234bc54922b1102e277884708162e7c4e689d310ca4af44e5440b89de102c6b788b9139a274c04a886b24b21a5c4e8440b89de192c1f083e306620a6c3bd809310ba4962100c20107a603340ff840b155617044314aab85fa192c1ed486390c6203c6688d6f15553346407864b1d150806205868103fe170406683d309de08048ad807700f215246b788b9139a010c0208095012e304c40c89db1852320e3be880f06fd1df693691eb1c1e468a277c32f1d950806100840b03fe03341ac83d3091a13bc374880f07be0f8477a877d02ce3fd44e689992406262a277c2010eb213bc27d840b03fe1704066835907a6166c34091f91ab64a8c2f342018e921cac38f840b03fe1704066835907a647c4641832f053a3b541004c8399a21a048fc864b190547e66b788b90efe3fd44e6899913961f0c53d4cd18faa1dfc3258cd0a3e31c7c20581ff0b8203341e9886390c6152419488630c960f9c14a840100f5218e32a83d70f0d0f6e19783da88171704326854922b6218c0ff80cd0b8245b414a83d307fe0f7c64f903d0815218e06681ff0b8245b414a871f0f021cac20581ff019a170427cc3ff22d907fe41e886303fe13e4768c6932445208611e82f883ff20840ff4dd38f8a2b8a0ffc5c1019a218c63688b91ba60cbc1e981ff07be0a5c352801683ff07fc8ad854f23f213e44318681091a0fa418892071da21ffc3e18e5c9da32d2c5a892d916ad07fe27c91f906b203342e0886318da22e46e9832f07a63b441ef8ed513d207fc352924a9da331b432a83d71f16484445c832f0d02006c40981fb0d4a005c18482f90f8621444ff8c7524ae390c1c091b290c703346e9832f0b820f4c76846ad847e0ddc135820089f3374c8fc85c1019a0f4c961816509f21d5482a91f1002e1f7414b823d060e0be227cd1f90eb213ec27c8863107a4a2424686ad251b1f746fe48638b820f4c4315207969a2d4c96c8b46a3f31c7c82fd08101993b46768829107fe0f7a768c64d0ca215240af807a9ba7170406683d323f21a046368d6f1172273404a89c718261a9c4e587c51c8620f492c4c138082010c9524a7b870a390a505c8651ba5253e9468ae69043380c06643db853a0f9a1acc0cd07a60c8c1ed83590aaa17848a2908d1da210321acc3db0b7603341918359129e282c27d85df104212f41b1881300f207d43a9822c9417)))) (q (q (q (ReplayFast.packedGroup 6 0x180408c9239a54201028cdcad5157a0fbc18a838702ee2a7c0698f2315b5207e7c78bd713b630a44298057103e2bb27c7c38507122afa40fc4210846015c5488a5d157e0e24024881f1c86278c4ed869112a230a47c74a578dfa295c5758ad7070a2f5c4ed8c2913c625446468aff152a29842e08e4310a61a0420f919b160a48e456081110c0204cc9548890a4731a240d3838517ae278c6468049208213928cdc1a7152a298431686b5088e2b0402490410d223e3e65d84c909d5295e3e18a570f013d4e0cd81269dc30e24024881d13c62544657c4e909d614fc2c941ff83fe1d246574ec987e20fcc1dd8f8f1f0532be1c783210b8239f437f87010e424aec8e2485992b2092a393c727019907fe3a3874906ae3b8442c872703fd21661ab87490e8e3b249118ee1195e2d545748afd070a326457e8b57161e0fbc18a8cb90d261b44223813310b2466c9174caf9ea62d4c5868b4f15ce2bec18a8385103a1bcc4ee89e312de2e942d5847f098a1a4c22386010bf204143018cae9ea749142dd905e9d9348e43168ec9156a2d4c5a78ae715f612fc1c286b51ea62062764cee11d922d345728af91616015c94b83ef2236170434989ff0ca2248c0a292769d9318b47648a9115d62bdc94b86b5102e3d4e4f18f5313b53b2640b89dd18ea38c44ed8c2913c62e944ee8a25152a2bfc56b8b091d920e143e2911b08fe390c262856d098e1a040d387ab0b820c6430089cf020a044405d918d15813b8677092230cb249645aa8b0f16ae2bf41f78447214549669228a4515022ad45a98b0d169e2b9c58e8afb16560c543e286f3070a20744ee89e313b630bc4b78ba51852404c2d7847f23b6415c6d384c904962dac2238857034a32ba922c86515ca2c6c57c8b0b16520fbc18a9245116e26a426084c50b821a4c2238601159e0414024925781c20e0c09252459972359c2238ace9dc33b8491ccb55161e2d5c574900915f93b867708b53161a2d3c5738afb01060e14608911a9dc33b845a6926315ca2be458589ed00ae48e2770c62d102e27745f489dd13c6276c63a8ba5185220dc9228a9115d62bdc94b86b51dc149161f78a25152a2b5c58483850f8a3b84379879323b6446c721868b12591dde1f287771ade195440885c707ca0f8414e841f24f548de1ff82bf07bd0d5e1ab87b519e6057c90fd15919c30ca46704bada28a3562355c6ab1759481e3ed87fe9c2316643ff435797220d5a29ac3310a69340e68188529bdf45142f54d5b89a2122a53dc6510c9a057c292807a930f059c5cf8f4707c2195c8a292030322152c33f477d84f60f7a325d2030c7b1b8c27e86e086af03343a48d5b06ae1bf476583692346481c37e8ecb06d2468c0b2843b07b618f21abcd5b0dfa0da47658749019a37bc325902b02ca06ec0dc83db048a1df470883570e691df60dd863d8e6a27a431e822a8c9737bc6ad86fd06d21d24066864b06461cd41148221048a1df40dd81b91dea0d5e1ab837c8efb1a0437e83691d96006400a92592502107c40b89db18521df40af84071c21192e37e83691d96295c5bf87810f0e1f0c325898703760ca41f349878d02005c00a903524b229ec4c3520786461cd41109206a4230cc44e6502b802a40aa6f7c7471bdd482636589d2a40f017c2e385c90125121620f87c309090da63ec8368a407196c92251f98c1e3da26f7c5c11bdd386670c822aa14b04cc3004a23803224ec5114ecb8a5e1f5c3bf4d5b9d96356c35286a923460ca484084390dfe1c044e581671d9e42921b5d145106e1b0c153836aa18710a4861513f8cb2178a82ec3f520b93b2e06687490e8e356c34086930d4a1aa4911913f0b823b2a8add14d106d44fe8ad8b4d1cea08cc1949081227e429421c8014a2b7456c2e0881713ba276c4f28ca518ea30a44cb885110aa33d495982e31f2a1f1453c8a3d169e2c645718b3d128a3e3454585e30bd618240698acd231a068c5b58b8523e30fd441b4a8b90aa21441719145106e1b0c1538a8aa2b7456c5208a7d15622ca45728b1b16a62d3457c8b3f0f8a39d44288237140227fc502897d135631d44cb9013098220cc7768f8d098e1e545bc515b902e27744ed89e518ea30a44cb88510f8a35a642a885105c64acc53c8a3d169e2c6459e8d691065448e3e8889c9ab71d1c6ad85bb1bdf420437f87011bde13ee8cf84faa123196482fc6030bc5356e2e08d5b1d970e3c73e872118f5356e6ad92230e8e1d247658ab914922a145968b5116aa2ba458f8b5715fa1bcc40b838513ba276c7ee8c751dda20dc41983e9056a1e4c44a8d950652109c1ef827b1fea21d47bd848f24113fd610288a3862e08dc4514ecb9ab6488c3a387490c5a3b2c5208ab115ca2c6c5a98b4d15f22cfc37987c5084e3fd44d489af174a31d44da8953132e280c77690b7106e446c4288e3d0f261e540d3892d00ce0b3c16d896111221dcc8628acf00de145a7facb4d098237142628233245e46e43154ecb8b82356c91187470e9203347658ff49da714ac00c4ecb902e27944cb89db1852278c5d289dd18ea3724194842720be20dc1f483e11d96059c769505f948a2ad45a08b2b169e2b9c58e8afb1c7a1f1423f8dc5070a3f7442884c70d161eaa765c427065217041f083df02ce191482f82971daa22441bf862b020a3b2c2fc505f8542) (ReplayFast.packedGroup 6 0x13648ad8b3b1dda1a243458fdd106e0fd492287d11c960214968cbf7257d49164f18ba513ba30bc82b873b047202128adc8170efb278c5d28a7515521a0431686b50efa214c692c7c3196b169c3058f390dba1e9c901477d909e069c39d8739047213d62b68690863f020c3ac8f8b0efa0c7c5a28ae3196a456c27a8bc913b630a49228b4e89eb2b8c40c838107122b3419084f51a4a3f5a922c8510fa233d451e8a79155a13644ee89e5194a32cc63a89971ef2477489f8b3d128a437c913c067170a25b45b5859121561b1a89fc5bb0c2e44fa8eec48d1c1a03328adcae3168a3e2c5c8915a9c370aec70d515b902e276c6148b27169e215420f8a3d14f22ab419989dd13ca32946598c75132e36dc8568b3d22b60e041c48acd0c4a0764790845f0cb645d28adcaad14f228f442887d1248942b685b8945049a456a65ac31f01062d143be8f8b0eb22e4440b89dd13b630a45a78ae3196a1a042dd860523ba489c2fd84d10bc617a408b80410cc248fa65ac681196a0e2482d8acc996b32cc59389e3174a445c6468f79185e28f453c8aad196a328c9228b3d0d164b0c0458207046e242c856524599663de463a8d3d24894b0e34580d8996b32cc7bc8cb4a57f002c11b84cd0e7d36de24f87970e2532d65938a3d14f22ab44278db6935b15a4862431f8efa020c3ac831f196a26b49388ae6a4f7466c4ee4cb59f16136493d8b9107024b0c65a92bf15694b0e3e28e5c996b36147c584d9102e32cc67589e313b62e946148dc5196a11fa95fc3211b0a4aee6598c751db149ee5c8927a996b446c3e28cb4a4f720644ed8c292236278c5d2847f13ba32cc6758c750f8a1dd4721927b196b069c2b689b5047200ec0458e4b12622fdc21292a5196a25ba952c56d08e6133293dcab506420e3c76c4cb5863a0f043d5847117710c7e5c8808315c21f143be8f8b0eb22d2418f8cb507122b2c190921309ea34968ba8557019932d65eb89e3174a49ea18fc33309b20c7c1c48acb196a45c46e243b983b2349218fcb25169229d45548a390f8a3e2c5eb8e4313ba278c4ed8ba5185211fc8ed9057223615b41b781a71e9a392c4b78bf7254a0c7c1dc8e2aa54b00242665287841e0e1440c89dd19661c5c24b89e3174a323450a9286a5130e1444e89bb0f3e01848a4831910854a1e1c2881913c62e9482b87390e76276c61489dd1c86214c2b681a706de1eac7a690fea4b3169c90bc60b0db91df65c8877ca1bb3d0c3b9477d81061df45408ab516922d3c573926115f60e1440c8e430eea278c4ed8239174a30a490b847e8efb020c7c587590efa49645a28af721ba2b8a940c93f094143761c28bd713c62e944f2899713b630a44ee8c751966284c3cb87990f1628f453c8aad09b249ec3e187cf1e722cf4776892d00ce42ac345896d21b949ee721926fa4de1ce292ccf8b24b249c68cd8d84a4df1314936c68123b949663e28aa914ea2b8457a838517ae390c4f189db174a30a423f91db242f446c2b681a700ae13923becf8b0efa2ab453c8a3d168a2bdc5718b27070a284c1078bd70f321e5c4ee89e313b632cc63a8cb9191a2e9490b8a511147285424b88a2a48b3ce43e18db691470e147768fdd1132225448088750512228a79cc5a70c161a4c7e492030db936de5eb89db1852278c5d289dd185e390c39c9057178615b40d380d8925b1f3c79c477d9f1636143e28cb318ea26d49229297125a36746db878d24be0fa43b78329084e1df2496c7c514722b8457a8b3b102e0e144f189db1c862e94614868b23b624b488d52458b82182c34985f9098a32d423f5239841e36728eec605245d466e63a8da8925b20cc41b8da90f262aa44968af4a23f041409350b9820a0dea849c117203713440224f53a33a0de2770c7c51611020e5c880829cdf03cc86a4d9b8a161db25aed093203513d630f84f48e4f089c37e8d9b0e69158e084804089eb16ec5ae43578c0213d42fd41ff93ba31d465283ef1c761e2c2b1408386ae1c9c0ff86fd0f42020c77087350452088489585311cde272a770cb570e922d543d0872715d22bf458783ef062a1bf439a8385040642e2737c5c91cf9020e04181ff0dfa37be2e08e7c995f16ec07d8dee98b71704911886524061a4c4e981f382ba1942041c1ff0f421d2439380830b821bf439a881313d207cc1968b7f1399233643e896d195d158e4928a01078e214c13d8e6e81070d5c0ff87a10dfa3b2c3a387490e4e020c911911f10d221945868ae7070a20744ee8cb91ed62c7455a8a81148a1704349844715a2071c2b187c30f9e1f443bf88cd0a6204cc0c98601233e48e22b1c049070a20744f28cad13b630a44f18ba512a22ad45408a450c5a3b8442b8c5b034a1a44264856309d506960d28f5298b70b3c11c8b7d0e8204642628c5a9dc30e1440e89e3174a415c4ee8cb9038e01247b589e5195a25442108423119a132427484eb0e7214fc37a8fcd112a21d446780d5039204a2466c049070a20744f28cad13c6323443e808b113a25b448588cd1dc20bfc0e484c704ae34c452bc0d50f55207e1f78315078d020e316881f15022ad45868ae7163a2bec25f8083070a1ad440c844713b627945688c29195a0124429885519461f4434890ab23b9207e2e086fd0c5a295c94b86b50d26111c8cd881f0f861dfc2988133233e)) (q (ReplayFast.packedGroup 6 0x20c18f875909b2190451c8aa914ea2d244218b3b102e27744ed89e5194a251463a8c29132e42dc41b885119ea1afc15a87d10a82489a320c06101060c7c3ac84d90c82287452c8a8d15ce210c56f881713ba278c4ed89e5194a251463a8d25174a30a44cb90b7222e33d43cc92269087210c66683810b4e019442888550f86107c7fb917103ae1a6434a846306124b32421c5a700ca390c3e1869322e1190603088430c8237e4959464190860184041875909b219045348b2b145a2c8c40b89dd13c6276c4f28ca5196634945d28c29132e25147bc928719ea489a3d8ccf51f062152320c8170c820e241c2838110861bac0308083063e27744f189db13ca32946598c75174a30a44cb8ceb1fda214442a87c3083e1ec403b80790a6e47ac40787050e0608b46d58afb15a2274c0848c629b5742b441b8dab15e51ec603089db185221443e18cf5010619041c28843063e1d6493c89db185221543d892c315f51ec64ed8c2919ea1364939464190861bac0308083063e1d6426c88191c8627744f189db13ca1f0c3e787d119662e94614899723ba3fb490d927900ee01e429b87a50a52168c8f5855b101e19047ee8b410d861afc85587b09fbb276c6148855083e1bac4f18ba51fda27746598ceb13ca265c63a8ca51ef23f7441b90ad07d20f8458283f31f0549e64ed8c2910aa107c4ee8cb309b249cc35286a916fa49e457d84bf10e2456414d878b193d49e635486a516fa0c2420f9278a437020c3ac84d900c2210c40c89db1852215420f8e430f860c7c944807700f214dc29491eb101a203c38287030cae08b496d89d3130e031c90d84bea5b71bac40c89db13ba32cc67589e3174a3fb472187cf185227944cb8c75194a3f7441b90ad07d22bcc4e892d9818e0d92944c0830eb2136403088430dd620644ed89dd196633ac4f18ba51fda390c3e887cf185221544f28997191a32e418f875b24e62d049618afb129e21c460d8543092e4a240cc86c2a587170420f9175071e0c8422f8fb518c606ac7628a2f0ca149ce4ed8c2910aa107c37589e3174a3fb44ee8cb319d627944cb8c75194a34947bc8fdd215a2bcc30c9245960a416e8318f8290870184041831f0eb2169c032884307020e2482d86990d2a33342d3885110aa1f0c20f8ff70cbe075c79084630c4a0c24778505b8b4e019440b89db1852491442848438d26210a7fbcd0f24e532d63ec830908523984230484381060c7c3ac85a700ca01849228e428c33423419184fd87c20f7c0af90fe80c32e4403040bf817e048a0ffcff717860b5416f8250810b081c38885d71cd205ec6dd40658f4a03348404061810a020c18f875909b2018450e8a59151a2b9c0328adf102e27744f189db13ca31d46928ba51852265c85b91170f3213f2032c8170b4e1ad454686eb0d0218b44ee89db196630a48ee908122e21f0c27a8bc280c3205c0ff80850dd61a04041831f0eb2277465991dd00c20e24032905b15a101964f18ba5250e27944cb89dd19663de430c89dd1a4a1bac4f18ba51fda32cc67589e5132e276c6148c750d02136403284fd8d121a2c44e92c3154d08362c886c880cb416c564406193c62e9494386eb1fda27746598ceb191a30bc26c84fd156a2cac5a086890d1632d45b5889d1c96018403289e1041a0abc4458bf70e2e096495f8497009a3d3442180d70ba14b46082812289fb27944cb861913ba32cc7bc8d2513c62e9494386eb1fda33ac4f2899718ea136427e8b230d121a2c5b5889d170a4b0e4b38591106e27c60bc86c889fb27746598f7913c62e9494386eb1fda276c614868109b218b465a84f51786328c3e186911fba064c579919f245e13f44f8519f871e0c8426984d1233a297c8d949f1871e0c842e08efd233e46748d9870313e132d64f18ba5250e1bac7f689dd196633ac61786890d164b0c9688e4a8c3302a405286c9154907fe40b80830eb2169c04286eb0d020c7c4ee89e3196632348ee81ff2102186465a917522e21fb43eb87d916fa4b560e88dc2a50f08e43e890ec996b169c84092868c33169c30c8389196a2a2230cc6191ff94a1e4ed8c290d6a1a0431684f510a649163e191718b4e456c3d38fc8a2b701ec0eb864aa29745d41908427219a0f7c87fc29500f542063d285290cb6156a692cc7521bd07fe37589e3174a3fb44ee8cb319d632343408def03fe2bec5958d25250d3fb601e803b0e7d07fe4ed8c290c5a1ad427a81fe9fbb1bac4ee8cb31b6e3de467589e3174a31d41078eed0e2e2e146ca8895092e250c95f8f7b21fe21d227ac6eb13b630a44f18ba5222e213c0d390ed0e7200ec27a4def95220e1483f408581060c7c3ac8ae1172202123bec65d1ec5021640b89db18522d24042877d0dd237ba3bec9e3174a277463a8b2514ea2aa451c875b09b21df459d86890d1642dc41b82b51fba1f440458e4b16d627045fb879d257e150c7f84fdd93c62e944ee8c2f14ea2aa451c90570e7608e48b88acb07123fb265ac6251ed107fe42987c30d0232d2042cb49164a29d45548a3915ea0e1440b89dd185e31d404288050dea1bdc77681ff167642dc7ee88370b9e21d41fa914a83ff205c40386e90d0207fc02b9081160d07fe42981ff0f862c1c19484271a660a5432581d723d50216592881713c62e944ee8c75185e0e1453a8aa91472) (ReplayFast.packedGroup 6 0x296e5c7830f23a10f465c8800f01062d1c5a983d1084b10944214931a3da4a5a421cb4d0c831f14444442581062d1c5a98b4d0f1a2b942128b0b0c822be452d88708c832d341c784fd8642466c4d489ff1b8a446c1198e70884b2b945a686eb076e466c5a68ab114fa26a44ff84c123b6446c2b690f887a3003c5a98083019a2b945a387590c822be410788430b7610941e88b0b252e0fbc18a86170cb22aac2f28a0101a6244c1a643d181061d64007864115ca2d1c57c8843084a24b42e58b53019a1bac5588a4109b245641e88a0113fe122463a8d8d1ef23bb486f8067127e128423689370626109c27e477d9aae273438191a4884b24b4066868123da0014585877d22b20c7c27784249087003c3208083019a1d645fa80051616210c49884258b8210944e68df38b82059c1988987190e0f9c354829b0029355e382832f1aad2fd60418759001e377a555c8551556015c5854aab8b4e01948ac885110aa1f0c20f87ff22e22aac27e830917ea48426efc5a70d26182c79c877d0dca1f640e8902a92630bf4277852922b119060078083019a1d6449886409b57019c5c2896d16d616446ef4931925a45d42dd8605084a41242f4914501e60c3c6ad89cc8c83003c5a98083019a2d1c57287591652190459f893116163bf46d58b8b0dd601845588a7d148213642e084250d521a9481587d92542273405990cf140227fc50289ab18ea265c8318067112a25b47ce87cf20ae37ca867c855083e0e3c52f4dab89b21df48ce90cf0f9e33d46d58a00a19f2e2c3758061156229048ad89ff140a31d44cb906300ce25b4867515b8dd62cfc0308ab114fa290442888550fa2416c4f989f70912265c24f50cf967e3e762c886be9dfb003c0418b4715ca2d4c59487590dd6190459f8b8b12622c2c0308ab114fa290426c86810d121a2c2e08e63079601dc29486571b7a0d5a731c689156229f4520841f109e416c4f98dab93560c841c790ed04660dda1e5c6eb07961f44867928687972dac7258bf707952e2e7bc87991cc50f2e47d875b170a05bc83183f30cfe27cc4f68651135624840a292bf050e0f2a498c32307fa210c30c8b7107be14a4117816505361c0c765801890870c7c29787d705fa48743c28dc922a2321a3bec7d70b3a134c77e46418b4e190434c869520561f646fe46418b4e01948ba915b22e20c3c3eb87d925aa40aa18fc43b087240aa117c2fd02ce2732048c61901222ac453e8a410f861f445b58b8502de01ec33f8eab173e2732030c7971cc636da007c0830eb20c7c030800f15c208bc3c587a30f4e343c5a488a715ea0e1440c89dd18ea38ec50e8b06845f003c0418759063e0184496822f0cc61df43208b8b1b5508be0668083001e2b84030831f0eb224c47ce8af5000a0e14583881913b630a41e88083001e2b847ce8af5070a20644ed8c29063e01844988005160e2d240668759125a1a0442187c31786107c117913fa28a45ba7cec00f01060c7c030893116762d240668a75155228e43ac892d102e27744ed89e5194a31d461489971f3a251442a841f0c3209345834f9d925a45d42dd86810c0a41242f4914501e60c3c21283731ab70a4c92844258e0614c46ad400f80c22f240418759063e018400787a70fe2343c8a2842501061d6445380050f161bac50e8aeb14262b5a50ec15f08023382453d1450b7632bc07d9224884b185c3738187114d003e0418759063e01844968425019a24c40078ae715be28740028ad71bdf45642138df887a321443e183d0943b2a3452c8a1d09b235cc4ee89e313b6279465289451a4a2e946148997222e33d491382a7174332bc03d400f81061d6418f8061125a10940668931001e205c002892d09b227744f189db197232346148def10a221543e1841f17420f4425f89e3174a4a1c3758fed13ba32cc675913e87a324b41e8904897432bcc582820f070a456427e83d106262e8486a400f89b2205c8ba86eb13ba278c4ed89e519662e94614899719d63fb49438855083e003c5a0838f1f3a117a007c9db1852215467a89e5132e27746598d251ef2003c959913f93ba32cc7bc8d2513b630a467a89e5132e32944a29226801f107c30c8aa5160a3e0c0b7838f001e01ec50b82bb043a2dfc4e8501b9dda2e1a498c0cd010644fc3ac442581061d6418f8061084a24b63d285290b4612cc330855a884b0c7c0308681084a1e9c8a28bad1526346c37591dd21a9109606680830eb20c7c030868123da24b440b8ae715be18143458689151a296450e85bb13ba278c4ed8c751a4a2e94614911716d6022c498842515ae418c5c28a63054e01ea212cc29076e210c3e1842510a524b66668817019a1bac0418759063e018434091ed13c62e948f5892d109e49ba496c6eb13c62e947f689dd196633ac6468c7510a6406c00284bf1bde2bac5828f791dda1a2c496501b90a61f0c3409039228a3aac2dd86050bd249b4079901aa3d7456442187c310a6107c6fcc32909f9210e8ac86811bf20f448b7830f052a3aac92d43d1a2b24514421822f061e0f4281ccd590d9639bc86a929b24793f768468323083e13f26fcd08d06464124421d145052a210c3c24061972201825c5d157171536ae0028b06908b005481c48438c8a0f9224fc6c30d7e42ac44e89670b22127c2a087128c831064422406180c2))) (q (q (ReplayFast.packedGroup 6 0x9ac915516f864e172432b80c7241d09ae1358360a2b7007c3819198a26703644ee8c75106e003c3aa8333051e4234419912107e61e5c15a83e922661a24345914f04320c949159151864a08648fa514f93b630a44f18ba5006a25cc49992d6a2672c5451a8b23154a29c44e8849d1b2a07747bd8e68a2431e5c4ee8c2f15fe2c045128a95213f12742eb817b229907ce2e481f2a11b1a04066826d00f6480c2e08651030605fc6674de98fb24a82147c0d90106003c1478b49160e205c4ee8c751bd21ab67188af48be30c3403a80790446391c8ba83a3199e3e741b3907101fd0a3e03a80cd01b21a040078755051e16ec8468b0d0dd6205c4ee89e313b6248c5d28c2921f2427c57d83150d5a274c08b832d0bf6180409984d70fae17c42dd85dd01a22c340a286451b7a1e146a5827b079e107c6bd46ad8e0a0a4c7558ecb0f861f644298b7d083e46ec356509f80f2088c84f888313a543e63818531091624446a5509f8b7629fa846c0830d0203641478c49054e003c6f4881713ba278c4ed8c75174a30a478ec83710661e5c78e86890d16229c71883f31522288452e92d6914f28944534f1d960a38c457948a795d6298454a88a69bd3088c03c9175258d31262dd80790cb23144365929924a644ca147c0d90d0231241474c738b82194432684819b7a4292147c00f102e276c6e486cb00ea0a3c240908d0b9219446de816305463c32240c70505263aac76587d9002e46ec639428f9b921b2c007830d00f2088c4c385c90ca2058c786828f0901261e111807922ea42044c34c499892036400788171e3a01d434089db213e172432892c51b7a058c6f4509f8d021b2c03a908d0e0a3aac76587eb0fb21b8c0e88016a11b26640498985062a05a4375890d0b561942840c21705260b3278ec6811c8f088c186807500f20e8c8ba8df51f3a4b2c1b38f0d01fd312615380d90eb6003c3aa8247189210947238f1c884b29145408b1d16562bec375849d0216205c734820913ba278c2d885af10ea3dec6178de112a226fc44585d70f3e03842124f1d861a1a0441b83e91e3a1c0c29883d51d964aa423081d100313c76186908103a21b6483887ff1e3a1f5c3ec8016a1030c3441b83e91d0941c60e886d9229e1ffa7cec3af1e7307642324f1d930a38c44cc4c49801e088c186807922ea31241668703051e3b2c6fa80189dfb29145408ab5163a2cac58686eb093a042c40b8e6913ba278c4048923174a423c0ef81e121da213c2b887d1079e06843484c4984460c3403c868122ea0b34149828f130e172462486570a5e00546fac1d1199d312619392d8930f00fc0218931874609ba06cc6810106003c3aa80d90f161e9c89f881713ba32cc63a8d3d1692121658e8c4916550f460c486e281b31a04041800f07a603645a48485227e205c4ee8c7507a1121604180d91692003c3aa868107a6033440b89dd18ea121441b85c107d20f448b68931053a0a6c4c5898702ce19fc2948656926337d429a867f13161b1629482fc87a301e41e8448593ba31d45a483d304da1b14901807b173e45b40af848513151b161e983d1852a20dc1f482010a6a085c4c540d98106003c06c83d10d0244fc14a86c5126131ce11f929e92631a0489f83cb052a0a9c1e9893107fe14d2498c9d1133200d4499897313a61a24345881713ba278c4ed8c751a4a2e9461488a79dda4b5a1e8c5bb0d020f4c32c8c51173e45b40af86590b760f2c1868295019a09b41ff820104d611940ec80fd2265036600787550d02229c1e88c731262205c4f18ba50dd63fb44ee8cb319d6276c6148c75185e1a041e98efd053a0a6c2e089870cfe14a432b816722a2266401089d1137a25cc4e98c130d121a2c08591171a9a082406c4987831e057c32b852f0266261c735c0410c01261e19889871cd6005277ec6811bea19fc29487850f0e1f5c3ec880d0cae05945114df582be064419483e498e7003c3aa8681114e0f441e98c7312610f4e38185311d960da41e94c73801e0c446394d8d831e0d9a639c6eb001e1d5434088a7102e0f444ed8c2907462d841fe8d8d053a37d42948efd0b9231ca77ec9bd007e010c738d255021537d61fe8323224201ea6c6c32317ea14d41ef8529083e0bf43c289d30f862f0a5fac32320e201ea1e8cdc9061a1b2c14a80790dd60f4250eceab253e1f0c78e4485901a1212453c0cd0d02003c3aa88a7240624c62e0916c890b0a741ed84850f01229e375826d052a0c345bf83d08d8b1c1410b832f23ed0f468ac83d116c11096025854109d90f4616685350406085c08589bc84d30334134826d8b4a4202134c3d104d209b484f43cb880a0c341e543d1864642341e5807b2406057c3658b9f07ca0a74020804318810f2e14a82230599003e5c8800f01062d1c5a98425001e28745858b5301060f443f287f30f162b945a38ab114821d6426c87a71a1e1e940b783cb17ea2cfc0028931037e1b144538b288d8b1bac4198061171627b44fb8b851852265c4b486c519ea16425facb0b15ca480c0eb8f210c4a2b3c4988aab95f20fbc6fa49318822370a1e5c16f16162b9434083cb114e24c21e5c68116162d4c3758ab114fa290426c8b2915562cfc344868b00c22e2c2e08f8307952aae3409170943b003c5a98083168e10941e88a1d1a1d1dde191908d0eed) (ReplayFast.packedGroup 6 0x38c458541f381b202445858b2916a6003c3aa8b1b01062d1c5588a7d14821a04123862d0666213c59f8ff101b218b400782470106290453e8ab1168e1d5458d8b53165202445858333109e2cfc34085f122b607ca427c49d0dd601846bc879918e609a44f989ed091225f44d58921109d31ce24e86eb140227fc244897d1356248c427cbd3109e173a0f9c0cd240607ca2f8c0910d02003c3aa80750be2372463945f1801e1a042f8484fa11e16bc0ef81e121da213c2b8916b03423f82048c0d916522d4c00787551636020c5a38ab114fa2904340809115f22dec59f8f191fe31fc43d3826b1a1d3c6678c8ff096f7127437586890d1601846bc90910f3227cc244897d16f542463758d4d1dda365444e87d1203626a44ff9053a1da0b7c429501b893a32cc6178b7a9fe30f4c066826d240601ec8b68b9f02be20344e683db053a46640d6915d0f013c661e9800f061a26361ff822e8797175c2e780e31b75024606c8b2916a6003c3aa8b1b01062d1c048878b1af10246191800f0eaa036458d8083168e2ca424e8b530dd601846bc8799012228044ff848912fa31d45e985d7106e080c78c428f8f4e0f2a134c6890d16418c82d8d952246214a117c2950a6a42044e641f384da01ec4c681f31399024634083d304d22cfc344868b0b820244294822f0cad03f607f836681b3020c0078755048e18b406c8f8b01fa2aa453a8f87162e0a3c5a240fd81b2020c7c5800f0eaa091c31680fd15022ad45a78b1d24c20a3e40b89dd13c6276c4da8ba51852371423f911b05be15b41b784c7034e392c4ac88eb0e7a079c11d40fd851e0364041800f102e3e2c07e4efd8a9a1932764caf707de2c2207ec9dd196647743aa80fd13ba466c4ee8c75161234844ed8c2913c62e944ee8c75155a29e451e8b091a4a445c68d914f0d121a2c8318b869a3716ec8484931846624c207ec9db1852278c5d289dd18ea16ec340919b155a29e451e8d25222e03f48a28bad173e193453d815f02ca271c03d85470a42005c183823d1d922bdc6a68d1b0d02180c36e4ec98432435407c8055126103f64ee919b09ea0a9c4ed8c2913c62e944ee8c75155a29e451e8af71a4a445c07e8d1ba29e1a24345901a81fb0c3403a85bb0d0219645cf83ff1f3a03f42f2c6030bc913d603c82230646436a147c0d901063e2c00787550c5a0a3c51c8aa914ea3e1c58b8b451692205c4ee89e313b631d44da8ba51852371423f911b05be15b426381a706de1a4447d8959216e20dc3ca87931d92145c86e428f81b2020c7c5800f0eaa0a3c3c58bf309ea205a5f9cd1b090913d64ee91331966427a147c08301b23e2c00787550c5a0a3c40b89e313b613d45d28c29148a2a0455a8b4f163a2cac5868dc508fe446c085849d1fe113d67c589dd0d5a3e2c4ee8cb3226636dc4ed8c2913c62e9463a8c2f066613d4890914f0d121a2c8318da9216e33ec5568a790f324b5a27ac9dd18ea36a435a91331f162ab458c810b093a080c5f984f50b4a414c18887fe851f03640418f8b001e1d5440b89e313b60a3c5d28c29148a2a0455a8b4f163a2cac6e2847f22363bf4085428f93ba0a3c356514fa4f62cf2147c9dd076e0a3a7f8c1df0ada3fc41254bf397e62772899d27b164d427e6c4927b16312fce63a8c2f1b5245d458c8b27074612745f94efd893a0b7c0ef8ff106dd10165cf80750646101411191f48d7b22344b4804b21e51ab66598c2f18ea36a441b8b19164e2bdc5e9849d068a175a147c333185e31d46d48833106e2ab451e8b19164e1e5c84f40d98d02020c06c878b0fe21e9c687828f169209ac40b8b3b13ba31d485b428f81b2343c3d3878b0d02020c0078755051e16ec8a28bad0c9a060482a90d4851f205c4ee8cb318ea20cc242426ba4061b8c0bf8c8881b303643408083051e456c35e826b0b76451477e8bac84d7036404186bd160e2d2440b89dd18ea09ac356508d8c1e1b82135c6bd01b20a3c8ad86810106170413586511dfb1934294807b02b205748cc898a84d7003c041881713ba31d45a483a3106e0fa477e832704d53bf68ad898b04320d9c0c791508d7b0a3c06680d90eb61a040078755048e3c7435e8b1d16561bac085881713ba32cc24282b31dfa0ccc2124efd96562c74375810b102e277465984850566278c5d28923093a2c3455a8a81148a18b477e8b410d121a2c7348fe1901216c484781df03c243b442787d1079e0f1c44b81751fc13bf65958b1d0dd6042c159862d0d6a3bf278ec5bb228a2eb432685291526435235ec81701b20a3c007875513ba278c4ed8c75174a30a484686bd106e20cc15a8f1c8d7b456c066868104da480c03d81f302de1ad434091330d7a26368cc815919111af64ee8c2f0d0200844cc89bd093a0fbc76b86bd131944ce4ed8c2913c62e944ee8c750c5a2bac5128a61152a26146a68d25222e46646ca84f50326328c44e508d851e0364340800f211a44cc8a785c90ca219340ae9164a29f1d54199912113ba456c123916f0d121a2c4ee8c7522b6418c41b883307d20ad43cb914f04320c9441451998e0a3b2c6f4cde9002d45be6598b15146a2c8c53889d10dd612740ee8d8917a61e648478e68a243277463a8aff160235e48908836a267003c06c828f13ba31d48ad8681226620dc19383e904d745bc294807b031e)) (q (ReplayFast.packedGroup 6 0x43e41b589d3072e297a1b5d145054e4acc63a8d2506d6491223cc09110aa21443e1800f083e11e22f8c6590da2415468d426d999a09b228dc3db0fca05948cc43dd8e0a0a745e2832f1bae1e0429780750f1644fc5e886a9040602bc92543d78b7614c487c815f0cca1952136c26d051f0364048800f10aa107c42887c30b760c442f887a50a5244b43c283d7256109b606c80910106003c66687550b7619641ee806510a221543e1841f051e09b21eec0cd20aa3e0468742618122003c3aa8b1d04c20f74576900b15fd0f763aa8aff153229945148d15132a27cc5008855083e216458a9063049909860078755163a0364048826115da0f7440b89dd13b631d46928c291a9a3bb45148a99162a299467a88510fa2205c662922687bb01946f7428f8622456423086db03ae3fda136c5bb0bc509863aa8323051e451413087a50a520bf46b789bd0e0641b2130d1450c322fd403d83dd195e1ddc06640d98eb60244041800f0eaa18b406c8a4114fa2ac45a38b1b16a62ca4375849d1afe098457c842513fe214442a87c304da2c2c21180611af238c43cc89f3109e25f407185d688f30e5c188875500ca118c22e81d703a2076403d8ff700aa0b1c2cf826f048202b2136c41f16522d4c58d8d790f1609b2212c49d0dd632cc63a8bd31b6e353477682091b2a22544ab8f7b0a3625bc18c8875098e11e2130cb5316521d5458d842513fe215420f90cf064209846a89193023208fc0218d79015a1c0c3c58eca884b2ca43758755163612746598c2f18ea2f4c10188370bae0fa406991e484db37cc3be40d98122020c0078755048e09b406c842516922c1c8058af4884b1d6c37584250f62226c580900b15dd24c610492c091371bac6bf849d0216205c01489dd13c6276c6598c2f18ea34944a88ba5185236245fe8fed10aa1e64498905b15d51ec65148a6515322bfc576881713ba276c63a8d251852348477687b08acb15bc2b2907881b303645a4881713ba276c63a8c2910a221543e1841f1aae37cc4c587030a6234f43bf40d98eb61d5412386eb01b2109658e8b2b15f6042c108842481b31bac3aa889b102e27744f189db13ca32946598ba51852265c67591171fda33d495980d916c230a46928c75185e32cc375849d021636241598931215a2bca06cc0d91621226e032881713b630a444d885492633bb41048d951ef62434493c33f0ba5226e20f85f1a2b237e2136c75b0122020c007875504da17c45408ab516922c745958bf3161a1bac6bf810b102e0acc4ed89e51852265c42a841f049621644b88b411f1a1e7a2f8c0910106003c2f883330eaa28e45548a75162e205c4ee89db13ca329463a8c29132e215420f885916763e34856485980ca20a22f8c26d0666024437585f11afe216440b89dd13c6276c4f28ca5196631d46928ba51852265c6758fed10aa4acc44d8b0111ff348482d489b90aa349463a8cb30dd636243cc90ad248921660488859001d127e186849e8be31bac1998091001e1d542f8885980ca333442a841f10530c441d1917508b901962d280648be32c4454c8a651452205c58a89dd13b62794652806118ea30a44cb90ac893f0e8c207845c84db020c007875504da2c74595881713ca265c4ed8c2916922fcc375810b05662ad4540875b012235fc42885f10fa22d047c6879f1376227414cd0ab0d8509b6048808305320ccc51c8aa914ea205c4ee89db13ca329463a8c29132e215420f86190a6e1e94066826d215a2cea14cc00f0532127c5b045f1902e27744ed8cb31852477442a826d1fb9127e37583230216080c1fe88288533003c0488755102e2c4454c8a650dd627744f189db13ca32cc5d28c29132e477488b8cf510aa107c30c826d01b3127c58a40918106003c3aa862d01b229f45588b4716362d4c3758091169a1e343e2829915f217c45858c831c76126c24889f313ea27b44d589b9185213043b688530ada216428b45f1969a20843e286eb16362ac453e8a41076e466c4d489ff09823714429856d05be069c045889d120217c2410ca9716ce35322f8c78d1e862efc3b783f7136e36542448dc085332d4c1d184fc83e737144298233083e04561908376812303645a98681001e02442dd81f315f217c45858315022a45145d686cb0c9a0514294852f00f605640ae902b139a1f6418382991042466420f878b124d04565858af90b76020c5a386eb001e1d5458d868100ea1e9c1868c49019a498c4f984891356370487c89f3122627dc59f868b0d120a9c18a83ef0b762ac453e8a410d02213c47f8fc51dd203740e2805507020d3444d8203028a09bc32b8c87048208fc0568133022a27322f8c681227e1e9c18683d3131907ce04885bb0d02003c3aa808303e64514365864d251e14a45d041f381b2003c340809103e62c2c2dd8b5301062d1c375875516360a9c03a87a7061a312411180cd167e46fc02a85f113e612244d58dc121f231cc3e1893098e7398c920493180f23aac44189cc909f36547c1889d0fa249022f8d0df20c61a2c3448ab114fa29041348d95140222744d587d1126243b20f9c28f227d024606c8b5301062d1c375800f0eaa2c6c594849d012207cc57c85f11a9a1e6493a45f1948229f45588b0b062a1bac2f889f3091225f449b8dc117a616c42d7820910ea22540718fde8be3) (ReplayFast.packedGroup 6 0x1bac911849f0eb1058e03c8b0d01062d2459587a70d9610143ac8e4715f60c540b182bd0aea074437187eb0f024a6c40686508aeb1b2c3d380752332274c2e492c50ca2135c243cdbd0c01058e3d3830f0dd63e744218ad10b92478c1c3865113ba058c3208f0d04064b2a202c63d22e207443eb87d916f90a5e00788651656488c23c8b9f0f621d541888405109e121c2d286e30b821b440e88a7b0a9a14844e987ff16fa0cbc14b82f715660f7c76b83e907fa115402a8ad115f609bc07091e3070e080c88589dc890f01ec0af826b090e15d4329484f973e0194365916d00f645644e9881102be0a741f24405801e219491187b10eaa2c741888479173e020c5a486eb07fe3e744218b4f24c210143c5848513361b445de8d9a880b2e7c18883ff10862d3c568807916561bac2028afb23c6277465989b517a6080c36882010a1609ec3b9484380ea343c84092088f63003c041922308f21df692c875888f32e4423c4777803235c223cc4790db73b440074619a2b210a423044799722020c30c875908f2003c432922316922c74595865b24060c4424e86db169e1df48ba87768efb3e7402a8ad109f22bec1d1822309c20d9c11980d319f2371236dc6db0eef2bec27c844715a11b6e32f8d0f0622480c32d882922ea333c1ea908120e2274a30cc4790106003c43487550c322e3c32e825b15be2cec5918af304da1bac356c20f070a3264320ccb319723cd44b746198106003c432922316921bac30c8b4f093f182c24f46198cb6169c43291710fae1f645be81d10a8f182c37244798106003c43284790eb2151c5c7830d23a1151e041875924462d2458e8b2b0cb60c448ac849d1f3a2b4427c8afb084e20a228dc01b01fd13e675d91e289c30e8c111826e88f3296c041800f10ca21a423c8f8b24462d245a7865b22b2383c24fc5a70eaa2b9c7b4805315a20e2440e89dd13c632cc5d291dd1bd611fa23cc08308f21d6424f8667171e19743d19157061a0a541e990810a6a274224fd22300ca197c901831122b2343c14a908107a614d44e9447980e61d5491185a700ca197c9018ff71a1e0a543eb87d904022df481e8165085607448f481bc884b23e47a1436b91f625647a1873c863f0cfc011400f9722003a149c397051f0f7452f807084db2c1418a8af284c302a405286c881b3107c5c98091872e3472043c7170a861e7a007c0830122021c0078b4710862d4a007c0870122020c27c8091010e09b4041800f0eaa024404380d91f1609846bf881713ba278c4ed8cb318ea34945d28c2919d63fb442888550f8a3b8455688fe84c3190458c40d9810e024400787550106036427c80830be209b47c58ccd10a2215467a87c30f8a1f4420f8aad14f228f458c8b3d102e27744f189e5194a31d45d2899704c23ef444e819321561b1c194839714be162c6a883dd046609040218cd3015a3b4c6368b9c84c31e646ec82b11069036627c826d01b20982136d2611cb909866668f8b0c5a214442a8cf50f861f1420f8aad14f228f458c8b27093a205c91089dd132a27cc65984251ad2362457b86d10f160c4441485470ffd036612380d91f1629145408ab5169e2c74595926117e648cc24e810b10a21e443c781df1cd227fc80d908e81b333347c5885110aa1f1420f8b19164e127440b922113ba26544f986ad1ad2127c901408784c20a3c585826d001e1d5458d809116a6020c5a386eb1afe2ac453e8a4101b216ec2e5875b0c5a0c7c23c8a0113fe12244d58c7512460dac8ee8dc11a42418c44c887b1202021c57c90d51cde03ec94990f90a5201ec68789cd05261c141928a1c810f231c18a8cff103e24dc06181530b6e021c005828688f32cfc3aa8b1b0dd635fc5588a7d148216ec42a841f072e297c1b5899313523e3447f89f309120f744e685310caa227c8ee90f887bb0cac6b2436b996631d46e088fe863f16ec8a286610cca1e9c18680cd063e28044ff89ab18ea43e493182231106261a18fc7a710a221543e1841f1d560e5c52f89cd0e0614c46a5428f81b209840418b470dd60a3c50089ab091247741eb831f1be6273428d836a863f003c04180d904c22d4c14789ff18ea2d1c3758a01135612248ee83d708f20c7c3eb87d9205606ec8e5431f81060364130828f168e1bac50089ab091247741eb83dd139a059c643831e88f3451441b87a7061a0fa4117428f84da0a3a1b5cd570b761df44e687a71a1e14c48a28f8084db003c3aa80830be20362130c0d90122020c007875504c228e45548a75162e2d242f88b3b102e27744ed89e5194a31d465c8c29132e2514428885519ea3e3454587c3083e09b45838f8307e220d43c582b3019a0e5c583875d0c322b2c57a838717b10986666847904da024413080d9001e205c4ee89e313ca2e944cb836b13ca265c95989e3174a277465c8cb310aa107c42887c30dd633ac7f68cf523ba18642708afb161a2d0418a83970eba2b441c381c722923e347c144e199ea1bac4f18ba51fda27746598ceb13ca265c9598cad18ea3294428885505c6107c1238d250db623fc5758d4d1f7a229c47390ab0d8e0e5c3ae8ac1070e138236dcb05200a2bca30cc5bb2386435407d92931a1e14a481c91751e4a263a1b5d1450f4e03348a287a710a21f0c755866519662154171841f0b761bac6758fed19ea)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4c9118b4b0dd62d54596824915fa190c3aa8311163e36245cd89e3103a478c1c08ad3084e39e2124c00f16ae020c10b85351e2e2e7c1e9922307fa092418883a3084e1172124c00f01062d2c3758b550eb22ba431e81d903ae2b4c07f8389103a277465984050e29085e1e99223001e2d5c0418b4b16aa196c901865922b20c3c10b8b2d1e2e092457e86430eaa3e7458f8ad30c97127427c464396962d5457484f590e20e146114249801e2d5c04183d32446196c90182171e2e1964596830f054e45641db84f50106003c5a58b550eb22ba41248381071222e423242498b4e2ba419986eb14922ae440e89dd13c627946598c75174a32b48ee8db70e2a20e485f817902f646843058ad300a604a428082490be3131466943d3801e020c1e9853516962d5c5a8927116a914d65cf864b0d9645644e587a50d890f4e0078b5701062d543218b2d228a19842f8821787fe1e9c14a83d30a6a08043bd89cb042e40f41f24643801e2d5c5aa8e73001e1f941db8b5701062d2c3758b55102e27744f18cb318ea2e948ee8da916a2210c2138ce109de190c0c2816721f2304a421cb4b16aa205c4ee8c751b521bac6598db713c62e9464689db15fa2a145248ab91a9a406c58f875515d2481410788a290531bac32c8665228a2d0c6b989dd13c632cc63a8ba523ba36a45a883d71a1e0a543bd83e48fcb0ff40078b5701062d2c5aa87e50c9649c45a847e5801e2d5c0418b4b16aa205c4ee8c751b521f945a847f1963e373408547e587fa109c8a58ce109de15640b383d313951dee3228167253a272a368c5bb0c9a14a46ac86cb019a40e43f6877b21aa39bc54992511395145e142876f0ee21f1c28b464b973e1b2c4e5829d065e13bc1f281b302be343c8cc45f19e2e39220b1d1992346272c14d8534801f058c7fd800e8983108c42b43d18fe20f445f3448783763ab2032c2ef07c1003e00792230d26019207ec3151219019607e83e902c62d4c007922301062d1c2608b1b00ca2d3424385f11651121e3c6849d23fe11e65cd89f5107101960078163244603f4032847903ae074422a844b1a1e01ec8cc82bd16fe297c4e6447982c6020c5a3800f244603f426085c100ca456423c86d10ca204cc0c1848688f3058c0418b47001e488c07e84c1163611e4594806522b22c2c8ba8af9062a1d6c3ac831107d21bac53e8a4124060a9c163844700aa2b3c0708fdf12f225fc4c18921121a2e6c62785b10b5e2f4c1a48209070221e4231826f120210c405792c1028a321a260cb530eaa47b45728b290fca2d343c684c107d20ffc1fe864b15f207641078871159e26940708383196d1f9603291710fca377a07ec00f24461a4c07e44c386121f6473040fd801e488c07e8083045f47b42f840fd801e488c3498163045e2d343e28083168e2d4c594800f244603f43ac8b1b06223e7424e8055159e47fc4cd89a317aa2ef461e8dc5178208cc28586d12406175c27080e115f103f60418163168e08bc00792230eaa03f4260cb0b15ca169c5a98b4d0f1a182c3728f6903a22b3c555860b233e48ba07ec5a701fa485a202c2031b7d03f65a98b4d0f1a03f215fc42708c103f6901865f0eaa2b942d3860b0dca3da40e880fd15f221c44cd8bd50982131491740fd8eaa014c1918405057e48dc1648535089e03f2202c0cd1f9214042698bbb20560a341ef422f82c6003c911822f0d2a1a6481583090fb239841eac42f08c108be007922300ca058c5948b5301062d1c37584050eb22c6c26183111f3a127402a8acf0b8208bc58583d50da24b143288133028a20a457c80e11086075c2434843862a0fbc23284610702107c1a4903f19fd20a6188806510b2333c6fa80af03ae138403d43d5862208bc5858f9d159e197c9018d0f21020f5457c83ef01c20c542eb897913062f5462790f9069227341c0907108c90f5690183110cbe343c8408859199e13841ea9071008508be41486cb22da1e9c11748298cbe480c68783d3045d101603291710fda1f5c3ec902b03a210c4230416382c610143d8c66318fa3d8c41e8be71caa060c8e790d48db70c443ec8e610aeb0e5c8ea449f8c36425223cc06518a245648ba8183083a343c6244405801e488c04181630be21a4c8f641639722058a14bcbe51c29058e36d8b9102c509ae3dd8415108d058e23c8083001e21949118b4916560a5c586816304d62d3c24f8755080a15d48f385a50dc63b5c0e8844b00aa1ec42a686d08f630e8c2d28311019a156c3ff85210a4a2acc137821914be274a2bacab5150229148ba8afb0f6215d2202c311169e2c34595808316922ad45408a451f3a2b4420281d700f6121457d87b18f62478c5d58a96890b170418883a308ba3bf42d280cd0ab61ffc92185210fc510161888e8484d7058c0078865052e020c911847900ca1b2c202807b0eb209ac3f887eb090a060c64444858622488c0eb8461224a170462d90af2331058e0078865052e2c340418b4916562ad45408a45244611e4153807902c62d3c24f8755090a45d457d87b10aeb3b5c5684485969e0c3c1538b0d16562ad45408a451f3a015456887b115f613842ba82330f16371445e84848f631bac18a80e123c60e1c5b289dd196632e46d98b5904be36ea2bac30f00f220a411184e1248e0b3411f82a4893f003c43280831692) (ReplayFast.packedGroup 6 0x30a40f94481801e1d4c69488830ea2120458c8b1f162a2bfc3c68867216e00144f9839b09123dd488082031b39120600787450ea634a4441875109fa17047c5849d0902228c5848a3d14f22ab45718b3d10ce00145c5806118de0e9c30a910104062f4c4cd89a3173630a44cb89f504d235a2451c49d0f1a1f145cb8e2d1336268c5cd803d098a13242638bd5177a254c4fa85f91b8a2f043b790b70c2a079c56f8a35160a228c56444818b82003c3a28d290ea61d445878f17190a268c5cd8c3d13ea175c41c80d307d20fbc57e83a714de0d8403a8dc9090113f65918b01164e2c945968867000a0e9c27e48a793e620d2451cf85049214e629c89670b25226e5838f5d15e9220e007875110b121e62078fe290b318342e08c090efb17e4099877c909f3e5457e484396321f1458f48299f0e2d2a3f8cb270f8a2cb23f2c2c1058e1182331c5bb0cc63a4a3dec7bd0cce20f23bec64d226e195a3bdc2250599111621a84448da3089c90a46cb830601ea362c6eb15e9157e1d1855e8d5b0c2c22d4445888a40aa221c44310bd193e37e8eca82ff1b8c0d4817f2515003e694800e8c9340d41f791288c870d5c0074535865214d231ec38514a114d621e917b21110f6600b801913150d5e353863d0b8214d41ab86ab10be1f741ec463d8b821a9c29a86ab10be1f7451186a7036e06cc32b8357214917960eb86e28adf0ebc23145358d4e216a28bc3e908060d2418a8b0e890b1bac5e88a1f0e251016575838715810f5e5c7830b08b908f64d58dc4845f20242e84169858e0b0c1374163847a46b2042c18703120d82041c65b0b421b72007cb9102d2020c0078b4b0dd62d545ab80850eaa2c7c0b19223102e27744f18cb3185e31d45d291dd0a6a2cb41178b0f090a0c445aa8b4b0dd60e8c2b791bf21aa1a94354805501f63c941eb8f171bb220d410183e904de02bc4c743d7a1aa03ec6878404845f2d545a586eb16ae2c7c911881713ba30bc63a8535165a278c5d28cb3045e2bf41db8b1f16962d5c3758b5524462d0c40b89dd196637044f18ba5136a31d4652868114922ae431686a50d52468c167842907ae3c5c5a8920d1a9a37642488fbd041223e44ab851687af0f5c3ec8df31aae272a117c5bb0dd60e8c2b7832318f63b647378f29043208bc5a84535893a042c41b85d704060fa4069834523ca2bf227ac0bb01cd10162dd90d51cde1aa407d8534845f43e44e541638d2605a2042c00f16ae05a40418b4b0dd62d543ac8163161e1a4c9118b43010a10142f28d72810b2c3c5aa8817010a31e20b1c0830eb2003c5748b5702d22d2c3758b55045e488c27a863d15fa47f41c28a13125a20643c5915913c603345d283d70d4a1aa40b1463d96862d2c375832307fa35cc41485e593ba32cc8ee904889eb0edc0b48083001e2d2c3758b55165a205c4ee8cb318ea47746d48b5109ea2bf41c2884289eb205c4f18ba506460ff477a84f50c92057c0b38d0f0a6b43e48cc89ca89eb0ff4670422f801e020c3ac8b5702d22d5434a86990b4e468c29a8ae9169608bc27a8afc8a6b0c243c58f170fb21ffa117c6950d32468c214832307fa0e3c1724169972205a210bc84708ca074c5f34169801e2d545ab8217161e05a4911881713ba31d411784859c622bf2117c083001e2d2c3758b5502d2488c29a8755102e277465991dd13c62e9463a822f0b76085c5ab83a30ade435407d84811db22d44242840f1e39120632784810ca115be1d185bb0dd619948a28da9081e4a145a890f9230914d60078169168608bc10b8b0f16ae020c5a586eb16aa1d6494b84051ae6277465991dd21aa03ec29a892d22ea121229acb57244631d478b8832890b343c36844058106003c94b92230b762d5c5a586eb16aa19948a2830f081e205c4ee89e3196631d45d291dd1b5220cc5a8878b21f210146ad89ca880b0e3c50b4169845e003c10b8b0f16ae020c5a58b550cb247b43ac816915fa101424f8ad2880b0c541f786590b761bac1c3881d13ba32cc65c91dd0692034c2f24169a3da19642dd840522ea10442d286e303a205a400e928f1cdd10161d183110cb237d4667845d03ae0c84217928506c2468c03d92530a42194a0b4c16918a108be0078217161e2d5c0418b4b0dd62d54596822f2446205c4ee8c2f18ea38c441b840515f908be117800f042e2d5c5aa84851dae2c3c57e831507de2cb456990a3153d1216041822f0efa12148ba85a50dc6074422585c1064219346a891930a4202b2242c3a30622003c6fa8ccf08ba075c21791a30b824b14242844780f6088c799422f801e2cb410b8b0f16ae020c5a586eb16aa08bc57e83150d5a2ba43aa8b1f093a13e456984472446402a117c00f165a085c5878b5701062d2c3758b55045e488c40b89dd185e31d441b840587d202143aa83a30fe102165968b55102e277463a906316961bac6598db714922ae41f88d95128220cc4f18ba5185e276c542875915d21364042924f092e09241e9c23720ae334c2b784cc84933dec8e38b80845f197c32d920322ea0c3c11787551bea0e8c66782231f3a1b5c1b380ff0036172493391b4845f480c187865b22ea003c0418b4b0dd62d543ac8ae90b4e370c0ec81d10dae2b4c0298389103a277465991dd233e140210bc08307a6488c117800f16ae020c10b85351e2e)) (q (ReplayFast.packedGroup 6 0x1522735cc1b1691398e66a8b489cc31d3c8b44e5d844a09c272ac3af1e1d3946110907c8a7f14fc35f4e4784523e62707c78b0f0935a626284df1ad1382e1858ef89bbb162c6ee46a78d4e34a210fc701043e1cc2704c8171756451a702d2b90eed37e660c84ec9beb2d2457d8a1315cd37ce0e68e6c9bdf2d345a3878d16a537ae8c78a0e9983330442842b985720a8268ccd1907cd377e14a87a70f0135b65968b1f15fa2ba4569801316950ed63a983b4801f04740074c91a39a343c3c24c6d8de61dba607cedf19e5230e3a988c3076a015230cc2c904610c061808618830f061c23249998dfa0a543d6878686af015413c41b384520d92007c00f0d4e0d5c0d94199885a217a007cea3001d04de1078640801f2e447d08f75188a04dc00786a90d4a0e6c5ff877d1ab217cc0568c6d137a005c5be87771922468c42283d91ada0dec6078973133200d443381989baf03841a64d59861210bc6ac4dcf800a44a26e6ca3d14f22ab45c34a5f947229d45548b8687af01147354137884e04dc194839b1f6a1efc2e088a103f6091417382ed07ce3b1423141378736325c08c842714be1efc1948fb50b8204dc61a83dd015a01c429586570c9a057c1eb867f0aa215641888753100536fe183824104ed36ee7f78b4880db1c04036406580ca0f926d7c8090025066610781989b571e3457b4c73823224ea5d7c32f175d04de1cf8c3518e60e7c61a81369ae308cc10182729adf33cc3974d6d97ba02bc64746b7961e2cb457e83150d6d35a688f8600826f1a9435485f3015a04da639c6a50d52005c6394c35865210e461a4d659c1611fa68bc1111a2d356e020804306f53566231845d0312076a66cccd9106d353e84b8d8a907720ec74b4d258f6a3ae2691c735019a1cc268dc0ad12760ca46e74d199e8e0a823dfc32906ed1106220885e8f7b1efc3de91569a2b07143614137865204da5e6c32906f22f341bf4cf990aa214420f87c31aad33ae37e8f4a99cf30bc63a896f1c6622f2662c39d235d32de1d887571059230e1d888c31d4932be3a885a71a31324600a8019192126f600a8019002e26f2648c017004132268098484990f0c2c1128a1c990b168c6734c8381c61742126c8670499224e3e68892990321a481243d78cba0f5a5c5c86717151df600d877c98fb21946924c738d524a0a62dc6b522f920ee41d8eda98a31d1c88e4bad88222eb2555c5ad0c71101e2038aaa9893320474d4c2384b634e447b4c05980a353c5c9424d9eca0932609cf651b5530267b28fae91ff219c47f489390ce224a5fac86700c12fce384921880af212402b477d865a1df2451c38f11450f4651483d097c7029c5f142e588520b925e3c5b924d52efe2dc925c907720ec8c14bad80ea44e2100c07904012e8e37991da97430e4c8bb497590ce25d25cfc3151ca1138618584e0973b1bdc7fa44fb901a13ea5c7c7bb1f912dfe18a8d6c96f716e48db4abb8c1e426a249c38509252aae19090cc95171c146eb49ad8a7626b253dc38f1a45298634e91d694b702748724a438a76431223ec47d148528a6165904294470c548328e30943b0ebc55d4a178f523f92327c7a10c9d27f637e87a912af1cbc4ab87308d6f1adc5a549d190063bfc2d449cd869203f448746ab9646219c59641b39046216c42f86ab0fba06ca4e5c2830e79263e110908a931b155439743b58c4e0ed24c3c20306cd25c61108bc692af49f4496d2a902061e1a473c6271f45004e1c1801291870c4413b827903de450c118846505923b92175c90f1bcd06ce2e08611144606cc0db90a50cad003e1cd800f1049060640182eb0fc5031e063818101fd22f6189880917460d8245cc6eb093a185242cc5590aa2200a3bec11700611ade57e8b1f15d23cec56943d7971e19a4333839f17260c2c1eb84650862076a30ad0970b9d003e5c8800e811b0c9404644fd893a2c7a1ecc01507b107ce10180d31b5d003e007875110b2003c3a281f318ba18545a58751163e2cb4587875315d213f457e83151e76230c5694615801e1d4442c86b7001e1d143a88b0d0ea613f457d831513fa18543be44fd801e1d140f9875309f91ade00787510d6e2166303877c8d6f003c3a888590d6d220e3138f5a8d6f003c3a281f318ba1d4c3a886b70dd6220c4338adf162a2c8c58284fd0efa48d4136861507de38241c18ac89107220c35b48a3864246748d9477d8b821df42fd4883801e1d140f98c5d0ea61d4427e8005144a2a5456b8b0114c22c14575925f15fe06665c586eb00c212745bd901b17a6381c6bf8993135227fc24488090d864a1c42a89451e7606644bd46b7801e1d140f98c5d0ea62c1c59d8867000a003c27ec5c1074e29fc1909265102600c438192ac83e707cc711800e8903181c63742699b522d9c4d941f3910634a400787451f161d4c3a88269161a2d5c5a7926116822b9c5a48b1d16562d5c1cd8f7515a207cc2408afb062a27f2240c49d064244041018bd31336268c6148bd512a637147c282330d6e381464841f387360014880820317a6266c6148bd503e509a60078745110634a43a984fd090228e453a8b4b15522d145838ae1167620a4433800507360c8445190b7106e0fa41b080d30f2642dc3ca886720c636541348a0112fa26ac2e890571ef509a643382691c2d228e4f989ed1356) (ReplayFast.packedGroup 6 0x171e03d867906163e7204ac5c90b8e024e0498094812f0e8c79491751e31025604b8095002924ce3d285a50ff1228e8ac842b08c121160ec86251ca91d8e30185f88c932e4c22f453f96a633045aa43d987263ed21b9c80518ea259485b87630c650b8e42882e310a90d461d78c5e85bb053c960413b8dfa1ea441e872f0aaa343209bc5570bc502b624e8ac280e30e541b040358f2620ca010c34b068e05ec15a90d0803314fc2e740178092233200ac019002a005c01080ad130900866ad902b008a211400a8019002e01c44e98351206a0e1440e89dd006a468c62d83150eee04dc4e386f31eba28fc5c880210b5a3d8209bc7af20d600844c586eb026d02b649d80ad007d01c600c8015002e356c81580352346219440b89dd18ea24ec05688a3206a00fc7188984807f109c60640359ab640ac49d8019002e00543538f61006a262c01f881d13ba31d409d85ad004231843bb8a3f16fa38141b980712226271a01fc93b015a00fa09dc019002e005401a898b0dd625bc16e90351276336a04fc7a90dfa3cda01ac0170032005404f89d3006a356c815813b0042205c4ee8c2f0d4e3d8449d8019002e02b400a83511b9e40d41cc8f931de1027e01a809e827700d45e48b7d013f346c038cd5b2056205c4ee8c75127620dc66d8648806b02b449d803f006a356c8158015002e00644248a3f1a522984702403f8702373a01acd5b2056005c00c8015004200d4702893b103a277401f8cdb206900fe00b8019002a00843538f61185e3fac06985ad1ab640ac01f893b1bfe3bc40ec860f027500d63538f610b5a01144228d5b2056006400b801512e624cc01a8351206a0e1416e881d13ba30bc65c87b32026320c41f83e908062e4c4c2853716b9011602287771ab640ac04f91a310d2205c4ed8c29008a1ddc6ad902b013e468c4348019002e0054038841f12ed0f5e0e18c0886e721ac6d440459ab640ac1238019002e00541ec83730c1e3bc402289dd23c63aaa022c01907b2005400b83d7102216ac1b986030042183c7788045137a356c8158311196630bc7de874913161bac24e8bd3005e174c1018ecb20690f661888d2707b21d247de4d278d263d8402289bd048e356c8158019002e0054693860f0c063bc4010849d0b5a3e6a693c045137a356c81582470032005c00a803f1276349c6a38fa31de216ac010849d1f3700bc7554045802e006400a8045007e182c2d38f9a813f24ec056809e9d7b0c443aa8ebc9f7b006400b8015007e02b47d7c39704ed373e219837c98431d4c6104d5b9276006400b80ad002a2f7481a839b1f42356c4c58313181631143a88845137a083c3758dcf00422f4c007899b1ec216b44864dcf927602b41cd837d0866468c00a8019002e325c5ee8195147e1ddc6e7886716f93e8e2dc8d4683ab03dc0ea813a9f331e2c8a349778032005c00a885518ca1a044bb85c107ad3e5e2a785550dc53cf61908f3c9f1b037c2e84f8180a61422741cba51d053d96404838706913d6e2c285069bd7144c3e3876c996f188c65b4d9d8b7a12c42f58a290e692eae40e8bab1b3930ae3538da11665141655086a71571002663a8c2f0b5a20dc41985cf056a05ec2a18d9510f6019c456893f138637ac00480e5067a141437c896e8013002405c8c2a9bd730bc2d685cf0a86259424e848f0f3a141407280b9016e25bc3b18aaa8a0b30bc2e78543202614145c048a79e26229a507ca0f018a37aa7a5cb2316de173a78bcf1716ad3d1e5988b370f1a2cca79acb1d093a2d2207fc0ff031e211a792cfeb1e3b02ac09449df8482277a78cd28500f52f2e2dc85e92362031400e8bcb256e17f2786c22900f53bee26384c916d9376623484cc8df341cc37c879c8a0b337c18b879d0df625ba0f9caa31c95058e0f985d2826310c45dd40f58dd63762076c44b18c5010e30980f5075e014409f8e5501da0734098804302c617fc2688372808703d402883af027e03b43aa83af00a20c442ce8277143a141c0f784cf008504c60288f9700a20ebc07a8e55039a058c098850482c708640b180168a0b01441d780f5027e09d607680431c4104c615180188257156433c410983a63bea07ac755021a04c41d7805101ea3c64736893b099e042413a40f582620ebc02880ed01ea04ac78e92ad1e1a14142678dbf12753c7600f82749e1b4ab4253917500f60c2c78e413182620ebc02883110eaa287478e91750432042402084a700a21d542d18f0d0a053c7613b837508b50c1604e8099060a09dc057845a9e330ebc0288efb0a0e14140e9854f1e1f45d48e0807a9e1b0ebc028831104ee0c846638109048224ec26782758082086411f82749dfb16d44b74ef9870e0c6406a834a9deb080c49686e90e2d3b962bd85870dc93b662d68b389daf2c0c71d8af0973f2c2c5cf8af88adf107c0ec856e89fb2cb427e8b4a9d773aec5944eab927602b47554ed38f261e5444a49c78032005400b89c69da307342b74e27821e389a6c1cd8319ee1cba765c0d325550ea611383a906bd3aee58d849d168d2dbe5918b6f16753ae63d086fd21c13ab65bb822500f53aae81a8c4110893a6e22e846322b245d4165818983121072749c30f0ff53a1659d886b169139e60938a88826b118409a845c9cdf28bc2304e6d873a01446df4549952241fc5464307860e))) (q (q (ReplayFast.packedGroup 6 0xca4633432d86420f62080c5bd065903ce1958100812703cc049415b82b6024a0aac155012505860b08092822f045c04940eb81d6024a077c0ef0125059e0b38092819f033c049432d8b7e024a080c32d012502ce0598092803b0074080416b803a05aa00dc01b02d52e1e26986130bfd2e0e10d826f04e21d3c02a4a2f8b5a126473447e181ee19bc25b85ec8fbf034c7f546b18fc231743ef86b11ab526b608c8da282bb0574049418b83161182198c32f066124ee3058d12858b156422f845d03160b1403d493991ee156441f4919901e0dec0fd8030913703e4785483b829a2e1a3d8c6350c6605cc2358b788d6f33bc1a34235846a2d0a30cc619046201e44e841ad88ca11740d68a2e87cb0f9403282a089ef2b7c0098b3a864f362c2e780ad15950a7e5688b2b163a2bec57380131691061e3428e16825b144c8aa40ff97923dd4193812d160203fc27b8b2518161d4c2cd8aef15b61d445888a9d145a0a7c56286b70706012418a86eb1eba243447789a91336243c12c92870e2e3dac0e382ff09362e0a096c427107503fe1cd8bff0f62302c3a984f714f619d42098187108e35ac3be8cdd1d8e2f74897812d01fd1fce18a89388efb1b5c75b43278736302c3f9883f107a0c9c2fac67117250c9e605839b0fe620f45ff85cb0f621d4c7ba8d59064e2ed42a8877d1b4617cc08c85f5002a28bc2c487ed08c51df627b8c0b0ea20a7c7ba89190ea6172c1cd877d01fe35b43d887f31db6107c2188c690f8636b47c5889b127626b449c8615187a3a624d6cdcf04da1a1458989ad15e1226e42b8a0113fe25f42e7889b1d33172c24e80ad16263e4c57647f38f721fcc5c98b7308c931a62e587b1107e20f419384491d31312e00a810d0862368a5c6c1b922f5295e2f78812853f1ec45e48f751f4a302c3a98fa70ea23efc02484f71f7a24644af8809102a2ffc1cd860d0efa356407f8f1519ba0e0c625820f1fba2a745908b2312e616d42d98c6911de25344ff8a5704aa44d4407832906561eac580829f0846215c3e18b8d0fe131a63d88bc9164229a454e8c0b0ea63e9c27b8fbd041e0e0c3a88fbf101220144178cb3197221c438b83470696126c63482b501ba3b6c5808809100a3e2444a8aa3119708dc4654a578706012445b88ef129a095489a82332172295a7eec8091e7525ce4b98b209f7f2c4c2d68b109f7b2cc42d68b249f4f2b742d68ada9f4b2b142d68ac699bb01e403a867904d503fe53d8321030e03fc66e4fa388ae07347cdcdad0ffd1ec63d8800e9e2b2bc42d68aee9db3026c04c87e28d6f13dc48c86b69b9f2b5c18a8ad481a303440494b5b886e1182525c18514960f840fe82a0935b0c5458080131581044e587831515f90106089804092bf3b64596482388a6216227bc7450f6613dc4128453107d13de3d987451006208c41e883f0daa21640c889d100f613dc1638b5a8ad315a4142890112be022c34789ac9ab302646ac4d258e8e349209cc38115aa0e1c55e813915be3c54434811115d2373c6948eb323793c5609c8ad5070e2af478a8ad7000a10cc75988909e2b2b542138381070e2af41948fb4976f2b8c3c68ae0858712c439a413995aa0e1c1c08bb7157a076409c8eb702220b0a75bceb71a710b0e55e81d91e323c5400a859f15aa2b9c161845f083e10cc2138ae915ae38c44f68c2910aa1a048fc42c395ce2af40ec8f191e2a00542cf813907d228a4161841f0866112457487ff1e6f1f0c88642c383222af40ec82c308c53c5655e813903b210c40868f3708be118c0c882c3858645fc20e413983b23c6478a80150862043422f837d1f36189430d8a6b02720634080801b04893e6e0ec8f2123113c560ec859f1d97183c3734bb795aa0e1c55e81d907023b2c574886515ce3c6479b80150b3e2edc2138ad7062a3adc69c8f150dc53ade20a8eb69e2b2f2456d8c0515c2167c34a858715ba2e3c69c8de315b23d843c587a31e2a2b8a7b0d27f108d2ede1c08ad5070e2af47658ae903b221945db8ae69e6f07642188bb78c9219c45db4f198612474a778c90d133625e45e983430ba53b2e0ec843308c60c24755c6a11a5139860ec83a50826333c2328bad061e2f9c69c89709bc7076431286e694df1bdc4b781e90e7d02b60568ac492e3104c423412b908204ac41f496392c618d23a6c01f0e0225c207fc35b01fd1a8e3a68de2830f104c5f387bb0fe6061c5374327907a3e9c41f40c5a32a007406292c925450c96192832701251a8635086a294af0e0c09381250386295a702c6fd0f423e9204fcbb50aaa027a351c6a300290cc6198809281d3049c09480b501d136b63eb87d9002936966d384951709351e21880149a4f2cbc4338b389a372034686c7810b021e1a2e2c7810f12153429945c38b8a170c0494c89872e325a633c43921d5023e4ca899312fa31d47f5808f106d31866598c2f1911317e35880148eaf1d5c63349fb90ce1a144fd40f181e2024a0edd15907c1021604281da981b16b47f585cf1b5a037c06b90ee96fb1f44210885296bb42644194a618dea3efa51fc437086a00524e9c5bf0b7a024c40684b71cc1271e25484fe8dbf1a7c36f49bda26246424c5c7310e5e08a425c807a930b03ec33785e692ef0b2411640c9902203224b9c685164524ee5a58b3b0d0a2cc22e4cda51fd5) (ReplayFast.packedGroup 6 0x40d2243c78b0622315c0e881d7090e3cc42708bdc9e63169c79844e1883e0c444178f1703aa0ed43c584d900aa205c4ed8c2910a6446c3e187ff0b4a167c03d8015015e10a42708ec918f1121e18883b5090e0e04739845c890f0c441da881913ba31d441b83e9090d315e1888e95062220bc78b83b518ae206c20f8311105e3c5c1da878b13b630a442987c30ffe376e2cf887898af107c0ea9039076a1e2c1c0838708ca16641f488791e6e07d20eac1d918ae351c30d81d507723ef47b4830f0b3e376c7ac887906a13d6640a83b50f1620bc03487591c561fec82483e905ee11826edc82f18ae351c0ea861b1ed2167c7de830f03b20ed42218015086e2d6c1a883e900d238aa0eac1d9102a1e2c0ea86a1061210d41a88f5883ab1e2c0ec868118ae351c30d8815076a20bc78b8ddb00d2390c3e181d50dce3b4e7e4913083ab186c2d285a70b3e1d6453587fb061e0c2403d8015037207526edc78b03b20c441a8835910f1315e769868103b2046c1da878b105e376c7a380b90b4e18948028f1702ea27b44ed883717ae0fa41c08c5700d105d62d683b520ca20bc614893510a22154171851d0c661f0c0cf856b1d7a295c03481749bb71a0440a83b50f1620bc35386430d321a5478b80150612205c3fd8ddb13b53b4e0ec811b102a0ed43c583b901721a9c3218ed3061e41243fd82f71e293b4e08d80b92406423205ccbdd105e205c4ee8c75185e3e2c6888f47106e16b47f58f911cd205ec05c833d093a03945a28aa911563b4a7ded131093d0ed641783b51bde219478b8cbf20793d6694687dd0b4e1d643fd4e95872e118a5f9c0150d77167c90343b59c463dd435d43b3893a35741d985ad0c4e0ed453590cb01a617544bf8b9b18de2fca35dd0390d761664853882f1b9a219c717cf171ab73acc75a8e951ab51aee717875117ba1d4c5db80491a8e20bc034800f1e8e16b4688906501c241f40098a2b1fd61ec46e68b45155225e44c186bb038a1e5449a88bf0a3a365409288c11eb138be6a3882f001e3d1c2d6907f1b9a219c78b8bf90b323ef46c58fbf12f238bc21f842d033224d42c390f70c6a00540a281b9179941fe83e8bf90b3141f64598d47105e003c7a385ad06660e6c0088bdd1186004c5db47ef83a21fbc2d288a2940f1ff42ce801482eb016471581750c6e18d423a856b0ebe146453c8a06a0e32c243c68b06a0db0fdc71550658f2e1e4c5a2505b8d36415634f8014947b1e343cb8a79155a28f447f8b088cff10cc1968f0a8abf025c2af818f0cfd3ef641786b51f7a37bc81e900aa0931fec77f87e29f7b20bc7118d47001e3d1c4178c4500d228ac7ba90389a8720bc034903d1c5522ce0ca8d47105e003c7a38fbd1eea40e435a839b00222f746a190a71d4a16640348bb701c228ac02485d11f7e260c64b88bf1165410e02487b0a07f1d7c3194f53861e44c2708c3090ff509fe13f873c9b9b3d4c59d4a5794ae2d143cc8dcc94af1e543c68a5e83eb45d42248e1080d307d452b806907021e2c710832d221207bc2ee8111064240fc224835ea07f3bfc1ac8b870eb140f6742886b1ea71e3459e4ec78c4a3c826d5c78d0f322ab46f54a579eea01a20fac1f500d22edc52b85989a8f2c9c3c68b2497bb2c643c68b1683eb01a457381f515f6295e1c28f751bdd07d603481f50bb921e62178d468bbf0c847a945dda33a0cb20fac5dd03ea01a41d685df174238845c3922304661a0491945df822201a22eec0690ab710cc19641f594d601a41d68def169e0cb483a841f0866488c7408f1680d3156c81c8bb7070616641c48def07021e2c0fa85dd00f2103c034903c8bbb156c5db9039071237bc1c183810b321e2c0fa90bd17fe3b1c30391008b3336ac57a41f5885e10c400a8bff064207d22adc3810f162b9c568838307122bec6f7832118de21e48ce843103eb40f40fa8d6b218e3ccc88084490b3217742ef923b0ab507d6190822d1d8e07d452b8bdca07b0c8403c840f061e3ccc6e1821d010a00c40ca8a0e90f32b44573838315f60e0443c8ae715a20e246f7838315f6323c85e8c6f07020c8476386070e0d40e6566878d159540d68ba845f08ba075c815c30f00f540963508860a037406c0d8801aa037032c0d8816a96b707445ad50059ed23fee94686a099eb33d43e790e89fef127440289e71b12083c10882091ef6222c6ca85410bae13b4070804a9feb42ac0e44c77902e31dc7764ff18c1e2d7a7f7c7cf18393f8e1cc8f389fc307641a84fdd83de08aa7dfcfa11f7d3cf679e86d1131e3f4e37f80929f7f388c0078b0316023dd42d68b070dd60e6c7e98aff093a381c1018c452202497a7d2c9790ba13c761048d1719bd3c560ec839908c53afe2e18e2118ce090475f4f0b862210cc66d8c471a0206ac8cb4c478866121e1cb845c808b0c442d387551d7a200c3d187b30f762f9c62385e503ae161c243846105ee011274cc0df1aed37ae63e92d69b4b1a2c14c4d9f8d16367a004cc2f00123faa6b6c31901b60d2a68bc80510121902677c1eb0e2a1c4c1048da4834306840d3927682ab18148884041808205540684c698c36179c80680ee860319ac89886cf0601319e3078fc28f633c742e846f9804e1ec2062c5c30189000e00186f898bb1bcc6f54c0b8656345a2dfc5c3254505b60b685c287b3)) (q (ReplayFast.packedGroup 6 0x3dd481c8bb3176e01a4024836b116e23bc4a6899323be44d468a8a5704720954101910086d720bc0418def00260ed46a383a7001e3d1c2d68f8b19cd0c9e41780831bde004c3a88bf8841b20bc0418def214e004e41780831bde004c71740cd836a2f32009c5991a8e20bc0418def001e3d1c2d680b9076a3e2c3c58849002637340668bb7041a1d445ee8ea1168a3dd470b8b95064d083641780831bde003c7a38d4701720ed47c58d110f1608343e187c50ff229e4556858b12ea26544c9897d1f260022106c5ad10a23304500897d126e0cf47f540cd90921d4c1d883110d5e430440181bf0f86162c66540138b3220bc0418def019a004c65b88c2819b20bc0418def1166351c0078f471aba0ecc5ee4013976e20bc0418def1166351c0078f470b5a1e2c81c805300262f743a885a7195e188c41587f91e5a1f8a05cc82f010637bc34080b91e2e03346a3800f1e8e1a142d68dcd116620ac8538bdd0b32230c1d98bb7002640e2066c82f010637bc06681951b99033641780831bde02e478b878b0d0a3d1c7ba8ea31c72181c06681d598de2f2a05cc82f0106356c6f7408386de1a0405c87c31b0e0dbc05c857103aa40e41da820d105e020c6e68bdd102e276c61489e3174a277463a8c2f20ca3c5c41491170d16295c7769063106e1664838817b19e23f7c6a340b986de1a040ea8f8b041a0ed441780831b9a2f7440b89e3174a3fb44ed8c2913ba31d48328739098a132405c8f1706d6445c34588530f1a295c5568f58817340e435380b91a8e182472c436f83aa40e41da820d102e278c5d28f8b06de1a9c2bc80b90f861f746a3873902ea16e430484c50bf10dbe1da820d105e2f7440b89e3174a3e2c78b8fef105e0dbc78b4579876a08340418dcd102e27944cb88150f161afc2c583d78ff21ffc188875886df075481c83b5041a020c6e68bdd102e276c61489dd18ea0dac42a841f147a0ca47a441d59f1608341da882f010637345ee881713c62e947f689e5132e276c61489dd194a34441b783d703aa3c5c2bc89451b3e36aa2bcc3b5041a20bc0418dcd17ba205c4f18ba513b630a41b781d51e2e445c4f289970f1a0f5c5568f8b1fda32b44ee8c75102a34443c586850d163d1c6d58643038a418c41b86c902f6162c2bc87c30ffa0c445db80691a5d15e67f684e510a507561b7878d09ba0ed40418dcd041a205c4ee8c75106e0fa44f28997102a1e2c36186bf037e162c0ea81991d9215e466787db0eb21fe21ebcdcd1f1613242c687390ae21afa1b7cf8b041a0ed441780831b9a2f7440b89e3174a3fb44f2899713ba31d46888b450f2a0dac78b86a71e8e20dc1eb836f01121a0c60443d7968a0ed4106882f010637345ee881713ba31d41b58f17106e0fa44f18ba517462edc1888c4686df2d141da820d010637345ee881713ba31d441b87951f16278c5d28fed13ca265c688836f07ae1b0a1b7c82f076a020c6e6820d17ba0dac78b9065102e1a9c7a389dd18ea1a04343819914ae418c838436b968a1e54554881713b630a44f18ba513ba26d463a8f8b1a2241947f78f871b8a11fc70b911b1cbe0b7c2638c8b06de418c1b5413f81de04fa270c3970c2601446058e6d1c02170c0e68fc31e5a0052106c3b5102e13844178f17010637341da8f8b1a2241944ee89e313b627946528c75174a30a44cb8fed1b2208345a28aa90f2a385c6e2911b08fe1a2c16f8f59191508360418dcd105e138478b83b51b2231d426c8d1120ca1e343cc8aad041a42ac6f58179106d083688b8d91104e1a2c44e89670419209e4a288270d8d1abe18890c120920bdc23144e1876a205c3c586af09c20664838882f0d4e3d1c1da8f8b13ba31d471885990af21f6c9038b7b10c2351c22685ad19cd1abe270859d0af328fc42f44e18106373441783b50f161a040ea858b0af228fc0ba83090fba1fec3aa80691a8620641f489e520a211820eac78b251a05d63578c5e81071e2c04184e10b4e3fec3c584e10b4e0ed4417848700d220644ed8c2903aa014c0418681102a3c5c42887c30ffe1fe47e483090c863d1c0ba8d472262185c37392a703ae005403d858314e513860418bdd0d3a138418880830d020ed45ee882f102e276c34e8c291e2e215420f88510f8613843c587ff0da63a52041ccbf0105121e1888f3081070ed47c5878b105e3c5c2438bb700d220644ee89e313b631d45d28c291fda33d42708bdd0b4e020c7e487c31c86214c39d8fbd04723bf402c8f59a0c61392041c48709c22f742d383b5105e01a440c89e3174a3e2c78b89db185233d44ee8c2f176e075481c88150f16315c6a380831dfa3ef472181751eb13ef640a878b034e1a3c4298f599e8e1f0c32187f89e6f1e5470b911b191611fa77ecf8b1fda34448328a571b562e8c5a2408398ae351c417816f00f6037c7f58f470c16020a62bd131201d13861da882f00d220644f18ba51f163c5c4ed8c2919ea3fb44a88c8d13ba2edc0ea90390d6a205468890650f161364024875909c20bec18783091e4e095c0ef823918ae1fe43e18e4310a61ce40d38a5700b23bec34884e5063a3bf262bc2b30b1616942cf8f8500f60054388816f0326297a270c3b51032278c5d28f8b105e3c5c4ed8c2919ea41943c588030ff641242d287c3059e0bdc7218853034e295c8368599071e) (ReplayFast.packedGroup 6 0x111637e8d22879b1bec3ca83cc888711748f38e9a86df110c3ed8579186504be65f812e831329f45208b6c825f1a9c16e892319720fbc18a861d088a2cfc59d81890b5204bc59e86fd0faa18843c0827b078e107c23e92bc825f32e41f7831505ba111459f812f15be0e141a480d317b208147b59003146a29c4353862903ca25944918c751f8220e43c983cd1ee225bc1e48b7f0b5616b42da841f0ece2c8c80c863701ba1a04564844310c21824827836f0fb647222d4cc7507de271a097c433105e0b74188861d088a2cec65c8b3f03120fbc18a8333025e0d242d487b5072e3a6a2d4c3110e92430477f85a90fba1ddc5918ed1174d04be188874907020e1c13c8463159204bc0e98d7b16ed06261f7882f06660edc1018e15070a0e1c09c8ac9062208942198c4703120d42222c2dd2006187463a83ef066621ac5a388390f16189c2228b4d0dfa1f543c08ec313d1111663a83ef05ba400c41c886b0f261e5422282dd0d4e400c314855d1076107c3b2483b85ba290453e81e51246207c67f8281029620ea313cc7507de0b7435390030c5220e44358a4114fa07944918627169a1e4c222855d1712107c40f8cff0502052c0a68e9c888b11143b2c85f10ba1f7489d462798ea0fbc16e86a7200620e43c5861d10d62d1c37e86270faa4af43bf847d8afe11f439a45a98e920c4439b8eff100612e425b85a88e3f1d24188870d872e09e2314cb3510d62cba1e6c9231f821d941e6462785ba3ad422246218f0a09ec69b83c68c3b31d41f788390e12189a1e6cf7107990b7671182dc8c0f0acc471870c85bb0b7430e86211d4a181a310cfa10c51187661782dd1f421874310862998ea0fbc41c86279b42004a310cb2d12be362c2e78ad30c5213f230ec2dd187d0d5e406871e85bb0d5c0ca82dc86af0b7465c83ef0c3a3e8459d83571c2a18846228ade8c430e0c7e743578406083c1ab8ade8c3b31d41f78867106d0b7600782dc897b2b1425e838315b512f61f7831506922f641998a51197a166a16ec849197231d41f7831505ba12f45908b310c3a18845638d6718fe2b72310c74511cd12f616e902f18ea0fbc2d6883710ce3d7437483ef0b5a0c5425e8b3b197230bc199839b0022230c5708a6b1ace2b2c31387df14a512f663a83ef10721e2c61787451cae1cba16ec84918ea0fbc18a86eb12de0b7459084bd1f4e3a94306861d9a4e38c225eccb91966083c3a5834c85bb32e463a83ef062a0ccc2d68e310d561834752859b15b638541a6838301a62aec56241e59a8e2a740f28ab119720b745ec820306ae2a341078d5c86af3a943a983b10622188430e8356894b219c6228a4e85bb3db46228a8907062a320f2ccb907de0c540f280d30692400c432886b157236ac55241e598ea0fbc4e383ef18ea0b745528cb900ba016403f808100b601f40f28a5f0c7a2a346a38a9d062a1bac4b785ab0c063f9c2f48555107238c400988651572121c25284bc8a0b306440b41e598ea0fbc0f285050d3b219441b41e598ea0fbc16e81e515490b76435883683cb07946a38a9d0c0616ac65c8c7507de0c5416e8daf01a63f9c2f49131096e38c4187886515721a7435d8cf71cb136be30185ab06923d941c28a890d922a3216ec6030f161edc6798e3b2262075c43286e10d3a2ae20f2cc7507de20e418a896f0e12293402e8a1100b6248c65c8c7507de38c4432886b15722a946d58bd903ca29844e7879d137623e416e8b809b570e141c38a8d1512367618884331e29351e63a83ef062a20e47188d471562219428285ad202216b44b78a4d00ba284402d8c2f14c2273c37b90130f3a21d44df4d479a8e2a842d6831512de1bac6aecfa11551351e2e5800e8e1b1c3484e4d43896e185c2f4880d138e1cd2237c46d08dd34462a188389a1301247c290f30a8220e2665c30903b23ce42318a29248532de1908e2122123ed2657c3212191322e2548e770bd1317e53b8092987f1a9c60fcc450c0d17863038ae9070a2d522edc5e10bb616525ffc33d045d2fe6190922897bb1bc418d890c979b21ec44a88c710ea11ac0a84bcb82f205ec09440ef81de17a25dbc87922092e5600f870510b52abe3c98f368b43168425a850894e71bf450b87a9125a1cbc23e84b509560274081885a8c0f3a8c3034a579c8a283a51fc2d30f2e1e647b946079eea388c3038fa109f9181e1cd8e23165a2c7c5698ae91f422d2c3038a3d9b5e3cea303cb2d15fa003c880895f1479075630381d4947b080c83449c78f1620e2459c1d11145216e3c087870b0214ca415c3df104f10ec21c80148fe703846e54163996630bc0b187168e3f1c7c2f4407181a60fa403847339022178a364c111041a3f14151869b00291abe1c4804917d9165635782290b2a17a41b084b106491abe1b186af06cd01c619080708d5f203c6ce83248d0f46346848c1e8d071c047e943e58e661cdc38086ff19e61edc200815b07c9188e73b91190b7d16666058ebe8a9f01ec89886dd0a9e178a2c6c85b1d621a822bcc1d1002915c6375849d187e1fca1dacac701c22c821d9cf5b0fc50dbe0ba8b7b1c4e00521b5d0dd19510c9e26889c685c31a6c5bd420d8d3e2aba041c73f05c21ce2009c82f010637bc0098607105e020c5ff8dee802702e441780831bde0ed48328013074e08346e6832717ba)))) (q (q (q (ReplayFast.packedGroup 6 0x4a5c54280290406079463a8c2f000607cc44a8aa312de20e41e68f1e83e718b42f0834901a6344441c854103e62cb44af85ce83e72ba46a18b1f14d606dc569861b14a506de94a8de4800732e41f7812f029202bc16e8b5515d218f45a580e7040631d459c800310721e4c2228b50800704bc0a48cb905ba2d540578ae916720fbc18a85e10692034c0738f6f066620bc94b8a8503ca31d441c80031e462cb2001c029113227046ca82051ef6036c4b78003203102be057812f05ba31d41f7882f244620da057c12f02920c440f982dd16aa039c0f28923062a02bc1c0838715a63f8443c841f0b52207c67f864303c20aa459c814f05a102be097814901ce080c63a83ef0ade110c5a5820b025e05242218b4b0e920fbc073820319720c541a480d3062207641d78fe10b5209c405781b70c1e04f2221c12f02920fbc07382dd19720c541a484bb016e0c440f981e504220824168844315a60ebc3038fe088870c540f282dd025e039c0a481f3041232e41f78349097602dc10882d118ea080c2b783110236110a25dccb907de0c540f9812f02920b7407381e5124631d41e48b7f083e07841548fe115a61ca416884bb0adf271c24344bb883e3f8418882030887015438642d1848e2a140148cb30c861d243aa8b3916962c7c4368a611b822de2131c6171e4107ce097814905ba248c65c83ef105e0c548019223062207cc1a481c702e62b4c2b783c883e704bc0a482dd20060c44417922316aa248c1c0838715a63f8420f887919fe16a40a58643167105260738029040604bc16e81e5124631d461783ef105e0c5419983b703e61874801922303b2110c5728311075e0d4479c841f23ce207c67f81e1055215cc1318b47042a1d2446f88e50b5209c450e80af0376052444c8d1105a2030c0a78b350976175459444bb8cb2127a168c1d906a20c441d7874904e216a40578193118229f45c08a6102a5052653e816f0292052c6798b81166a1cdc23384bb0cb24932131c92305ba07645728351083e33fc1d7831105a2098c0a58b350c86181e2d4887885a3248c20f8cff062a030c7a0426381ce248c16e81d915ca0d4420f881f0552078467f8a7d03ca31d41f783150c0e098c0c988390f2e0b42131c1d915ca0d441d78311015e16a413190748ae7039c49182dd03b22b941a8841f103e0aa40f08cff0406034c0b980b70ae62d1c30383750c41181e16e8ae5075e039c101831114fa079463a8cb307de0c5455b82711636190c59a886d029a370416888388ae7034c0ec8351075e0c443a487650b5202bc138444383e60e6422144e78b3e3da2221c2dd025e039c0f9861d105e400c9118247041e2d1c0ec8c7507de3c6483a8a6b07721d1c3b390548417015438f41f398ea0b7441781f3240238c20f9c0e705ba07941f78315041618740f98acf18ea080c1078b471972359c1c1834901a61ca477484e7088620e2222c7a10889110e3c587930885139e5948a7d005240645308f23166907ce16e861d041607cc4178333076e2b941cb86fa88873f945a642d1805221ec44a8607118e21d44b785b302a5082e63a83ef0d3a039c01482dd03ca248c63a8cb307de0c5453e8acf0c862cd41058ae50e921d545a38b1b0422082453086eb12de37045518f7111fa36c4960420b85ba039c3218b3503ca32e463a83ef062a083c1c18b471dd21ca43a384431636344402488390a8214f410584c90d1a1f3c2b9894b09cd082e16e80e70c8632e418a83ef041e2d1c63a8b3503ca0e0c7748729088620e43c9820b005229f41028a6110ea23f449192c1029a2e044b38da70e8e2c6c0248d110d6a092c3d58189103e0b4412b88f512a634220f9cc7507de07cc41c444394fa00a4530901883e7167c221861d20060b745678a7d0aba026c65c83ef062a1e2c3218b3503e6052c3bb87930f2e2d345a38dad0e923f2457283831ace0d2459480d3107744c47f341f381ce00a40f2896512460fbc18a83c916fe2134211842103c207cc31a477781ce0acc3c582dd14fa00a40f28f8310762d3478f8dad041e1ffc1888ae48c3b31d41f7869c888731d41f7869d0b3e039c10182dd19720fbc417831506660edc567861d165203846b3834915ca0e04188827904e2200c02a844306ea24ea30ec2dd01ce080c30e8ae5041e2d1c34d859f10be3bfc39b830f097244c42f2807a8c3b0c441cb827905c20152073c12f05ba32e41f7882f062a0ccc1db8e15069a0e040699003244618740738777159e03841c18b2915ca0c443a486fb1dfe3c042cf885f8f6e33cc89885e48eef04bc16e831507de32e41a680d3200620bc55d92228ecf167c1dc8587138e1fe23b2c1d906a206dc310c60f230d039e18a82dd025e0fbc65c8e15069a034c801861d168e20bc91180e715ca0e0c55d8ace8b5307642d48f3881cf04bc16e831507de32e470a834d01a6400c30e882f2446039c56780e10c422ca237dc31110f2118c22181d1090e0054313c0551b7d188665986eb12de1c5c2d5848d0c0617a2073c2dd025e400c1888247062a0fbc65c8e15069a034c30e8a7d105e488c0138381124632cc08d8fe103b23ce41c6841f10f2246c48e8cff0b5222a40b980b70eaa039c8398a088c3b20bc911838710ca2aec56945a98b3e3bfc4008f01145230ca2bcc0f3102511f602a8dbf2091) (ReplayFast.packedGroup 6 0x2a344ef8eaa888b000c64c41eb86ca20741b280a3014a279465681eb020a049c0888a8883d707ac55a80a7151a0e5c1308d05157109864f28869015104862c188788153265c05280a904c22a2409086c684c3265c65680b515220d9405180a5015204a436380e10d022a7469486630d3907ae4358444816b029c546808100fe01f402e805900b60e4419080b504c22a940218a9909ba297c3038a9d1fae0fa420981ea89bb029c5468391016a09845528227258e0ec41f481eb8ade2ad205ac0a7151a0d9405180a51512137455280b515521b440698129195a279485d8c9b156902d6544833306ca028c03e80a500b207ac54c8607103a27946568129024e03a405a9127020d07ae54483650146029426c881d13ba278c4f28cb3174a32b40948127016a01f402d8081014e2a340828333149a28440838c41116222d411988e103d6251c66984cd001611a410987168c33134c38385f90432170a303c365014602a424e8df9103913760538a8d072213722d4c3910e9e3cf225dc7491e790d961b28aa5097614364348ab90a0b34a475981748243020403f807d00ba0164054805b0d0234a455c88690d0a14345508a9d022217040908bb10c02184c52f84c51532141483c457387de15be43580a50152387441b44e788262dcc66744bb89760d961c0836515120e1c54884dd89ba029c5468cbf04462ae455a886509ce205c05cc31113ba276c63a8c2910a6214420f8d01206a11740e883e91b5a20d405c85498e923392273c0a7151a32fc55c8223156a219418884dd102e27744ed8c751852214c20f903508ba16941f48ced0ffd13760538a8d0f86139c75e8a990642137455c808100fe01f402e805900b6205c4f1895117fa12343e28aad0e4e297c24e8a9d0b72180c68f809684470c441d884130446370c69c81d717ce25c2273c0a7151a0c8426e8ab910ca308c55a44dd8866277c812436586ca0e041308a91102a029c546808100fe01f402e805900b60c447f08f391b56107c213887907d22ae454a85a9062a1d24321881714be2a844ee89db0dd6248c6148f5d079218c442a43658702098454881d9014e2a341888fe11e7236ac43c8ab90b3e219455a8b930f723adc7b086e284c3029c2cc8a8c830303cc254873281570ff463540a781562ac4053838915120e1454886fb070209841238e21065a177465b841f03de15bc55a8865102e276c61488550d0212ec30784e6814f09841b287c5155a1f0c05380a301562ac40c08ab517ae278c64682570466219412384dd071e2a442a490090f421bf454a8329084e355c699877f182a0dfc08b829b0a5a005226ec4dd1512029c05180ab156209840c08ab517ae278c6468257046627946568865014a156c54a900915220c8488f837a8ab70ca48a944dd814e028c0558ab104c2060455a8bd713c6323412b823310ca0e6471087691522402454a436584c202ac5588181156a2f5c4ed8c291786107c05380a313c6323412b823306ca2a748dc8a89014e028c0558ab104c2060455a8bd713c6323412b823313ca32b40528619024e03840828a9106420dfa1b2c0a7014602ac558826103022ad45eb89e3191a095c4328e430d02276c6148bc3083e08cc4f28cad1092091c0528fc50b722a24093810506fe17ec19483210c064a5c54a418183022a441b28c2315490d9613080ab156221a447981811522104c05180ab15620c847fe820304c221a4052835f06ca0e4c069857287630c8420992288303091c19983b113c627946468951195a265c7fe8549040609840558ab1048e0604552886918b62a543de8aa10d0a4aca0c0c0ab15620604544860701a603840ce8a9c83031ecc13088490c1e04440c08bfd23c23f6a0c0c7b30b4e1d1c6898fb9142e06021d8c0ab103a2ac2130c261156a02ac55883b107021bec1c2838915222a2447b841322f220fa1d8cab907622a940558ab1014a02a440e89e5132e1374360426181562ac4130886b154a0ec665f8ab884c302ac5588817157202ac558826115220ec41c4855b15110ec61308a9113c6323455c80a70146095c11980a0874f041473c40a186420282130c9e3191a2ae40558ab1014e028c1c2900904ae2a54119843d06520dfc5c6819881571884052826115223a8c54c83a717fa12347ba81d515122a7400780e1154234c40558fea874f01f403f805b0102016402e8261152225344aa8003110e2a541cd8fa1084e1efc52f823307610986190870d08662ae41d390a709022a9454e800f10ce09840478aa08e1b3e8419083a7048e42f4647832d0902295a176c3231ad642f40f78245013a0bb441546fb870a0c84548469d95421a1455c463d870a2072310c0ff156918661c48ce30c0f028c0528389025115ce40d8cb1151115be1c0841306bd12ee5528445902e27944cb82608887227c80d43cd870a2f5a1d8c20f014e028c12942dd97263c1a168c0a301522fbc27542a996ae4984731420b8bd6123477a41f3a1e21b0a0f2c1d10db23e6a0a4c3a51e71039e1d883110ea630845d9827903de1862057ccf30f6e462a001c3ef105e0c541998c7519720b7409780e7040605245aa80af15d2178494b863d06922d2c0698003038e2d645698b2d0c36350c5358a52800732e41f78315025e052405782dd16aa2ba431e8b4b01ce08147b78333105e)) (q (ReplayFast.packedGroup 6 0x92a3abc03700b22a3a3a9c059006e3e0a3a8c03700b22a9a3a2c03712f5093601b824c801b00dc0064733806e21da393c0371b4d1c3601b80591f591c1e01b88748df700dc5c046a3806e01645b5469d806e0164725464f80b200dc44e4631806e016443e4611806e016444b408b806e016404545c580b221ea2bfc0591131019e02c80668afb016444a457380b22e12279c0591b2913ae02c87aa89d3016401b889289bb00dc02c8d5e87572cdc5a48b2b0b5a3cd470343a18eaa13fa1cfc7890afe17120e7c1d90c26073c7904265864a0992195cc4d0459099613a83608447007c89541cf8b4e3da4665905a807b0764763403b90d200e66668c64806f073c01d803d006e1ba437986eb14f229d43d080390e821f0c3a28e050ff6209413290e3205238e4397873124fa27a43c24037839e3fb44d489b11966221c01c8223006e296426e908507060e8452a40379fda00e453a89af12a6073c01b803d073e31c47668a691fe62992111cfed007229d44d78953039e00dc01e8a5d04461d5c1d58a6518e23fcc5344223839e29747f6803914ea26a4659839518de095c6388611040629a45e98a64807326c444381cf007600dc01c8a5d0d46296411182550406095e1d6839518e24402111c1cf0702301a01cc9af195a088c53481cf006e00e47ba8c7f14aa495c52c42239f62073e53e81cf0a0a2a120e7c2230222073c19588110b86198c52c8a6b04ae15cc1c0809d1b46107c83a857d14e10cae11184e90c6229c42be841f09d60cac3318fb514b20e0412b44eb89d2088c3188a710afa107c04e84eb14b20e747da832909e518c634d8c668afb00ec01e8869102e35944f189db14f22e946148cd318ca29d43278a6c89e7044401d880f01e613547f8860114e21a042be886909e513ae111824704ae09141c28e2114b913a62748a5904ae15cc1c2832114b913a60e78a65007600dc01e84e914e221a440b89e312a22e942758ca919a61d042c58a7914ea1f0c3d087490ff113a6111860f041a13a20e7c2230222184c31881cf04ae211452c46318446044453888690c6220442e1866314b2095c2b9838106f62e1c2e1803b0d0239d42bf858714f22f144f54663873a302a318c2230c262d7c26884d301e615cc52c8879228115ce1118257070221e47da44f39cea29e20e7c381022224ec27481cf0d3e050437284f30bfd13a600a887923720b9c78a422394aa088c52c838904af00ec01b803d103a278c6468951174a095c6548cd30e820bec53c8a750f861e843fd87ff0e8e29942c584ea844729541118a5d09d200ec01e886510d22a0453891e313c62e946548cd314f241ac53a44e9870e00ec01b8039007a358c6c78a7513c627944a88ba5195a32a40928a7901c21d2437e87a114d239942748a648447088c40b803b007a278c5d284b50ae5088e43288691502088c53846218f86309a25ac227258e0e8c3a48227062209e44c7917508221ed45bb87370dfe471425a827500a9187637f8e7c8c0f181481d457399a629d2274ceb909d1137653a86eb0ea21d4c5328a59210a0e0c1078bd3205903be38086ff01dd0e9e14e829502c2055c293807a86cb1e8c07f8bdb15f213741d38365107d143618a8d4e89bb1e8c5ed80ff168e20f45fd813b17261d2404f43a781fe1e8c58d883f01fe100c5858b9104c21ebc59485ad0f462f6c57c831511710d965c987a301fe168c1b88b4706ca2b943aa8f2a86e31bf46284365841e1bac07f87af16522e4413085ad08062c2c18a890d121e2e4c2d180ff08062c2c18a83e90f5e2ca43d18d67069a2b3c06986131f463d9a168c7552181098607f8b3483d738c41f789f31226375a053c8c301cd009602c80252096013a02cc0591562029c6228a8c816b27744ed8c75185220d46be8bc28153181425b89d314c502962cf8014814719ac6a440818eaa169c75786a11d7a121c18887db002a07445ad8a290dc501fe4e9901c808b121c022805d8f722e4a02dc15b00f5016602c8aa5014e2a341cb80b515220d9405180a500b62ad4435857310362a544f28c970ed232b41d3405b80b22a941b2805b103602a44f2405b80b214345524059814e2a341cb80b515220d9402d8ab500b201741948cbf152a2ae403ec61d0ed501760538a8d016a2a441b280a3014a0de48a081051512049c65689e523c5016602c80b51522029c546841f084e10cc43c8a951572187443289ff22361d241888eff0f422ab202dcc0500b30d940f5881101e6207402c8aa5197e0b4455c862106e221e434d860080b307ac079881100b6017403e807f0102016452f82d109ba2a241948a9501e602d45488365014e2a3405180a5103a27744f28003195a2ad40938261020a2ae41518f2e89bb044444085fd153a184c3038a9885a30d9426284d105a22a620f5c365103a016c02e807d00fe020402c8a5f09ba2ae40f58aa513ba188405a8a91084e2a540018ab5014e2a341cb86eb1eba16ac18886310f722f9c5c98f088c6321e42cf80a7151a0c4421884870ffe0d6454c8bbb0c0e17e43018a9c8c43279465689dd014e2a341cb80b5152218c43108ab48c6302d45488365014e2a3405180a51fc22a2409480e117922a72310c365014e2a34432861d152a0c4422e846307d245640e889ef0b4a15be3c58f9b002513760f58aa5014e) (ReplayFast.packedGroup 6 0x3e541c2884284d703fc90588490f72211c20984031f2a3b8462d823503b2085e3078d48807303fc9058849046a21a43e1826b1ba60c441d78351042e107c5c985530c8600e4599426b81fe482c424823510d2091c13587b9108e104c2018f95149e3b82135c24704d62e4c03d88470f161ecc4148f8b14262eb457b484381fe482c3e1884903b2183c5448843103a27746598a8d1a9248b43c587b310523e2c6c44a8d83b20e6475b4a898b4e3c84542cb8f1a712a061078ff894fb0c447ce467781fe482c42487b317ce19dc41486690ce608d43e28b2710562cca53cc60523dd29d63a48311181e4302536ce1715c529a6112902692af1e4c85b486785c61392047c11d011d0f6657b80e115990dce00a859f0d3647e200ec01d0ac50bb61a5890f122e243461e870b0ba9095e24e89b283330e6c21382ed06f20ddc200901b07b60f6412240e7926a1472047cd5b011d033637e87a112ad029e0668198811f039c60f88670b96311400780710d0a023c0028a6c811f039c60f85cb001e01c434285ad188a3e841cd88670642023c36181bf1e32095c52690bd083e215450089ff014e25f463a896519ce173c85b88370c660dcc29d870b056a29a212bcc4504ad29c63428c29126a21541718d910c6a067c2724a6d8b963efc00780710b5a0bb41f48837198227b4614893510aa0b8c3198635033e15ac2724a6994722382532c0e1001113de614893521a5039e7518f7501ce2bcc2e58ac9162a28d48718c4516762dbc0078adf00e21bac02485ad1e96381c4c0897912fe080c103879712a23c44879806f1f7e09244b340e78b96039c007807081cf16b47d0805515922c5407384f694bb0fcc3a947f381fe004213ec76d0ede144c28a850f05020a0c13e83ab121a25e43f98f8d0ae51fce12586a30d1e38a21d5c31d07821c9c42b868f0d450e562d687f280233a8c008429f82c20f82053c9ff12ca28044be85d102e618d2008cf751c462cac6ad8a57002216b47d08055072a029c14f4395988a295c7118fa116920e54375910104060eaa52ccb991655295e711800e93bf32ec4ef4a5580ce25b2528c68f10ad1b463688030949b07bc1224a3f8e32283a4c6c7b5131923c647d86a29167036c07188e29163193c473482d89aa3b02084c0f702112056403831706321c5c00692808cef19dc5f34723896e3994077c80d01dd165e1c2820f188620621d2c755074904261d78108874b168c284413f94221332086c10d1ca902c6028839d074a01ec05884a91f6e08fc2b1813e874b12cc2cb850884c30e940e781d594d641d20c4c071102e2cd2038cd5b002301c459781d503123efc40a8261166e0fbc18a8c4515ba3e845988723164201c4597839b00222c4c80a838311062b1a391c071032a2cba0c4c2ed080245640388b2f0312311439188b108a620b45458309048a156a416c7ed0c1a20b2458c7a50b4a1ffc6d681d11c691c8e8ac87a5085610a42248dad0a6b1ffc2cf85a511660052221c079061e0a545ca925a85db0e6c64b8427088633820c4c071165e06240ead0a715e106265998fa1166228fc59b8c4515ba48e44cd8bd5183e3714119839b0ab501c635a8c1f188a20541308b3710ce06247df800500e212045904189988a062457883fd084e0bb20c4c071164232ac5898c4515ba3db456380491f422cc440a8261166e28c4107838303121224478891304aa09641de88b110e1062660f807116423db45638c4515ba0e0c7d08b31041e32ac5898049102a098459b8867146227cc6a68eed087a15cc483906f11de32cc88a81890e2e12340ea41898706201c3788188887b219c86f40718b9628fc59b8f75158e307c4338fa11662311456e839b1d462c4c24e8a3d15e244041018c1b13462e6c61e89f50bae01c441b41b993d238620adc6ff0e022034679872301e2056c2f58a2907c1033621e885d0b0e3acc29a81b9019928fe40a8260943f0c8c854441b831e106c1b04a1d8d3a23ac11d4a17849e441c3c24905920a3f4468a4a1197ee1a72504c0f3022e00c24e0c9c10a3127ae2dc8e7c93bf193c6a045e78126179a426c2831099271e5f388471a760c3c0d649c192b21a8a47fc4b911fd16562dc80f9072618242ca497b9e1a3cca25dc3910975257e4069161020125563a390269297180c5a049478dfe1c0413a48ff8f6a1cda47ec013106523d65aa8775169523ce419906311cf1e543c984f2825b241409648e38df613ca0c4c20f18ea32e486f834b0afa0354383405980b20622470c0591e3d00de01b80591799233601b80591fed002601b80590011230e02c8aae918300dc02c90e69163016451f412d80b200dc09648a980b200dc67744e5806e0164272489f80b200dc6f546f9806e016437c4569806e01642b4489d806e0164630489980b200dc80c4897806e016477d4895806e01646064893806e0164833402180b2008200bc03700b2005a43fc059255d21f602c8f88849300dc124487b80b200dc47f448580b200dc242487780b242fa43ac03717c521b601b8c128d23016401b869090bf016401b88cc8797016401b83ca909b00dc02c8f70908b01648a6482b80b200dc6404825806e2a8a3dfc03718111ef601b805910fd1eae01b8059143d1dde01b8f4c8ed700dc7bd476780b23f323b2c059006e3fa2125c03700b2))) (q (q (ReplayFast.packedGroup 6 0x10cc59c422d883e01240388b350086206c4f28cad13b630a44f18c8d13ba248c63a822d034a2152156c38f06420ddc6318233020a1abc8c6820301a60d9c130c3e91c5508b60248071166a16c42d78809008628c420f842719462f0c581906108ee1a7443a87071e4e077c54741ef80e22cd4021881b13b630a44f18ba503de16ac4028e2102220cb41198cdb083e2ce442a86810c02131439f41ef80e22cd402180f91642206c4ee8c2f130e1744098c0d3195d03e607c8ac70b2a27c207cc07101f218a41c783211e522b740988b1303de080c116917512f601ec6578b311c360b2410e80d3095a024a116c071166a010c07c8b2f0c522b740988b13009207bc1018bed046602841168b391036278c6468f2705a6276c614811b146214dc71582fb06660fa4156808510ee15cc2ae8eeb0d4508b640d89e5195a2f2c71541ef80e22cd4021881b13ba31d41c7832103dd04c60388b35008603e4314881b13ba31d41c78321026207be719835e826301c459a804301f218a440d89dd18ea04c40d5ce33195d04c60388b35008603e4314881b13b630a41c78321026207bc0508b3906ee107c43c88550d022dea098c35b071e0c84794809302621a0c692897a826312a4080820301f201c459a811b00862cc41168bab05822ccc3818085099e3b02042c38f064221e422d808503560264526837c81f30e3c1908f2915ba03e47eb8caf06be2b1c02980d30406098491f897b00f6024c4bb8b311c360b042f384ad162612a413587ff05ae04c481a44ad80e22cd41c7804300921abc6f28bab046627945998cad0e0612b22f3c071166a0e3c0218617103a2eac58989e5166601243578cad0e0608cc256c125020a0df443c852d0f0d0986301866b04062b1c1c7832100e22cd425681ef01422ce443286870b72329c58940f9871e2b742079175226203e4563883b01a6180c2dc85e309662c4c301804300e22cd46f2804913ca32b409481bf014503e6207913122ea076407c861b10de17b42598a6a8087010c13043598642025c335826b1a921b741ac844b07ba12b608084ad0bcd0d661908097062211741af887904320d6408081368087010c0388b350e1721942d4ccbf1671166625a8adc84c3010c0848071166a09841c4826b197e2ce456e8311008604241c08071166a205c4ee8c75017234f43ff40b98f8602e2130c04302122b1c1308ac7008604241c0859880870e040388b3500862b741c48ac70ed2247c5988109008601c459a8add071227c459083810c52205c4ee8cb3185e39cc2d48e490e16125c63a87970f32276c5638a311606418c279824903ba32da4f8cac701f2226c31f81ef1c41247e0388629123e261e1f48c790311247e0848071166a010c56e832107122b1c1c0835f044232da021c109008612d45984043965e01c43148b35102e277463a8da9008642dc0d4cc2b1671010e3cb8799165e01c431481a916422cd440b89dd18ea27944cb89db1852278c5d28c2f196604241c08a31106e0fa42d4870b093a2c4c0218f0b1672445c67a835113be27c444f45a98b9e175c06989870e9506a60d4810909762cc42d48b1300e218a459a881713ba32cc1c083210dd6370463a8247066628c408d8cf11fae0e2c58183e9123e418c41a87990b8906a61c0810909762cc41908f0b16722a5458183fd084e1a5c5b881a9010916a60848043064216a45988f0b16722a5458183fd084e0f8454ccec50d2d2a560388629165e2cd4518881713ba278c4ed8c75174a30a48318d2115233bac086c6eb19ea227a084ca9115e102c630f8109021a187c3aa80b0821b073408643418e2a0d0441a46c98c3616e43644a9180e22cd41c38ac7070a2b741c087690cc6044458185c30546000c4ee8a9120b6319a548c071166a18a440b4a6786223ce221fc43f1671290e199822b0622430c4518eff002924f60bd88768e671ccc46944a388ae11641b341e186760d144ee8003160601c459a8b3910ca31d47768cb9185e172c51888330ba2175c7ec85af0a863ea42be8ac7127a0784251499593ba000c5818cb9185e172c7d483b5045e0d2a495c07110362cd21fdc5c511c224ac4ce83fa8bcf04042f348b193ca265c1a88e3d09c922668ef88b08e471bac6698083143909364ca89f31402251435f8833106e09342a088448883187c391443f9d6a10fc00a817508811dc62a188e08ad72f8441241e1936a32e45188b2100e22cd40708a9116620e1c40288090b5e16c47b28ee906960fd42b5849903c222643a48adc8ad730bc53341e1840628c424684990e6e15f4033878b0f421c1c4b08b3303c21dbc3b8856b1485299e5338b2095230e1c40e89dd185e3f7a547c3891f7502ae0ec839301552a2618487e92049210e6278bd89053169c30b928d0d42315c372830f03a22fca33bc747096e185c2d3807f0a120894029407f8e8e12dc30b85a7226201fc7c040b1816239b400a4643875e3c0a2a9c6630b850d464f2899713b630a46d2426b871e16942cf8879206900e601c826b0cee20fa135c67701fe482c3e1884908262e4c2018f950aa219c477087ff046a0c4462d403981fe482c3e188490f8a0d444238b9304d60c4486087ff0c86162c2d28b33046a00e434288692356205a1a8c7c501fe482c42487b317ce074c20b8039179229f473087f11ba6) (ReplayFast.packedGroup 6 0x211c6f183e908062b1c5e48b0316420c545f28d66852f01c459a80b915e20674589848715ba0e142d3866d1a722c8420a830f10061d1c598881d01722bc41078071166a0e144ee8d171bfe3f8c563419d81722bc40388b3505d22cc41ae8b370dd610b40ce8add041e0a5c33682c116410a5e05c8af105d22cc40ce8add041e01c41ae8b37085a2cd442383e908060a5c581419d85d20d7459b842d166201c459a80b915e20b8442383e908062c0c1fd83151fc22b1c8f189dd19720d24069819d07690b8605c8af100e22cd433682e11642192c56343fb85d20d7459b842d1662017405c8af110f21f5c2c38b3307f6211c22583d0885b02e45788071166a0e141c38add158e3f840ec82e110f23d841e843fb80e22cd4518866d1a722c84153849d103a27746598c2f1e3a36cc1e543d19de648b21aec071166a2cc402e87c30d6a010c1ae8b3910ca2f5c72189e313b62e946148bc3034e2194375911719ea1a421aec05d0faa0d72174c2e9180a2cda1d3c3110a910ba6174835d9666010c0388b35103a1bcc021805d0f8601c459a80b915e21ad44ee89e313b6000c5d28c29160648c439c84c9087e21947218853034e0b7c34842e98e1201740388b3501722bc4518875b20d61f5437e8dad166e2ce40e8804310ca20644ee8c7500062c0c215883707d20fdc1fa83fb08c213bc29b87ed061e290c398405d81722bc402e82e9166e0e9c1ae8a7507a22ccc3d086fd079a27740018b0309de327c3bf89e900b60f841988b630e690f461748b3707a20f32205c5a70e8e1fe21e8c3d100ba0e9c1ae8a7515ba0ba459b80b915e201c459a89dd13c6276c0018ba518522c0c1eb8b3910c2409494686d321850f5e5d186f310ca33d488d8e17034e13921e8c071166a0ba459b805d074e0d7467981d708c22a2459c88650f16010c4ce435d85d22cdc02e8071166a0d7422d886510ba2ce21aec0b915e20ba459b805d16620d741e689dd00062c0c1d383d1193e0f5c14d82950b3e169400a807b02ae33821ebc07107ad0f4605c8af100ba0ba459b83cd13ba31d40388b35074e000c581840b1672219469e435d874e0ba459b804300ba01c459a80b915e2169c75e8add041e0f444ee89e3196631d40018c8d24722c0c59984ef08162ce4432835d085a118417d82511a7a08cc2778c9f0652338402d877f0e06032c1bf442d9d7a169c02e81d703a2343c00a87ff1f92116403d82450a46352c407837686bb0c24861835d0ffd102e4308cb520490f4617483cd166d0e9e1748b3701722bc41d385a522b22c0c00189dd079b010c038881d16690e9e1f483a70f160ba459b804300e22cd44f788650b1a2ce21d3c3e905d22cdc021805d00e22cd43ff8309204a2ce44328e2a85d30ba46028b3085d3017409783a7079a0ba436987f508c10f361d3805d00e22cd405c8af1150a211c3c587a317ce2ccc0eb86ed08be11841c0831115022b721d3c071166a02e457883e908062e4c58185a50f721ffc1888add070a083c14b412f825e2e4c33885a50f721b8c22b87fe825f04bc1748be70fea3b7a174c5a51cfe48b43fb8e8a825f2a1442385e517cd016e14d8295074e00542918a5b00b504265c9864908ba075c205405d80e22cd405c8af1025e04241c28387166e2b74563805d10f10b8633686731a7219c420a85c680bb0c442cf87ff00ba29f2097c0b915e201c459a812f16720ba459b886505c2167c413900716050b860388b35025e2ce41748b3710ca0b8405c87ff0f162f5c4ee8c75084e3b5a174c12f16720b8420f8071166a376c3ff8a850f462f9c59985e50d02207468589da825f0b842168437086a1a845818015025e167c35d8801150a0f44420412f80e22cd405c8af1166e04bc64c42e185d20b841e6843701490f361708b3905d202e45788071166a0c442cf87f70fea2b7400a8e7f08562cdc581886520110b8622482e9083e02e45788071166a0c4456e82e10d021a8459c842716060f34598844d166e2194800444d950a2faa1e6c071166a02e4578820f079a2cdc54288470f161e8c8598b32879b219464e83cc85c30c4456e8451089a01c459a80b915e21b94371877d166e361c59c88651efa27740018427160502e60388b3505c21c2c05c85a888b701c459a8043056f2064116c9dd18ea23f205cc2e1008601c459a826b17ae27744ed8c75185208b418880b90ffe116c23b8ccf083e075c88d8d0f166508b617080f9071e07bc2548b31011a2c845638add00e22cd40218bd713ca32b44ed8c2906421ad451882b714122c4c880803108ce01241168203020a2fb474c8687024e08dc06b90ab0e660722254c2e1056e2c4c07c8b2103de2b1c56e8071166a12741168e6888ef0c441d1845c81730e8c05c445b87d245d441a85a51c490d9e3cb857286bb075c687435b818e3382170cc23166d0b061ae881c856f0adc1908ba10c1610bc43c905b05c2134c0f885f8856f09ac1c7832100e22cd45d08ac700860ddc63182ad206a08cc08c8b0300f2093c1608b330f8a0d6c3ba89db16620adc2cc435b8d6a30a45ea8b7d2236385c65484230ada1a42160c0771b5a1e9464887ff0a460b9c00a41f18b86010c0388b35071e03240468e45040607c45988377175621e45998d1b0f1603d2156cc63080e406c5b8422d808601c459a82ad045a)) (q (ReplayFast.packedGroup 6 0x251c2b183930da1008e402870f004502e600688d880e31bfc161406b86321c1a02ec9dd13b631d461484e910a1010e035842700862cdc05c806b00ba3374201812b1d2e3c1c5b990c3149501ae0218b3702ea07f40c58b31035212740388b350dd62c0c0358af1146227746598bd3041207c40f7888b0ed639a20f7c6eb13ba32cc5e9820f13c6254465c8c2f093a07bc0258387256a071c46641ef8dd627746598bd3041208446c489e312a230bc24e84ed0a820f2a0d4c071166a017459780b9164206a45998b1303162cc43758b0300862cdc0358af103fa07c44ee89db1852368459c80051eba2df47758d910b5e18c44a487a3099a188416841a980e22cd402e8b2f00d62bc4581831503e207bc0d441f180ba2cbc03881f1166907f60388b3500ba2cbc0f88816831701c459a805d165e062c0f8c8690353141459c418b8a0a02e40218b3700d62c0c02e800503522c4c3a78a730f660c4466e82d12092321417b8b9300f6062c42341ef8f8a1bcc40b8f91184e276c6148e1716fa3bac6c88a11254906a6035805d1606001405c8043166e13640d48b330e9227f20d4c071166a0174597881713b630a44f18ba513ba26d43798b39000a3fbc3e28dc508fe446c5be8eeb048e092c50e81e7098e256439e40b986ba010e0358af100ba01c431480431606000c4ee81fc808701c402e862900862cd40358af1165e28c42828b39079a27744f189db13ca31d45d28c29195a265c7768d9101722cc421e8d4d113e15cc34590ab12d2215420f81a306521b1c2c88fa9158e049c26f80491ac639ec56e40b98a0a2ce4038805d0c522cbc05c8b21079a276c6148d9113c62e941db85b903521a2c194805f1666446c6e281e185be13920dac77f1cce1ff20d4c0b9164216e4038805d0c5214141e689db18522ce470b8b3303071bf445040f985c622c205cc071166a0174597806b15e218a402190bb13ba31d441b83f50a0a07840388b350086017459790bb00d6265457840a1856a24a44b389bb07f2018c0bd81790f3a175c24e81f280d702840d4806b071e060c59b81f1036a107c213842f160602e459884b501f207bc5269100836b060c59b81f103fa276c614805d165e364403589e3174a277463a838f00e22cd4518832d055a2c0c8318eeb036a2cc425a80f92202293404e82e71ce602120c1c0a103062cca0f8c07100ba18a459b841311ee19d449c8679031e29ea0cec793133906263ca83f113dd05d65e48b20814301ac02e8b2f00e22cd405088690c522ce459b867f1d6629341d840a180d608cc1c7805d014206244f18ba51b8a48c459c87c31b0e35640ba40a180e22cd4088832d19b6107c7408b3880d7028459c8071166a01745978869022a107c0c489db185201ac88d8b3280d701c459a80a1167201745978869022a107c1c7855b1c4206244ed8c2910aa1a045818eeb13c62e944a8887906420dec0358183166e02e459885990dfa0c841c7805d00e2091c07c81f10bf202343158117095620b20c1c4131e0d01ae2ae8ac7098a13542698117162607740358b21011a2cc450d8722822b0e3c08a40f58b860a7468d406b81ea10cc03540f580d6107c0c1870500ba2cbc0388b3514622ce40ce829d17922cdc0fe89dd13c6276c63a8ba518522f0c67c8ca30f861a2c545878102de1e2c3d088351662227c15880f483fb010c495419d830601ac20f8b39160607f4598835d017301c459a805d165e28c44178043033a2064345868913ba278c4ed8c75174a30a483181b480d7060c02e8b2f00e22cd451880b916622f2459b8043103227744f189db18ea2e94614806b1672364410d8af1065e2c0c6908eeb20c6227a197c29d143d086e0388b35008620644ed8c2900ba2cbc6c889e3174a277463a8a311a9a000c7768b03113e1a2c67c406b80d64af20c1c05d00e218a43d78b368173017403880b90c52312459b40b98e0a007c0fe8b03065e13bc1ed818300361eb405c809900f23a9c10d8a4d182907f60fe835d97922cda0fec071166a010c629870500062bc411087a10e6a12e479941b598ea348444f406b836a01745978071166a01ac0fe88690faa2ce20dac4ef07b606d40c1801a83fb01ac58187c30d021c1400f8dad0faa2ce442885b913fe2f2459b800324922bc2035c705003e0e7c0fe806a85d3154c63342e18c463f9a160c74f14d106760388b35166e32745eb40b9a1fe216a02ec05d01720a5c0ce8b36852f1f9c3f487b917ce2e4c33981d708c21b8c17b81bb0b0e00520cec05d01721fa40388b35033a219459c87dd0fb61a8400a836f14522d6a0cec04301721e2c038899d166902e61608297166e067458984870b4e01c459a80b915e20b844ee8c2f18ea32e40018b0306ba0ba4414913116720c3c1ff88651066200c3a3844300250d7614b8b3700e22cd405c8af1033a2c4c2438add070a169c02e87c30772189480286811672219472142e9964201c459a8add070a169c5638053076a37fc2eb8809091a379c3058509041e1d1c59842e180e22cd405c8af1033a2c4c243863d15b90b060388b3501722bc40ce8b13090e2b741c2881d052e2cdc05c8af113ba000c5818297166e01c459a80b915e20674589848715ba0e142d3805d0f86182c21f8a0b0db90a5e0388b3501722bc40ce8b13090e2b741c285a7052e) (ReplayFast.packedGroup 6 0x33843278ec505be0b5434b825108711ace24083b5062a0ab41d68313086e1e2c35882bb884e19843329159243e01ec1ef82bb052201c40b346b1853a0c6418b8315082a1e5440484350d0a1ac410d863312ca264c4ff8d9f1c7a219c42a46b1882a202477683f713da12f449a903e8d571e2c76d86ab05590b96404868512c62142073c0e712f103663c58709094a036476d82ac8573109c1ef855b05ca117476a82b88ccf199c03d40d98e121414252878b0d620362220c9130ae6110480b82090eed1ac621b829d0d0a158233fc67f0b8200522eac38107063ed41d64561907e20f43338b928883038c4be89130baa1c4480b40d98e12129421a842d0dda1e44282829d08821e2c355800f025a2f6c1da8561101603f44818e29189e266c5d2841f0d62036421c820f183643b480b82330c0e46e46b683830759158621a84370dda1e44096878f0f1616bc358861f0eee1dac4a184f30ac210e406c8857140225f44898f1b202d15862d7820f202e2454487891717362e94614899717a643b466a88570466133420f856123721b040e283ac8d631bb414182090d6210e411b9057114a26c2358c28301b2215c4ff89230d61036606c866710791ac672683c6825b16b449b8e2913121084211812d0c651aae18a8bdb07691106384844109491aa642b8e2913fe16cc49183c9109a0f1a33bc5531ac2010a2c8c8250af911065e483cc861b035c30342a58de61f1c60e41fd8e920c3410f87fb054a08940fe42a585e20a9203fc07f0b2233cc220407f8cee01fc3db89548d4f2d8c2e346a586660e1c202800315a11a861d78465031a04f234cc31513991866305905b0c320052179ce2105e60cb234ad05b05d10b9e38182e68d27007c30644bf890212fa0cec86b033918f603a863c80b706a402d412b8dfe04aa33dc075133118b6316867a8cfb18b435946798c5a19f232ac62d0cf1006e316801a82d718b40b545338c5a14ca021c65500851946328804282cf059c021415d82ba010a295c52b0085198633080428ccb199402146698cd2010a322c645008505660ac804282bf057c021416582ca010a292c5250085199e33380428cff1aa402146758d32010a32fc6950085197634980428cb7197c02146598cba010a32bc65b0085194e32c80428a5f14bc02145c18d4a010a290c521008514c629880428a5314a40214095812a010a2dec5c1008516ee2dd8042806f009c01b42e78b7a0b9a1e9c00b07a502d643280b487cb33ac1f2464d8e3622a2325c43d10f50e8e1f88a5c86b30e8c1ac415b901e056a0f5c31503d519262de8c8a8c8f0e64625463d8322292a134c78d04d118ae6fa84148c53120432340eb8b8603aa312c7491d5918861c48d2e8c3f009c459404181e60102306c393196d13863aa84e08c0f00ac44945e7805221fa2efc8170829176e82d8bbe8bb310bc729412b864a04aa2e3c703105916a62ec85da82ab16e40aa43278c0a0c9a2ccc38f0bbd0b1651482c48b23187c3f0458d8e9e321a2b6c3a31e1d15ae2dc86068ac73a141974405880a0ab209cc1390871154e32680428907194c021437b8cae010a177c1110cc6170c6338ff120b60904662837b05de0bdc40780f309061e22278c441096e187c4e98a6319e50e76300857709e2135a1bdc111073a0dea2a5c6ff0e02045a2a4c0f3022e0dfa075c56301d514fe1bb838f072e0012007c00f2415137e00788f480b3003c02c44cf801e37ea0d0c00f034112f6007853e895b003c5cf44a9801e3aea252c00f1bdd1206007922288b7003c93b444d801e4a5a221c00f24c510fe007920080af003c02b4439801e2b9221bc00f167d10d60078a40885b003c5a64415801e2d4a1fdc00f16350fe6007862a879b003c59443b5801e2be21d6c00f159d0cbe0078b46860f003c3ac42c3854610bc6318004853f1e5c5f48b5d1326411a12ac60901ee1e6a0cacf8b103227744da876f15c62d145098af6823b0c6410d40ff86620a7a02dc78100b61dfa075c0eb01a1023e14d8439060d00462e785d101be224a007c195090206541d682c3076a04740ca8333011e3efc5168b23158a03fc8718bb300223b745928adb001e141460f86ab12e635fc1268489135637047bc928704aa27b44fb8c29132e215468a875284ab023c7df906310f615cc42a86a3140a265c6cf41ad835a211a0caca570586388c577808f1f7e3e8459280ff00220fbc0ca86b1002620e44f9848910e2311456d41958586388c5778011032a023c7df86b5094a307a0cac2c3032a388c59141958c1a065444182c3158a023c7df87f315de000c47783ef062a010c1da8c931d4a3b745928adb097a166c0248383121e0954744890d046e40c42b5832e876b388c75182c316210e7e353804286ab0d5462f439b8d1235fa1b7cd9f0f7d090e121905a850b23c4142432f921241ba09bc559026d0b9e3bf8b630a4e298c03d41998ab2152c3c2408f9c46023a053c5b9065229dc5d78116811f003c04782e706520662047c0a701fe00441978c1f011e2c9c007811d0736156c4b9835d846639d2197c08f023a1aaa173c0ff0022023c5b042c3811e1fca156cfbf16150a7660f8b548437145428788e283fb0c34166403186420dec722803083e315cc3bc41a98e0a27620c5c23b03ce002c39e41758d061c9438e412b8e02))))) (q (q (q (q (ReplayFast.packedGroup 6 0x109c19483ad19c20f7c067830f06120a8476a82b906fe11640d8801520b6305a067c3b5084e11840eb81d1003605ac067842708ba0e5c1c0846103a2075c0df812707921ffc2d2807b051a0f8c17c816b06da1b4c1ce43c9813a0ca455982f106fe0f8c0b580ca824f10e421383290a6a00542bd85871dfe091436e874706fe0fec0828049024e180c45b83cd185e3e4a1e3c427071e0ff463d845d0452088418482a1143d0ea632b865b20563bfc40188271d150e4e2cf865f0dc50de60b2867507c22044328436b8b4e393a192c3ad079a410c1fd428181c62f3a0a6c7490622074467288a28297249450083c9078e05340a58761050213cc42b868d0c9d0bae0eb866f08c21b8420f8d92855716b46a741ed850608dc0f6400d801a0a16282829c84a3220495b8fc4847b0e4c4c7860c829f04642cc412d94560eb206cc74904fd02e63a4880320921fec17b82f107c60f7c0af880f1aaa1892006c78b029e3b6c3c580d9065e094405c800d025a16f40a78329084e0e5c1bc8c3507ba152c08c81170cfe346400a852b02be13542a98d750915053e156878b01b20cbc12880b9001a04b421686f3001e21241e68437029e08f420a84b5076a110c51183ef13ea16c42d78cc1221a26e4345868904bb1084102423d8f161582102c63100b225844e5414f8ac21202096c42d0de621241e685ad096a0c443a483b52092353c1d681110545003609682ad10921e2c0068edb0901003609682ad087210b400780b904a203641978437084e0ca40a7800d1cea16ac197823306fe07762a58812801b0f342d785b1055a10dc21a868b0d1213ac00684e5223608f4500400d879a16c421a84370d1216bc34584eb0d0216ac7d483ad0652109c16781dd001a136402483f91b8a17ec2fc89b10a9613144438a3b1aca0ed42ea904083bb09ec16d90b507be443c20a400d87f61a042d685af0b6216ac3798435040a32a44d489b50ee61cf4285896106f600340b281dd002a059c26986ff1ded081634085af0b6216ac1948435098a4a9427d894314761c9c1da8b9d0baa0814175414f8de63e7c49b896f0d161a2450089a922362e8c272412d885a10dc12880b9079a003c21c812d0f16158412e412d8de610d42d68685126e202c714812d1312108c21082b305561474319814f0a2a144c27588a500b1097621c800f109202e41e6825101b20cbc21b842d0f16105421f844d0f260e3c12e880d0e0213a212ec32104ba1cbc24686f31c6e185212ec6f3086a1d1c1fd839b04ba27cc71b893684bb23cc41b83a322363d44500876b1356415a05cc84901b20cbc216878b179210543ca879301720ab4142825d0e9227ac2264285887e105414284b5076a000c4ff911b083e152c6bd428590921134407880d0b520b5212ec3b1109210fc20a84370e5e12e412e844d064a262c1c78f2884bb10d425a8625076a05bc001857313fe446c6c8824a81732f2421f80d9065e094421b842d001e0ea420a87930f2a1e2c12e80b9087106e641381b884bb1bcc1db85cb086a1e2c25a8749076a0ec4198825d04fe02cc0b3836b140227fc142893686d716ec428911b0d02107c32883e10cc24562142c6f30f261e5463a89b51dda239c2e288f90b6e11d4239836a84ff1c044d0425d876a1e4c3ca85cb086a1e2c4d48c75139e3bb413f88e7000e002c46d40b98b761bcc20a825d174a240c2e5843504fe001c00580b884ff2e9450188510d16364488d89a9136a1bcc1db828504fe11d43b9425d9b8a08cc213832904ba2282142c5bb0de60edc21a89a9174a31d44da8a0310a2446c6c886810d1609fc3b9873d0a1625842a980670d563bb41da427f85b60a1205cc6f30b6e02e446e895d046e415c73a89a90d161a244da827f0d450ea621f8415086e10d43428187140227fc50289ab132e273c53085b5075210e482b86fb1f52239c68a83ac8753061c4ff8c75106e0fa41d443b18dfe12c439743a9940a265c34286c3037e109c34b425d8a960dfa0bac749044e09740ba873684cb0994156433d8cd2199a132c31509760ed2128c0d9065e10b41288595079a1acc1568265075210dc20a8315076a0e64282832d053a120420f8685067a21521d4c415079a0e7c240839f053a0c541da8399067a0cb420f911a84cb0ab418a83b507320c4c20983b1075208843498264867b20244038a0113fe25f463a8ce70ba220dc19e83b48b2b094406c832f0d660ab418a859507691ace7d482508d571984332807b04520804148840d00e2024a30ec6850499094606c832f0f1609441c7861d0b52023435584b509d116a61c784bb0b52257c358ce5109d118761c783130f16187440686ab1e5204048b1897a8d5702342e1461d86260e3c25a82d50bd70234274c61d14110b561c78f2912f612e42f5868313d5094612886ab076a0c54156850509020a742138415075a202406c832f086e10b435882d51b160f342dd82df19c219441f48681001e330216fc5bb0b1e17ac258806d02cd0b5618a82ad100e0c4c21b843512f230bc4be8c29177a264c4f98d9f106e13a41f4885107be1a0413d85bd0ee6142c2a942518d560ed418a82ad0a0a120414e8427082a0eb440480d9065e10dc21684350d660f346c5897912fe30bc4be8c29191a264c4f98e3d1b3e20dc77684e907d20cd419d88e710a6) (ReplayFast.packedGroup 6 0x24dc34785b5112d033e00680cb079a1e2c51b800d01960f34093900f094a180c72c86dd201a167c26b40cb824e00343c5812f0196211c20a81a10dc609ac2d2859f076a21e4230845f061e0c241c0839900f600541d680cf055a0464515815903790686097878b001a032c42384a5024e075c0ec83ad019e0ab40d08433085e21e4228844f2092167c3ff87490e8e160410283b506420d7c1e2897a8343172c0d083b508ee0f1a0d0c1d9075a075c0df8847082a000c45b82e90872420c0d083fa819704bc2e5800d085a1e2c0d886591a7219cc2d6830f04b20bec0df81d103b20eb41bc845d07020e5c1c78439076a03841928747065e083c1768313062a0ab44eb90b5003605ac1468245019600fa1bcc6f303b20eb421382ad06f2308c1da43798b5a143217dc00d036234e418786590b5a04bc21684611b86119421383b507320ab41d680e10de603f47d2425990063bfc36c8290836312940978127001a1e2c0d88cbf06f2096440190490db20f5212cc379053a172c17d8311061e29ac1639075075a09641da838f0e9a0dda1bcc29d0e9229ac83a83ad06f20bec18782c704b20ed41c7832106be08841bbc5c309d109662d6843907f6012421686f301c20e0c10282ad084e3fac3d8897912fe06fc4868c8d08be096419d837686f31d2421c83fb14d641d41d680490b9610b406280e107060814156842708c206fc36b8325025216ac74188ba840b10e41c180e107f6012420a800307de22dc10240c5876a0e3c1908dc306be088465786d701890b1e32b865b00f506c62528127001a1e2c0d0c7470b4e200c18484870772014c2058cbf0c160eca097c127001a1e2c09785f5094a06842d387470c16200c22b86e4834306441748439197e0a7400785f5082a0fa41fd8a6b20ea0eb402481a107fe103c15683b5000606c41c188b713fe108c0d288568343172c0d0819105d229ac83a83ad08720fec65f829d001e17d41f4842d00f6195c163837722020ed420e80e10ab63fac119897917aa48c21bbc5ad009210d41c0838f076a03847f58bcf0f6225e44c18319062e2f5445f8ba308fe04940cb8896858f0ba45359075075a0fa41018721058e0ddc1c0838f076a038467e8fea86ef16b403d85a505d229ac83a85cb06ee109c225841d0dca00c42f78e7c86ef10e41fd8a6b20ea0eb402485cb078e118c0708383037e1ec2163c30908a6112452681150ab610720d0c19105d232fc2fa81a1078e0ccc163807b083a155442c83290e6e114c7ee8376858f17d40c88079061e0b1c6a988031dfe1cdc36a91c885d30ba41cb8749090e0e9c02a8e0b00f504be1e48127001a1e2c65f81a1025e0ba41cb8311090e11f20d0c42f08924122097c3c9001a1e2c09787f90ff6167c1848453135a0052097c78b001a172c09783c7066610e465f829d001e0f241f48ed906f20c2417a8f151006339417c83ad0b4e48b415680e10706105418a83490006243c0d889ff124206842604379825e049c006878b002a22440678378879304bc1f485cb024e00343c587490e8e10e453583fb20ea0eb40678049055a0de443c83c7062a03841c18d67122e32b4102d083024a065c0d8c439062a359c48a89b9174a10b437983fb036216b42d885af0a0a0a945d1829d001e08121e3c3b5071e09ac969811506da29321bcc2ad075a10b4379843907d202742cf85e50dc61b74225845508ae368c3ff8dbd0a9617bc2c084830b5a06c473e83b4836303841c18698825f049c006878b094a0cbc201841317260f4415683b50b4a07440ec844b08aa115c36e83ad025e200c30580e107f60c1c02a83dd0ae2450c2e185ad04de0f1c5594127801a1e2c09384a50362211c69c86cf0d9a2a141878587052321e423041b1972619c441e4127801a30140068cbf001a105409387470e9210e40d8865d053a10bc1848f15075a0fec340878b06f20db413586cd076a0e0c1484379882a049c3a38749087206c4006865d053a0fec21783091e2a0eb402486810f1604541da838305221b3c230819106f20f3433c80e10b5a17448f38983065246a21bcc6cf085e16e489887e500e224bc2a44291876a003c1d6842d0de61e4c3ca800d086a033c15683ef00060c5451589a90d520f3423f82a50c0616e426287531fce17f40b790868363416c0064127801a10b43c5812710f206c43e187c50ff60a74184902483631e2c006812710f210b420a86f30f261e5434084350d3e00541848f1510061fec1d685a704d61b3436987dd07f60ed406785751e32118414e82ad08720e041f48003135227fc918847f054a215c26384230ea6197427580dd0b6a1a62093c59f0b0e1fe2067c00d0f160ca421380cf024e0de467083df02be06c403d830f051a0a4429a8015012a161c1e3c5810aa506c62138329024e0f7c1bc80790b4a06c415080151daa197c290837f0dba17bc2a94127884e0ca48ac85a5024e0f9c0b2865d0b7a0be42a9836d0a420052067c78b1c06129400680cf0a0a0ca41e387490622176482443c7a2b216941e383b5075a10e41c182f906da416c37186dd037e182c30183fb079a01240708f2486db0c2417a87fe85f345642d284270652156c1bf84551a9217cc3714127a2b2169409381b186120bc43ff412787fe0a8482d81f70dc611542ad40cf801a1e2c70184a5078e)) (q (ReplayFast.packedGroup 6 0x37141018233081d02b62258a97094a0e1c2b98ac3015a1af22f9c5f315ed0a5e188829720923cac17b85a517263a2c9164673806610b222acafd165a13f422a8ad28863074421884628ce315843dd8be7067a34d2336c82708c100b624e802c8ccf0e5c201842713ae0ca461a83dd216a3b1435682a08c8b2c946ff8aca8c8742c4504461b8b7a4162309c387204117f65648af31a0e2c8a14ac6fd052a14bc33d45f785e6293471045f5884e42d22f9c387159917c6562838715dd17be069856c89ef16b427b45e78266154a084c39720b610bc2ec82a3051e042440788110bee3d3a09ccf8f027117860cb87671ea916fe55f8ad514362bb22d4c5e1070e2b4c2bac1d90aea1a522cacb6115b516363c587111b72211a2c3c46700b1160610483468047187c011834a8af73b744b745679f1a0c3200cc6850b5a27744ed89e506a230bc4b28c29132e00642e7863305c6365c23589c08a931bac40d89db185227746c88f1d1f221ddc351451f87a6081c085433f96461fc413e425b9966096c54b8c2f0dda3c7419f42bd8b7a0af4179867e867f1dac4b783190c0e174c19f91f28a2716c42d789e3174a277465984f30f7a25043b58bd307a512ee70b8b3c857b388408882330be2180212dcdb30975064647b825b067900ae3d4883d17f6064437e87810efe0af45da807a805300ac013802921ae2882286c5ad13010b2e2de82ca89e336cc54b8b590ed613ca26ec3190c0e249c38b44c1841e16b4376881d1e0a277418b8319196630bc54b8717094a181a10dc7c50b5a20744ee89e3196630bc4da896f1e3a2e9454b84a509820c646e2821b11f23d0c5dc44c1894a112c25dca9709e512962d68c8288fb1e2c5f387150e2605bc3d5447781be295223acb270dda2c920b2c1650cea1942238c68d0ace18ca0f0c1a703c111662de865d0bf107a60f4823a88af32cc617896f124e2f4a22ac5ad005d114e1078faa88a319d400a444f82ba1942225c5ad1e8911260d38690825f0254097418b83163712035c31700d5105e10489e683e307c436343c38e06149c3bf40438a52010c0b3c16702ca36b20f1c1e30bcd0eae432881d15f60e1c56843a583b2186c05142f1884e076478a861b14a6028c1878a93243d0b061078baa84fb1a14721402d959a0f641c3802c84cf18142dc901d096e1d3c0548cf3204e0b0403d83a504ce2162067c75b001a016412c8283019e26a212cd05700b105ae40483c30c69049e1e685ad0eb6003421a8903126e26e44c484dd0edd033e4da8c6c818b26041fd40338f8a1d6c00686f3086a085c1d6803307f6049c32c866d0ce234e42fa83cd061e16b44c0832f20460ab4067827d136e24dc18a80c4824f05ac12c8be7082e075c09383b51b8609ac184905b0bc9049e18a812684b325c470183b504870c54156416b980a0fec19787c50eb60034379816b17920f342548e911366266c32e8bbd1b36090a0b5c32f0eb600343798dd5091a12a42dc905e806705ac3ad800d042e0eb40198d3517cd00ce022843912e2211c7018c0504b20ed41f482ad00660cba0b5c217008a014c21c85a70f8a21243ad800d0de610d432c866d1a7217d45428673079a0c3c3dd8ed90b5a301419784490dae05ac3f182cf05ee0bc4166820317a2266c6148bd5177a243423f90570eda31b462e831308e20eac85a82ac82d70cbc1e685ad0f8a1d6c00686f3086a15742c28501091a34fc4d98dd508ce05ac4cd8c2917aa2ef4943905718da0eac4eb82ac8893169c2309243002a182c7724217842e2e4c0ec8a8d108e3b2c3fa859f176d085e0ec8671042d04867e2875d02422202165c83d10820b2c2a98651176a1b2a219c52f0aa50b6600f809d0a3e0a8209fc00d085a0a740078e170de648c423f8cf50eda31b434582d908e204fa20ec013053a10dc197842d19a242da20cc657058e45d418787a703ca1192207c26f04e21d5402a440b80b62dc20b3c15f07ce2a2c0b343e78a621c0c3bf43038f32084438a41d3887a2d9c6e0401d8eaa1634278807b03a6007214ac295234e209c322830286170c2c1ff82950ef50f56297867b05fa0f121e8c77f1bbe14a403d43c99cbe15821a0c8511bba1afa182c31107922f9a0c6c2090ad1050e6598c7506810076309805107a20f540a18015003a063418243d5821e0f463098e54839b07346f9810f05961b2c0de43c9882e190a1e3c5210aa50f161638095076714bc32f8552870b26f407b883a86f30ffc20089bc864b14a42a9401d984a007217dc333070a04e2176c82707c10a36383896a84b30e0c4b883b4848716ac2d68552840b17f41bf85ff0486170a0d9c4c5099217e430583fa83431a6c03f86031fce178c8068cf7125e16fa097c1670ca1049e81182ac80eb01e403a8678819f0f3450089ff12fa24dc7ae85d106260ed406984190365032e26b8cf700e217a41148e76801b003409380cb079a033c3369131094a0c3c0978f15034206c603f866f0cd625ec3368d530c0617ec0a590871ffd068600680cb079a033c89881270f16167c7e481598b0a052e335866f0cda354c3b1412f81960f3400680cf0cda129403f83fb0cde19ac4bd83b5085a10543c99131061e0a9c32984350f16107c219842710f20a741568eff001e000c1f783150e9226a40a586f30d5210e439c90571746) (ReplayFast.packedGroup 6 0x32e47ab802902122bbc57585ad1e0a2f74089c31d0021042640e89dd19663d5c65c86ed041e130438b871516021e3c18a81c71f8241142be409f805a04e440e89dd13c632cc6178cb912a23d5c014809f15de2bb42d68db3093a012487984770ba5027e40e89dd19663d5c4f18c8d19721bb410784c1013e1c5c58881c709360a12073cac5157e1304565409f903a27746598f5713c6323465c86ed105e1304107871716221c543578f270936124416982ff004201ac484402b9906096a00dc01b06420e3c015819111ee2f6c20d85590ca900ae20992131e52271a00dcbc9005610dc00d86710a0a0a7434283b50f663b6c1568315013e01ce216800f0de6049a015c01b0f663b6c0168505005601cc056c13b15f901ce015801b1792141404f87b31db619c40168072805700ac579409f805a2fec7b1809f172501ce17d80ad16a2044c0398b2c815b316c7708e5e8057006c338802d015a2f2437e8371005604243eb86470bf902b600d8b3d179202b2067c6f3259e20742da85b313c6276c5d28c2920ae1ce45d182a50e4e225c1258a50815b1ecc76d826d005a0bec3388b2300e716b4967401b805a02b42828073019e100c21389d7065217d47d4867117923b1409c90c308c20c3c1508ed5182a006c31e8e030f1620744ee89db1966039c57e81ef15e5039e07381ef169621c457441ef90d213dc19f40e7967621c456f40cf8a0a02b401681ef0ce201cc28280ad005a0bec0678b4b14922d445748b0f02261bb4260820f165a16e440e89dd13c632cc65c8873191a1c547ab86050c121e3c58f8ad30ece3c9c7bb86ae819f02b4016867100e614140738b05000a033c59d8073167a02b40168adf04da2c1417d881d0b721bb41078a3513ba278c6598cb910e6323438a8f571c2a1814304878f07da2c5456482858afe0124485906e81cf00b417d882f10d2316c3428b07144a2b5c584925f10321bb472189dd13b6284c3e687cb0ebe32e44b28c290f1e319401084e51012067c31d407380e62f2428280ad005a19c407381ef95fa2bcc09dcaeb10d20012073c2fb01ce2d2c5748b0f02262cb42d6881d13ba30bc65c8cdf2022378425290131ede181a073c75b01ce2c14067800481cf21a462d82dd1601033e17d886916762b7c591820f103a27746178cb91a2e337c7b78b591ada181c2e740ad86ca0ed419784cf050a10dc3388685015a0ab44eb8fa9179205141d683cd01ce3e4a056c68506ca00340168439062a10b40078871133630a45ea8bbd121a215c9438c5d0b6a16cc21180ce808b07bc3bb888c805b0c4428284e7005a1ecc3a4813b1e56011405684e1059502b63d989d10aa2291a022c74902761ecc14b8ec2805b2f242828045060a13840168b4b163e2cb47d481130ac200e62d688b8805b011418280ad005a00e41a982d107922c8a168c02d008a0c142708353015a00e47d485611cbe0b421a9c0ad008a1384006842d079a0cbc18283fb095226cc4d18c3d17321582056c0450a0a0d94056839506a62bf45a58b1f165a2e642d686eb1c8230bc4ee881d066e22e21a9c02d008a0e5405683650eb60ebc182831106a62c8c43486851cbe47ec3e1841f051e11741e18b92872b0c142b043539f520cf4168c2d116750cf643482dd8486205a168c5ad15e62c541368b050dd615c480f890306860d4a121c869003101160168505008a02b4165878b17ce05bc121829d15fa2d2c5968ad3070e207444e89dc848714140168045015a0b2c3dd83110eaa32145c98243067a2102165c3110eaa32145c982d12092211c76c82f71cdd090e02280ad06221d546428b93005a141412182cb1f1600b418885ad072e199c2328d1d037e107c16e88690d0a332463242dd95e609b45438ac8848701140568f8b005a0ed41e683ad0556199c12140ad86221d5464282dc808b1414022829d15fa2cb427e84f915a5011601683f9015a01142de83970cce356433f85fb0bf204cc2a9837b0cd236f20d6c32f076a0fec1e684a9001a10b41d689b301c2268c61e8fde808b02b40168505035a199c02282cb96461fc472f41ad9f160cbc1da83fb079a00341ca83ac815b1e8c056856082131e8c3ec92a91cce37f2056c3650f4600b41888397035a2e4c2018045164621a43428e5f23f61f0c20f83c3051d01160228af310562bd2022c5ad0c8a20ac5828b15174e15c2016c045179200b2022c1d9060a0ebc3078eb71a9248b2016c0450a0a289c0168f8b015a2bf45a58b2d09fa2b4c22a802f070e038440e86590b6227746598cb908fa145c42340ad997e0a72016c109005a1964165402d82120e5c0228a270ce63e2c02a8311005a2bbc5b08b25164e17c4580881d062a27744f1857b196632e45d285ab08fe371426282330bf209bc3be82030e2e16345e8402d86220e5c33980450d6a02b41cb83130cea16b402286731f160154188802d0be6101418a8af515da127434989a9185e173a349c5ad1b8a08cc137867b8406390233ac403057100b62d683970ce63e2c40e89dd13c6276c6598ba5110a00b45a28af51b8a03f4119855b160d00b6339881d13c62e944ee8cb30b5a0114188802d0cea20744ed85ad01fa086a016caf7005a2c62056c5ad1f1625bc486894d135227744cd8979103a22142f980ad1596478c57a40ad848e02b433acaed17a6))) (q (q (ReplayFast.packedGroup 6 0x36da030c01b076a1054140801b082a0ed4030828587ee038c66c40618036182c2d384d90dd6105421a82850b5a16c42d7865d07721b941d681bf00c203842b9857d111a250c3838f1d116e26a409483d3009d0a1600d84d90dd6105421a896f121a22dc4d489ff1336243c67a81271b6e15cc44686a32156027c1d680e11bce04a4107804e8103006c19783b50dd6105440483170632027c1d680e10102078c30387ab0f320fd41a78c2d0909078e1fb81e30ba10a063cc83f50422229a136ccd70795020604085d284b70fdc140422d8dd624344bc890f2026266c242822d10621602116c6eb0c0e18520f1c98312fa313c4f9834f0e2220e2093c7d120a502066c0897f0f162e6c2438717041e10e2023ccb3185e31d478e896f1a9a3bb426e403d808e2bbc5928edd007a02045968da103c6006c5958013164a207454089dd15b6000c09341e395de0bec6ce85f08103006c595886515de205c4ee8003160202040b3cb6105f5020600d86b5145a2bbc5958b1110ca205c4ee80031602466c59389e3174a276c614911719ea31d46a6895118fa41b42bf8901051202042d588a1175e1c0c059804b173a1652040c81713c625444ee8f9119be0c64025c06709e625b437d85930922131c271403d808e2c9476e8aef007a012c596801b165636840098b251502020456d410b8f160fa405fc16719c1012e00d8b2b10ca1364516881713ba31d4001919b18fa35345808b27017e16ac836860b11422ebc38180b3022e012c2d98190817f006c5958865102e276c61489e3174a33d44ee919b164e000c580860b017e16f422c8191175e424a05fc01b1656219440b89e3174a276c6148a2d13ba31d46a689651dda227c34791fb033e18d201ecaef007a17c2025c06709e624fc37d84a1082d011e282801b008e012c51c8b491696219405f810b159606940f7410b80362d244328b17102e27744f18ba5197231dc073810b1bfd057e0af8d0f02cd042e00d80e1070e2d244328a3910123d946f383f509e61dac0ef8dc511c22672073c49909f102fe023804b1696006c5a48865147202fc08d81a501cd02fe00d8b49102e277463a8c2f18ee28e4565838701c23fac05f82c7133a23f42eb82a70eb61dc205fc65d24b1012e02380bf00961bac0858865163e13f40f189dd0b5220720f1ccb3185e115c6db8d8917a616bc3cc82090c3e175a085c047017e012c40b86eb13ba278c6598951110a072c63a8eed185e32cc0038f1d19be121417d8387119a004c1778ac28097006c5228b57163a3cd4375810b009620741d5838105f6076478c86948097006c3758a4513ba278c659845712a236ec2d685b10b5e083c104865d0df6222c27c8ad1009647e42c584ec8217205c08589dd13c608241088cb3185e115c4a888cd00c60f2a05fc09f017d039e32e861a807b0e0417d8a67007a28a424340bf808e182c2d380bf15a60e1c070881d13ba27946178cad1fd619740c886e5020a06fc09140bf8c1602fc43285a701ce0e0409c84871d7a1e2c3e186eb028627fc5e18851083e1a0416286dc81cf21945eb89dd196622140f140bf8036182c568838701ce02fc6ff421b8c16169c92c86e70986416a073c01b103a278c5d286eb148a0aa45a784c501ce086c22c421780360e1c40e89e3174a277478e8cb9185e1bac0708a4516ca43f42e98319092e01ac39389bf11d2250c6ec8cd3010607a45408df1056a1e7a0f1c81713ba3c7437581cb902e277463a8d4d196631dc6db84f30ed63e4418c8607063e279a023c01b15f6288457e8865008e205c4ee81cb023600240f741cb80362bb43628afb10ca205c4f18ba51fde2bd4085822d00362bb457d8865093a38243c582030396029409c41cb80362bec4328aed102e276c61489e3174a445c24e8e090f2e1e2c15982030396029618883970862103c6d68241014a1ffa0e5c01b157e2bec4328aed102e279465689db1852278c4a889dd185e127451086b515aa16fc10381b7187222544b3865d0b7a193c8558d68838f121c1888ebd0f16343c3e18dad039602d2023c09f008d06960e38816808f182c57e822d008e02fe2d585ad08b206442688216808f006c57e8abf045a182c2d386c515ea2bec05f82470eaa011c1c083111d7a10c46d6404790ca3e4440b89e3174a276c6148cf5222e279465689dd18fa32cc74c81e3091a142427f8047098a334c5378a1d034a32848fd41e393ce451c15981e2845b006c57d8865045a205a05fc01b157e1b1457d88651f22205c4f18ba513b630a467a89e5195a2bd44ee8c7d1966288409c8ad51d323de4279889f128242ac28f8e69061a02fc303421798aa045a0f7c65d0b7a319a0e3c00913b9064632e85bd0bf504ee00d8b2b00262c9423a8a1315b61734093cb6116010426200866c805b006c5ab8b4b15d20b045a8401b8036301400d8c231792006c513802c80670794230402d805a0424019829c821332fc00d4033885a00cc00d402d805a19c2073c6ed103a27746598cb91e3a13c47ae402d805a085c00d409f8732073a016c01b005a04e404f8ae115c62b6c37685ad16ca408c6e7409f805a04e400d9023013e2d145938af716122b341078315103a2ea46f3409f805a04e4073801b2046027c57a8d071649027e016813900361ad404f84d9103a27744ed8cb3185e) (ReplayFast.packedGroup 6 0x105447e89f313ea27b44d589b9185204fa011c019079a0cbc01183fb03c6009400c83cd00460fec1da832f0036105424084371af21e64375829d17ea10d409d8039050a22e403084f3075a1dac7d48209192a0ab201cc19100720eb209dc01b09020a7421c8a4f147a0ab4085cfa90759008e00c83cd004a008a05fcfa9149e0ab2011c50500460ed2030c01b082a046c0708cd907d20fbc1568427009b2a64670404780360e5c1888755082a0ed41978809062a0c5c18c82ad008e362c2e78c83075a181c02882a71d0d011e4bc897d14e227cc014c8fd106e042c4194023803610d420a832f086e136414e8481005210e41cb86eb09c20eb40708039050a33646a7802307de16ac022c2ad1142109c381828e8073006c1cb86eb082a202418a83170632011c1568993135227fc2138e3d1b3e049c2c3828e80531bac5c5820f17ea00a414286410afa15cc4778993135227fc447890712d2285471e906f03e61a8c0e1804c8053202418b831900c2181c70340238036120420a832f001a10b4267841d04d237dc2d887aa8033006c012801916462bbc595886b102e27740018b0102ce006c00c8aef16562c940128b2310d604ec6d08b2d00362cac4358aef102e277463a8d4d1dda28b421e8003160227944cb89db1852278c6468b6115b6166c0ff83510ea1006600d80250032008c5a4856315ea0e1c565881713ba000c7d48b068047009400c81cb004600a4282801b070e120440b8c7713ba278c6598c2f00062544442822f20f6233457f8fa9158500ae5648fa9160900a600d8019004a072c0118b1d1e6a1bac01480e300720e7a014c01b0dd62c741c38ad11e6a2914240881713ba32cc6dd8fa904120cdc58680451de1008e00d850515f628845798afd15da120424e881713ba278c4ed89e506a230bc63a8de1174a30a44cb85d7106e1e641164019803600940118b490ac62cec57a881b11da27745838c7511fa20dc419875b1b420fa43c58b4b003202fa011c505003600940e582530902206c4ee89e313b632cc65c8ba5185200ac24e802900462d5c5a086eb024e115c40482168047206c4ee8c2f197231d46a68023196600a41364023900e008a129c01b0a0a2bec5108af315fa2bb424090bb1dce12744ee89e313b627941a887991c5630bc5d28c29132e175c116ce3d02f6227a0e5c01b004a094c0e58b2315de2cac43582fb16c2402c58041cb84a6072c57a82fb070e138456541cb8a0a006c012848104a608b417d838704b6072c2708ad28397094c012822d05f60e1c140822f09c2286440b86eb13ba278c4ed835118ee072c7c88cb3185e31d45d28c2904121d2c6a691171b221d92117c339066a330c117428189c22b2212dc01b09c22b42116c01b0a0a2bec5798481102e27741168be884a7006c1298b2b004a2c8c4358b2515de136409d8da1165a006c5958aef10d6206c4ee8c751dda10f45168d4d0ae6241c2be888f00062c044f2899713b630a44f18ba5191a2d8456d859b03fe41bc0268d91113e1a2c436425380360094129825b14722d242b18b3b11da42ec58389dd13ca31d46e38997106e23f441983e907ea1d6c6d0878b11c215045a58975017d096e012825309b200ae282801b0902206c4ee8c2f18ea32e40158d4d04b63004011826d9036277478e81ca84b7206c4ee88071012011a015c01b0902206c4ed8c2913c62e945228b571682049c015821786a21522015c01b16ae12045a0881b13b630a46c88809062a00ac586875b1f52085c5684023900a1bc43778f45004500ae00d8809100e206c4ee8cb9185e32cc014804700562d3a129c01b0a0a2bec57984811dce42ec116c01b15f6141457e89e5132e276c6148e3d13ba31d441b89e3174a30bc57a87990f1a0d445108127113e193c83180a0835b076483a8f190d2a29aa0c8c3151f520ab2040c3111d7a0e5c218840f007b090411f8ab320b6170c8194025803600f419786eb079a0ed401283fb095202040c883811de216ac2d6865d18ce0eb41c18439035a0c442188c551b5a08b43d387a5078a21e474d422d8cba1ffc1f381170739078e1cf8da10b5a00344c0419180361bac20a8435117206440f18209045a0844140422d87ee30c20f1cf3f17a5064645c85ad0cba16ac0708c670759020637583cd0102038e4048337067230ea040c6eb079a202418a82ad01022a0c6e58c3b08721e2c0068203084e3f840524081879a034c0708abb07590096282803d079a0ed4197829d004a0e0404080e30b5616b4305820d08b2064426884d3022e0054217871881c7006c37583b5082a24344cd830301c504a621382ac81c70f34375890d12f23d144cd896f135223bc26c83b50ba21bac21a80e301c2036c1a185730e2e2234483891d0c0e01341c69287046e0bfc1294081879a202419b8339062a0ab418985d112fe2e6c5e8878b090e109c2ea8438804b00f401283cc80c30c5c40480631dda038c0f1826c804b006c14e83b5065e10540408061025200943cc83f504220d1c6168bd08253006c30585a7082a0fdc071825b069216b4489865d13e649643728839058e1e2c006830f03c9009600d860b0b4e13643758415086a08b42d6865d07721b941d681bf01c20a0478e825f116e26a448a8129173636dc2b9802512860f4a140c5b10ed6181c27985d7186e)) (q (ReplayFast.packedGroup 6 0x543e19261006f171c2468f9916c5008600d8b570016120440c89e30dd632344ee8965197232cc5a08afb148a00642e58ae7129e18ac22684bf1cd61e2c2a180210b7203fc01b815f243e19840214037803629142a1802110121a14319846b00c62052005c505006e00640ca800b0ca600e40f9400b82f22bf40ca80370016006464c8a490dd632cc65c8003161e08b456985b90c06059c1318b1f23c637044f189db12a2029418181a2814b2b4c05283bc83471bac35a857d0346337c4b7831900d6012c24884c70a2223520d1c80904bd05e60ca8037001600645eb89dd038e32cc442817903e505a61cb887902d211720bcc6eb10ca2f5c4ee8cb318ea05ec4ed8c2913c62e9467a89e5195a0c4413681791dda227c2dc819321561a3c6d68855083e068c1408263050b1ffc29a85a50536456464f42818c063f845608123072e08dc069828f08f617a20bcc26d17ae276c61488650dd6278c5d28cf513ca32b44ee8aeb045a16e455f826302f20a0444f417b8f3220d4158871482f3180c71583e902f605e405b8123020a17ea140c311032636b4047853484db2f5c4ed8c2913c62e944ee886504d20fcc715426998ea219469086eb19ea31f444f87531419098e3018d0f0cde075c20080b70dc1097e412820910e5029610180a4832b00642dc819504a7194c32e8217201e179a0cac019001606544328b5115fa004c7c5803704a627748f186c915a5094e3018a491966000c5e88b0f040608b4569825301022c7a129ccb317a2082454b8c751b82094c19d883884a732e44e78ee90b21054630183290bb20542117c5a71d7a24441d0422d94fa0e948ac4195856e002e00d803700322bec5ab819500162e944f1822c801700640b381f30dd6002c129808283e716e4329865d0bce085a005c01b00322bec117800b14023294116400b803600640b38b1d0dd63fbc3ad8afb04be091c876823303e6002a12fccb300321f0c1298cd30466096e00c816706220e5c3648237081e04cc10189d51c1e2f42005c69d010e23ac005823a84a7131411bc6031cb21b6c82d4087803632e465986eb148a18c434e89c300d625bc8a488250412021c5e84195934e006c5a78b5724c22bec01b80190552131410b8237032a2804652881c846f180c1678150832b0654117c9dd003608b68f186c915a1085e3018458832b006c4da90ed046607cc0ca8c5d054a1e2c2438b1c83e7006c3478857083e108c58683291aa1065600d8cb3152e32e43758a450c621a743518949032a2c74263806b12de209412f8bdf21ea1e3c0bd8572832b13642438dd91c1906463d28e9a82cf086c8b384868073185c75e92a71b5900de00c8167032200e40f98c9910ca2ba41078cb31972259400188711ef2306c587878b10621e5c0ca83471be2202418b8319006e1be41de868115a60ee453582f083e700e40c881670032085c40c89dd19662ba4438878b00062c3c2dc860303e506562dd8653032a05941838044842f059c01c8191003220644ee8cb3110a276c61489e3174a1bac67a82171b5a078c1838ee30089085e63a8d4d03263bb444f40459b5a1fe43fd859f008906562dd865302ca403c131865f0986005201cc16715fa21945eb8ad513ba32cc7bc8c7d0322006430185b9041a36b456a8a210d6a172c0f1830714d62bb44999075157e00e40b78d0f1d2601ea0c8c16703220654432802c832b004c7c58819142627748cd8ae28323004c57e8af715aa3e544328bd70eea390c0ca89dd13b608e411b8cb318ea26d4614914713c220d45e08853077615a20b3c01b00322bec4a781670322085c64c41cb843644c433587a7061e072c0f288a31b59085e00d86030b722c345738cb310e21e2c0f9c20d1b5a06a40e585db060e38420c8c01b0eb62b9c0c88c9883c7086c8b381cb8b4e3b4c10d4191803629146598cb910e2306c7b78e150a860fb443e416780362d5c4a78afb003249840b38b0d0c0606444d489ff055243b42628fa90466396482d830106120be417582e08323006c0b38b0d169e2b9c52285cb196632e4438878f00423ea456880ff13c6379207fc01b169e21c43c78c1b148a32345d282a908d203fc40a416780362d3c5738a4519320c543758cb319723d744388c1b1eae38541a5846d0f1e0fb405d857d11961c1a031c01b161a291407f80630041054682d8e588277006c4ce8b4881ff006c522806b12123ea456880491e4e0abc83740e993ca265c4ed8c2913ba31d4419878b0681038e07f8014816f32d482d406380c6150c29e871721ae201437886ef02a218e446280b70e0d02fe0eb8108808f1a144a24039809200e2022c309002900e64f28cad13b630a42b9857d119e22ac7fa80e8804b0fd41088f12804729944ee40198a0a006c0118019082a0f340128437076a0cbc21a829d09021bac01c83fb095235e40718ef10f321e5c2d885af0276091c02283ad071a3ea448e82ad088611044f940458dd60e6c0708fdf12f225fc6178c2917aa2e6c4c9812717a6367c10480588073006c00c802509020a740118437079a0ed401c84e1017d00e626c832f0dd60a741c083b5075a0e0c21c8311008e0aac6a785bd0072011400d85af0b620eb43758415086a000c0f58993135227fc10182091b3e38f4207877700b208cc4a187d100c313343a140398036) (ReplayFast.packedGroup 6 0x10f47768572811f04ec00189ff011e2152044c3291912176463940758112070c0f8402580160cbc01280188037006c03a4281803618b212fc01b0cf1091600d86a48477006c52c422d8036252a10bc01b0551082600d855e80d3006c03441f3803612f20f4c01b1e69076e00d8dba8383006c6e441a3803612fa0cfc01b24c1065600d85de8323006c240418d803618a20c5c01b23cd05f600d843e82db006c0b6417980363f2a0b9c01b1489051e00d8b4e8277006c20a410d80362bea085c01b15a103fe00d8b2a81d3006c5a040dd80362d5a060c01b163902ee00d87c0814b006c5a4406780362b9a02cc01b1619009600d8481053a10dc1da84150dd60094006842d001e208402c8da913e627d44f68489135626e46148b970e2a2f046368127031a214202cc6eb062a000c1f78e89135227fc4538cf51b8a049c77582091439009600d829d0dd616e42408437076a10542e5875b014a0edc01b868500ce2fa441989fb13fe27cc4f689f90f9e1f4442a8489004a1c54389820900b2030405d40598036105441989ed126a14ec24a8b5d0c6e16d40cf8058817710d42be882514e1019e00d8437053a1a141db875b0dd6120420a8435017627cc4f689f9135630a467a812710aa019c060c4e5003610541fb81c1028e05f406e810a80cf1a146148855126a1e5c3cc806701662584351819f01fe29c205dc01b082a1e2c240883707d2109c1948fa919c213bc1ef8ec505361a5c122837f182a045c6d686a7002900de2dc8036814b006c37583b5082a10d4156831500060fbc4d489ff19ea049c775869d01161a8c4558901014a02ec41a84ad114e27cc4f690a1126e24845bf817309e902ee1f783150f3202cc77689ed19b21adc49081731261029600d8415076a0ab41f78435014a02cc41a84ad114e27cc06a821109121932059c79906cd02961f7831501ba3362010c01b1692158c419400b8a0a006c0058b49169600840098046811f107c149404790ca2672010c01b0042002c5a48b4b15ea00645eb89dd00062c1c13186030b7208346d681a90396098c30185b9041a176c022808f060d010e00c80398ca6180c10b865d0dc21b7424f900f03ae167c67b84d71cee17b2010c00b00422cea016c68501d1008600d800b16922d2c4328af514722f5c4ee89db13ca31d461489971dda008441991f1030e23842a089748043006c0058b4b16922f5c57a89dd00062c1c00c85b9006e006c5a48b4b10ca004c09d400b8a0a006c0058481003200840238039005900de0af8043243d00b6052881913ba31d47768003161e1bac659817b110a278c5d28c8d0b7200b405980bb15d2109c19480371aa22d4411987c90ee902ee375820f142902ce00d86eb103227746598c7502f63bb4052857f120215f4279800301663c5c41940b38dd620644ee896f0b7222ac58789db197232cc2e5875b051202cc5748037884e322408c8dad006d02963cb899c805b109c189881913ba32cc44289e3174a3234375857d0afe15cc03589c908ce0a4c574802d041e2854233881913c62e9405286a30996358c66a82330f860dfc6ab8116814b1d6c0c980891b5a1f4c6ab84df022e440a01cc81913ba000c3758cb318ea05ec44289e5132e276c61489e3174a259465c800b0032172c63e8cf5222e0294776810d0afa15fc03385c509e61a2c85588ab11d62fdc48089611c86215470b82890f86107c0cf80bb0166030407f8783007208ec0098d63228e11cc26d84cc81ff16cc28c8636807316e440c89db1852215420f85cb0f06057c021823b22b2358c1f08473101e00e446d40c19612030456b40b39012165c05984f481830e5c14784670a3218dc00d831103220f9a05dc019001620644ee8cb3110a1bac63a817b000631f44ed8c2913c62e9467a9117014a3bb4086868b215615f447589e5132e25bc0358a710176091c0f48d63098e07c205dc313003216e442a841f110a02ec060815f03b6010e33087a5008503060098a1314d902ee2be806b062637447a4911510da2b02052c81913c62e944ed8c29222e277463e80030dd632cc63a817b1972466c5828b3d0b720294836896f021a15fc2798193120236b4144802b084e02cc56f8037872e023c1478037002902ce1078b9d18363be423686fa814b20644ee86eb196631d40bd89db1852278c5d28c8d20da000c58284270626445c63e810d0afa15fc0c9806b121636b423382ff1aae045c644837f08a62b7a023c01b0042002c240881913ba32cc63a8885194a2bf457980a520c62bac47e883707d2011c0af8ce0814f1a041bd406582be0f8403288270cfe14bc1bd40a580362bcc57e86eb090220644ee8cb318ea05ec4ed8c2913c62e940868eeb18fa21dc71540878d020dec294921e8073390c67c87c3016614c43c4837b053619fa010c01b0016120400c8afb16ae008401c801b072e156c64b82330eea029c930403980362c3400d881913b630a437589e3174a33d40938b411dd6022c480861113ba32cc65c85b9007220248a4824713ca32b44da89230b96018c3ad80870f061c8c14384c508e622042db8ad10176030c060872902460f3c1f481bf083e1a5a043c5b3010d018e00d8cf50d3a23ac3188961169e49840c3818a8073006c40c89dd19661bac7ae8b0d072e109c1478c350ab6325c11981190eea)))) (q (q (q (ReplayFast.packedGroup 6 0x32544f989f519b227fc10189b901b63bac6c886b9085a003c379818722363ecc12e40078322001c06e8b4315fa23b485d805d161d029e3ad88e10a82150c35f85cf0d0216ac2d6801c810f03fc0018b0080571bf43d08427005500d621389db18521d6c37e87a1048600ae071815f0f86487c1ed88510a5202540534007832230440c8800700662d8404380f9167a08d451a80e915e612ec5e181a7103627744f28c75195a3bb401a905d0b8a234c0e483b71f5232240158ba725a103e6077800a81c7057c1ed87810efe0f441f3829b0a5e100407140ef8f420c2c37e84270112013414980f51a1a0b648ac40878622002c3a4881b13b630a402e8087028e061c88d841f011716f46448089009a0a4c2a591590a561354257848a810f27944cb89db18521d6c3d082430b7a057c043834080bb277463a883707d201362138fa9009900760af837b0a6214bc19882ec800f06440038af301d2401c58240078322001c00e8a21021a2bac57b90bb1dce27744ed8ca5049a06243c98c7518521a24831804f8ea6446a00ec2470322007480381470de6072c40d401d832201645128b0921760d444f189db00ba2e9461486890049001e188800b0e9200cc0c887090eb61bf43d0800714422bbc0868aeb21763b9c01689dd13b627941a88c2f18ea248c614899720c620dc6c88b7d07d20fc430888e1118e150c87d85cf037e20242d8869702a6107c43c83cf04f63432003c00b0f421bf43ad83110e921c2400e900701fe206c4ee89db13ca090c65c8c29195a16f46c88eeb16fa022c308869d11ca22d44478007036a1f5c3ec8dad0cfe04646c18600800f091c26c804f062a091c270810b153e184c6f383eb020e001c10a401d80161e8437e875b0e922c0402c90bb19d61cc413f824313ba12341128c2f0bae44ac070927d0a5e14a456083af003900ce019819100160ed40778005053a0ab421b83b5086a04ec0aa842d001a003c3798101140227fc4d58c75136a48c482e80f9084a1dba080c2ad086e04ec4fd85b90016446c20f812e81df0a740c8804101dd03e67768957020103be21b82ad0276000c4ff8eeb1b220fbc13285cb016210b400686f31c2e061c88d8e3b083e10844f98fd50c62244c49b82930e52119c46c40b18b721d2437e87a119d609fc1d884b9011e189434086850cca113a036cb3d07ae2b7a019c191006600140368afd15e6056c575406d832200cc00580b101ba2ba40c6806d10322c7c4ee89e313ca31d45d28cad132e3bb407c8b51054a2e8c5248b4301ba06447d48ad30092226441940b1832200cc00280b1034603a440d89e313b62e946148d9101de060e012814681df03bc01b40b1801602c40aa8183167a2b7c40c81b993c6276c5d28c2907ad060e00580b102b716e40058427103602a4097c12f02b62282054c9db185202a2097cfa9084e0ca42dc88a1125e0aec37f854b025e0b7c01f8ecf0cfd055600580f98b72060a077c00b18221a143d086fd18ca214467c841f0f86377c02d822b00e23a9c198840107c101b62dc84b70e8e18142b580ef02aa298c0368623101e134c0dc83e481632c1456b881913c62e944ed8c2907ae2c243d086fd0b7202c407c873500e203cc20440f99032276c61489e3191a080c0ff80f9102624b429880f281f3276c61488b1007502c63d086fd0b7202c2054cc650d0a03e2019c03315fa06442dc8af3021a2884005874900822bac40b89dd13b631d461490631b223bac5be86a30152078657b86fd0f4202c61d88578815306240ce857280bf16e425b80b10c0a02a42b5805f0c46134c43c40338066037400581910b7203a41888749072e010402c81e1096212dc149825100aa107c43c871f04ee00ec2e0872d06ea18041ce8ea883c31d241238ceb01de051c08586f31b1e072e4ee89e313b626d45d28c291dd62df403140ef8b7218240778a631add040682e84f28067002c020803280bf1d242f48a6319e6421c6bd872e80830ca421383970e9216e47d4828f186a0f7402f83b11dde33cc20086971d8a0f8a019c3110e92064440c89dd13c6276c0018ba518522c145878d91004a2c2437e87a119d609fc1d884b919d2040431280f1008236b40da4025a236385c0f08dc48017002c65f80248017002c14e8025076a0cbc09d801900660034216800f039610e41079239133626945ea8bbd189e371423f8c6d17b208cc262827b055a109c2dc86031fe2396482d830105f2078a0e5c00b053a00cc216800d004a00640e582ad02a30544213808909aa0a4a0f1c3e30b1e3f9a0e5c019004a180c005832f0dd60ed409d800307de26a40e5822f091a11e44d941cb801604ec1da8003135211fc2628dc5046600940b4c0190c060c44364839700aa3964207905b0d3610bc38c8169046100ce0058025076a0064144860303c60ab413181cb060e01140e8869f085600cc37041e38c0616e421c832f02760c541f78e890f1608346d6804503c60c1a144c311004a0064301828904c60a5c41382851b5a1fbc01986de852f02743eb85348513002c156800b02760ed400189a90032009430185b906220cbc37586c9046e0e5c10684c51b5a1cfc119840f04b6080c42189a4850f109c6f64033a2620c3c1ff803283e304ec216919b13fe26a4301847f1c2e13143408e58804b141401241c39a9a) (ReplayFast.packedGroup 6 0xe140368c690dce087c14587eb0f0a03345eb403f800a002c01cc60b0b4e3c8436e81d720b633cc01ac30906d500ce02e80dc805700e4015829d076a00cc002800b01c6003c01a843901c6003421683cd0cba16f404380f907f60eb4070804901b622dc4d481251b8a0414119803e81b703843798c2f197226d4636876d04f6142c2a9865b058e174467982011012036a084c6f317d226a44ff8fef004900ae0198039000a002c0158afd01c600d457480e316a2292459686b5010e03e458f8ad3103a038402489dd13c6279465c8951174a32b42498ba3054a420c092819710be1a8c34e84c70eee01ac4e7402b80660014005802b021a219440d89e313b62e94614810d076e038c57b803507ae2b52073c0ff15b62c9c0dc8bd681c71bf43d0815f07aa209c07183db1b5a02540b28657052a0b1a015c033076e00e400286b5001619742de80870056015c07c803501ce051c08580670182478c02489e313ca2e94656847f1d1a184a073c865103627744f189db13ca31d465c8ba5185232b47768001020e04241a483f5024621941eb8b19159a039c8418573119e3fd2091cae30de633d4012410990ca20246bb4035874e1d2401a91590cb633cc1d440f98cba07648fc860f0dc216942cf82c722b2209c2a240578b7a19740af921f0cae1942015c3b701fe2d844328adb17ae278c4ed8ba518520f5c0158b26806700cc57e8b0f053a111406e403380720014019805681b31d2418884310039015e1da82ad079a015c00685bd0cba04ec1f7831518ce0eb40708349122602f64f9883880af0f3402b85bd0cba002c1da82ad010e0fec09d8003116e0fbc18a84350e121d6c06c8c67075a03841a4890f122e244c4908c3d13e6116c0a28651058e175c41c82a7093223843ce81711376048c45780bc81b31e842de865d07f604ec00189a907de0c54210884b0846319c05c83ad0cb603841748bcf087220142d785b11fde096202bc5bd0cba0ed4156813b07de0c5463383ad01c23362019c0050d6a002c02b8087006604345758aed1f2a2bdc43286f3184e205c26489db18520362019c00b000a021c02b8039006605cc07f80c100b2067c0a386f3062a20744ee89e313b6279465c8f5d174a30a465685af0b621cec7f7823301f229ac03384eb20ea108c08588570336420a07cc0870cba1d2418880f903b2183c1d786e11cba0b1a07cc055021609cc06dc2031bcd0366721885316fa108c348403380160014043805710ca00cc40d80cd93ba278c4ed8003174a30a456b80a787ae2c22019c865000a002c18880a70f1633cc0eb80331035029e188800b0e920014860904905ee0bd47f080551f5d021e32e9259014e196c6794057800a00e400587a1014e015c086886517ae277463a8087019902e62de865d0766154c09985310c0204646f48116810f1e8405386fd0b7a02e440982c701e620dc18783e707d207943eb829080af002c00287a1014e16f432e80390d6a015c432817301fe030402c881d13ba278c4f28cb912a232b45ac808714d6019c7b790750216420c0248613020a065c30081c9098a233c46484990ae5021e3a480cc80af002c00287a1014e00e435a808701fe030402c881713b627946148cad16fa0364535806700ae230483a90ab2106042a06cc7a10e920c44860801d0f860744429841f1d29021e00580050f42029c3ad8709019a1d245eb8a6b13ba31d465c808700063bb46018aff01720b1c41982a711c2039c83a8ac081731d243d086fd0b7a19741d985530ca249f439a89e90f021f643f5817e814f197492c836b061e0b1a036c0af01b231a201cc0390009017657e8045888a2c3a01ac311074e456405c8cf303ae0e4c08440338b9a3b8405a4023872621e4231401d8f420112003c5ad1036008c6bb40058322002c0198007000a00741da829d079a10dc09d80db086e04ec15684350e1200d450089ff140a25f463a8dc7132e42dc41b83e907ea029a01ac2ad086e364401585ad0d0a29c442a82e313220a64272401d800e00cc0c8800b0e12007459680dd1686292457e8ae9031a42ec63b89dd13c627944ce8e2b185e32345d28997056a0fa45ff80a716a206744e78ba311ce15cc3b58757120e476200ec191000e0014019800b00ba007457980e9146a2c1440c89dd13c6276c5d28c2900da00ac2d68dff001100760c88033000e001402e800b1036278c4ed8ba5185200740d18d91030600d440d401d832200cc003800500ba206c4ed8c2913c62e944ee8c75185e329400587091dce33ec41b83e901f204bc56a824d07ae1a043428af70b7a0072097c9dd18ea20dc1f482b5185e33ec4f289970e123bb405389dd18ea3bb441b82b513b630a44f289971c7a30bc67d812f0bae3ea4083412f93b630a44f18ba50e12150c01288e0820f276c61489e3174a03841ec810187ae2af207cc1911036277463a88371dce0ad44ed8c2913ca265c71e8351185e33ec4f18ba5191a001456b8aeb07ae3bb4470854321f6173c2eb880501c20d1450a874480bb002c07f8b2316022b6c40c89e313b62e9461483d7164e276c61480a90055001e0198191000e0a741e684370276002c02e83b701de036e216800d001e1bcc85b8d0313ea27b44dc8c290ede364470b82db0d16139202ec43702760ed40058749055a110c18a83ef0006)) (q (ReplayFast.packedGroup 6 0x7400580050056001c01a8afd00722cb42d68dff1f522b4a01ccafd0b72180c02e83790cde44c40388cf3061e2d4403986f315a60afc8f186cf0db2278c7e48ba50f8600ce0198738803b001c015801d021a219451083b7000a002c01a8aed17ae277463a805b0856009c017803880b704340058005006a2bb45eb89dd18ea219451083b700fa026c01ccaef157e16b441b8833145e3a64422401d8072001c0158005003a10ac013802f00b6042c68380fe80b7002c0a683b70e12219440d89dd13c6279463a8951195a3bb4000806d01ce1d6c02d406d985e29947f5405b96222b6c5628e2b133a0fd447085430a823e1201fc5a50fde016c90f402f8d3e0744307810f23f21b840de85a5030a097a013c69f03a2180c05186e11ea6228a00ec039000e00ac00286b500161c240138173018200fc07f85ad103a27744f189e5185e32e45d28cad094a3ea402a810b01c200bc247801d00ce420c02484930c26065c0e4806d00d6234200ec749062200740a38dc504663eba01fc6b50b7208b41bc805d007e44c40a3830f00e6042c15f91e30d9e278c5d2847f006713140a540278072001c015800510ca01f404d88650016009c019809f8dfa36b404f87a10efe016c291921e813f36b400a8827061202fc67982848067219440d89dd185e0edc01981071fd5026e0ec837304c2430a013cb610b5a206c6bb89dd004e299203ec005001616e4301837900ba19bc8988cf3061e01cc15f86cf0db21ffc0ac81b080e7076479c90c308c2005482d8e9e80bb16e430183791466403483b8015104e0cc426b8309026a02fc8438204807f180c37e87a1016e00740388dad06d21b743fb8534806b011401a4039800a002c003802b006a011400240358e8e00e401a805d00a6073c01f882322b1017601c860b00fe1d1c2d385070b42134c12f8015061202fa01fc3b903b2430c82d40358072182c03f83a706223af412f81d71dca02fa019c3b716c2039a003c007055a0ed401a802b000a01140e8869f007e01cc30791f9021e075437085a506221a8412f4007806600d4015800500161c240038a21021a2bac432803f15de01145768a2f133a017471583f107e6238201fc5b90c060832003c035000a07440c9809b00561ad40058709000e0c5401f807d02e603fc2d680450182207480f89dd0dd21bdc379869f185e051c25287a100da042c307810f0dc217fc00d81330446135a036c81d13ca32b44ee8cb901c200bc6f3834909320ac42b9857f119e23940e49083042901160e885a7008900fe35a807d045a16e4106400780b2219401f8006808b1a7c2a3403f80b221940e8809b001601fc5eb869f0b72180c4ee86e118ea19bc898883719e60c3c1f48fe31a56032c2ff4035806a0ab4005800500560ed4022813b07de0c5414e806d00e607543a4803e80e70f34096813a80db0014005802b076a01141fd813b000627fc4d483ef062a0a7403680470e9210e4038842d001a003c3798ba3054a11fc3178839098e215c4f98423126e16d412c40718cde33cc89886fd1b5a3f242cf9291002901b630185b902760fbc18a8fe70bc6403451980d3097214cc1a4806d1226003405e404582760fbc18a829d0e8e01fc01fc01d085a003400780730de618ba01ac02b001600d4022810d00b2030418a803f01fe16b440e901f13ba1bd437b86f3185e32e40a385cf0ba21e846d684991d86187c7b78066807f002c002802b007e00d402280dd021a44c43378cf300b20c540608173008e1d24535806700e20fa404f819f019e051a04fc30f1b5a079404f8fc880e3180c2dc8059062a41d408591e313ba32e470a83490406034c03883570af1011e898830f0cde33cc1d888031dfe1b3426b814a808b00d401f802b000a002c384804514422bf45758aed10ca2674715805d0f160fc41f98af711c236b451785430a823b0c5778ad5226206dc7e48abf0d9a3f12022c045007e00ac002807d10ca002c003866f22622f5c7158cf3061e0fa40238dad03ca1ffc04fcddb08c1011e0fe80cc806b0014005807f0056011c57e8b0f165a16b406e83ef00fe2cb43a3801d16a21bcc34c80fd01c227b4569883907721e2c01a905a808f0014005802b008e043403f80ff0b5a37fc04f810a808f0014023800b15d628843a3801d15ee01764328bd7133a38ac4f189db07e62e946148b7d1185011e0058747003a2f5c43289dd019a31d469e8486807f00fc015800500161c240238a2115fa04345758aed10ca20644ee89e313b631d45d28c2916fa01745778a2f106620dc1f883f31186238202ec5b90c06178c5198cf703423962023c047008a0372023c03f0056001435a800b008e05cc02c80c1062a017407f85ad103a407c4ee89e50de630bc65c8cad028e129400e874914d6019c83a810b01c200bc024862109321784309405d81820c540b985b90c063f9c2f1900d1466034c25c8533002a01b4184819f028e017402a810b23c627744f180cf19722e94033834b1b8a1d246b8405d8c0640341284047800a00ac432804700fa001e51280071601011e432800b0b72180c7f385e3201a28cc06984b9002a14cc167805d00da011c18a83ef02ed011e4328ac123c627744f189db18ea2e946148eed008d01b600a86fd0f424aa2023ca2510ca2c24461804680bb180c2dc80af03b2) (ReplayFast.packedGroup 6 0x3714262823302d1009e0138005070200741da83ad070610e400c803707f60cbc375813b02a2101400189a91fde0fbc18a8043062210c421a8dad046e13140418cd519a6212c119825b13362484486845b103e079c3864027865e00141c0801d076a0eb41c18439003204ec0f880050702007400c8151080a000c4d4803700aa009a015c007000a0e0400e8139062200ac57e810d10ca00fc3a480d9074e00d442780551b7e382c824807b102e1e2c0eb80b4807f2bf40868865144200141c0801d027200640218af502a2101440b89dd13c6276c63a8ba5185200e68318268806f180c2d38167090e017404083a10aae0b2405d402b800a0e04003801d02720c4421883870b52042c50c886500561d241d38071005a17c401a80551b7e382c82d801500f606942cf865b0bc900d62d3860b090e0174040872d074100b63a4807f0c4e176a015c005000e16a41c0801d070e042c43281390032054401b4027862210c46d68237098a04cc669823304b609bc5cd89d513ea1e143c58e3a803b073c0d64007800a064400e83b5053a001c01383ad070610e4015802d00822d8407780e1005d00b600e829d086e0644003802700561a1409d83b5000a0eb41c18439080a110c1f789f303e625f40078f9301620f32015c00507020ed41d6838308720c4403885c30e9210dc09d806d080a00ac1e681eb0406103c13c824100aa19fc02e860109f6046408b80150a56002a015c13b000627fc7758d9107de0c541d685cb0162099c216800d00aa1bcc88d88350e3e107c21089f304060a4c34e8913126e0d3423380d511ad009e003801d053a0ed40c88005004e046c21b813b1f520ab45278a9b0006091c210842313fe0e346c8864f1235009e1c0829d03223ea401382ad008e293a003c01d086e0a741da813b032200141c08019065e1bac01583ad070610e40168685007200d41fd839b03a6013419480890ab6001c1ae803f08590136342813b075a0ed421a840508862a6c18a83ef206e27cc2108423038a047c489864f09e608441a640358eaa0174302832717e239642ce803480730a4c0478128805b0ed400283ad070610e42dc85cb086e10d409d802d07f600e415684270112013414985c10a564564330855280731bac1cd831500060fbc4d489ff024e3bac351861111f6070c4f989ed122624dc49087830e46287444b8dc501aa030c1a68211258100b602e86051cb219fc2ec80f303021994324402b8b720a740c88381023604447e2860911023f542c1802b0cfa02640d781bb028204f43ae8fb506fa3dfc6d1805101ee0ca40fc813305020d7403c8137225610b2015cfc50cfe009e08881911f520b0c156401d83220014015802702721d24188801d00722bf4086802d15e500e600e8005004e00e200ec005070200ac0138139062201c43a481910b7a01ac57e805f003a01541fc8dbf0cfe17e42fd811924d10076002813900da16f41c0831100e2017400e854b0232045c005852b1ab20052038c23f170500762de801d0cfe180202fc5bd000a04e418887490702017c02a8277102e08cc4f18ba51b8a0782035c0050056009c09c806d032201aa036c427011501ae01b800480bb134426988790525009e015800503220e040888fa9003a009c57e810d15e602b43a48311008e00b60168816804f00147d48111003a009c08d802b03220e0417d804700ba03a451a81a51645017602e80dd01fe397c3e2833c80bb06448058b0f00b702a440b40478cc6170c1888749022219fc300804710f2161426a857701e61ff4679815d01d5011e27086630b86044433f860102660c443a482931efe13542a980151b0626340e6402b832200ac0238a2115fa04345798685049a01266528d72808f00ac0028019004e00e609c819107020e1c5698ac90d0a00e41948007084e02242ad8293046639d4566803f8e0636b42968d4b0802013201cc191006f09146c24035823219f2015c019032200ac5108afd15ea04343628af31ae627744f189db196631d45d28c2902f636440198aeb004a00dc57b403398ea418c548402b8032009c0028191070e2b2c08586eb102e27740a18245006e004a013c005070204447e28fa9024222042c188791f6a03cc12a801d0cfe191c00a82810622062c6f9401d83220a8c16182fb15d5005e3a386050ad612dc53c818f0a12168c140400b89a23bda002c5050009001e21d8f5e800b001400e829d076a001c01586b5001600d41fd8027079a3ea41d680e11fd625e44bf898317aa24d46468951117e00bc37e87a106d2027c82d819303a20534215803f0dc610e400d8049024a04140de814502ae05b428e8aab00f61a342858f97002e0bf4262848b02c100be09d8feb12f22ef42d68435085a003400786f30b9224343b683f507ee0c5c08e4027801600140158007006a007414e83b5086a04ec2dc8603004e0de4017842d001a003c37980390cde44c40238cf3061e0afc367805b135200ca02dc2a70de631d465c89b5107231b43b683f704f6143c28a82cd0afa01ac101872b1cb60d2a01cc6030b720de40138fe71466178c00a882709720c2409a80bf10c6078a017c6030b721e846d6802f035220ec4de82e701e100be37e8dad1bbd005e00b8049047241843a0401d803a2bf4003802b000a00e42158027005e2cb46838ad28073))) (q (q (ReplayFast.packedGroup 6 0x1dc190812b05e617742fb860d198e19fc2908735003e36d46a284828117000c1c785bd1e660884274400b80060e3c25a85bd0e8e08f44c78053220200c4504854b095613440058d250e5e140c29591750fea0212039c0030b7201ca044c0810009020e015861c8103000c25a85b906420e3c794897b19e612e4358407f800616e4190838f1e5225ec33082d480fb1f7c657407b9cfa000a039c603130a26f4001807912f501c630b835880df000c2dd86610a5219dc105836280d7107c43c88550d0210ca019c02b106e24f47f54019840e01bc1468c38800b000c00280330032016405280ff071e0074135881d13ba32cc035914717a212340f482030c160114040919f22bd01ae00189e3174a25444ee8c2f1966276c1c7801d0216029437580dd02e61ad402685ad08962f744b7831d00d603047f581db1fde037c159804a80d7000c4ee85ad0f160e3c00e826b0dd6182c0228487233e014c280848d02c50136001802b0f160e3c00e810b014a1bac06e81730d6a014406081e903b60acc013819f042e051c87684c70f1e077c12488df12ce30e41094027800601441c7804c803300cc002801916962c1c592886517ae276c6148b7d13ba31d4617899d002620dc6cb85ad004e0fcc1f885cf0a86297a00cc003000a00cc1c7801910ca00745968a49161e2b4c40e89dd13c6276c6598c2f174a01ac5748f790022014400984fd228d01ae3758311004a451c24684fd0c1608ba008c5ad1fd62f7406b80108033000c1c78033000a1bac40c89dd13b632cc6178c75110a05ec00c8b2d161e2674009801d0b5a2b4c5ee811312dd0096001826b071e10c42b740199032277465988850066001400c802504da004c4ce4051800616f4305820d233e1162009c00300260e3c02884190435009600186eb071e2c0400e80312202014c08c820317a6306c57f848d0c16467c16b401990322774659888500660014012826d00322674028c003071e1e2c009804d883202e2012c00313b630a437589e3174a33d44ee8cb3071e2c04012826b06222c2421881c71b5a384c57f4033800a00cc02c80dd0322029407480ff102e276c6148b7d1b223bac34e8bf70d46278c5d289dd185e32cc41586eb02e601343e1819f009e019c036851f0f16343c3bb89e102de3d142b9404f80060e3c05282bd0b7a1bac07f83210bb20c4433f804f00d617e43c583f90e2a451c6c48755040637646968270809f091c05286eb098a017439f87230182077c0ed40338056000c028819110322774659888518ea32940198b4b16762c1c773824d11fa1e2c342806d1b5a1f5c0a74033805601440c8881913ba32cc4428c75185e276c0028033165a2c3c5748f790dd636dc83185c50a2622b45ee896f1aee39a418e856701c900ce028819110322774659888513b6278c5d28005009e064463a8d2118520134019826d0f8608d469e806d80060e3c0c8832107ce2824382877f0f0214bc0fb805f90f214fa028c003064217640c88005103227744f189db196630bc63a8951174a22140288b2d161e2d2c18890631b521bac4ce88fd02f61e2c05989c500be01ac2d69173034a2f742b38e6880d7000c2de82bd0cfe17e430083f902321d546d68a0680bf1bac262805d0e72020c58f85650fa501460018005009e064440c89dd196622144ed8c2918ea30bc0288b3b164a2df477390631dd6364471586a307d20fc42b985430262175a028c005009e064440c89dd1966221400181911032277463a8d210622276c61489e3174a0c842ec804d04da00cc3e182350b7a0af433f8b2300a217e430083f9023200542ce80558a5e1622028c0030dd60e44262805d0e7e015458a82331ce1013e0158191103227944cb89db1852278c5d289dd18ea30bc5808b05160e445c85b8d911c5636a405083510c9d00160028043800616e43018985041a010c43c842f0d3628cc5e3854f0cd608747994043800609ac1c785b90c06261408a903500f204dc2a7836d20b500160c885b9000a016406e80a501d21bac40c89e313b62e94614812700860374052804d0042067a026c003032220644ed8c2906421dd442980478466107c29f404381ba016440c89db18523bac4f18ba513ba26d4123806300060e4440c89db1852037419080971e521764021827d18ca1f0c20f8d0f07860a4a021c6610cfe001a002c005032220644ee85b9005d010601581911696187459d4037800617dc44d402f98ea064447e802180060c8462a8a77012618fa002c003032220644ee8cb3110a276c61489e3174a31d41c88321007e001401783e9258e0d8402080131f1600dc0104041800608641aa400583220014587403f832200d40018cb3110a31d41c883210322025c2ec85370cc219fc00380131f1600dc41a8b4b168a0fcc1f88cf5009d00de0018c751966064495d8b51167a05ec019403580060e441908b07012e176495d86610cfe001c584402f832238aa016c0030c0a0c842ec805d0cfe3962015c3330005009e2118a0c8033182c02e8458800f16f4192400581522c12001c505000e00ac14e83b5000a0e0400e83ad070610e4188843100061d2406c83a700e200d40168055079a36fc70580e120b6005403d802f0b3e0b1c2f24003876a00141c0801d075a0e0c21c813b0032054401b8405000626a4013842d08fe) (ReplayFast.packedGroup 6 0xc84085805902e61764050855d006a16b401e81470a1a1e443c7803f1b8a08cc33d840e807f16b437589a9135e30bc4b789531fd60c7418d80df009500f66d687ff0f16260201ac00306421764050804301fe12d405280590116008c01a897912fe051c5ea8b9b12a201344d9403b8006001c00f80c1000a004c085838900ce12d405286eb01ba01640c880e9102e0e6c4ee89e313b632cc61789b5174a30a40938eeb0c62018c4a4803b0476013a01dc003000e0014009810b0712019c0748191102e278c5d289dd136a276c61484b5014a1bac06e812700b23bac0318cb306420e0404b80790f4a01bc2ec8e5f01421f0c01f401f800e0014009810b0712019c1888381003e10c475e803b00060c84305803d0bb21864620403b80e2000a00fc003000e0014009810b0712019c25a80a50dd6037402c819101d2205c4ee89e313b632cc4da8ba51852049c6c88eeb0c62018c4a4801f01fe20ac027401f8006001c002801302160e24033832100ba0262009c07d0006001c06e819101d2004c0ca89e313b6388419685dd174a30a4119841f1b8a00ec42981470f860022009c037000603a40c880dd096a205c052832d13c6107c5d2803b05790046001826b03b23c6400886e30cae0b1c8ba830f0291004632f8450800f000c0088007000a0e04135804300fa01044328013003a006c1838817003e1e2c03480250ff20c243eb80a08037000c03e80530086182c022919f05ae012400d855522ea097c1958d8c8093000c3058045233e01f402982d724b228cc82d88790e3240d42538a0880832ba41c48ad28027010c047801310ca392201cc5bd04a5004600184b50622001c00283810642010c03e802508621764050802f00222d2c59684fd163e1bac38989a3187a1434011c00306421764050905b00fa010c03b80230cae17bc7ef4023800601dc18880230072148424180c71b7a03b46574039888e000a01ac00308320eca008c011000d00be00186191275007e4328b688023000c43284b506220094724400b849e103a004c5bd013a1704297837b086607040c28d0f2301001e0018035032200141c08007001600240408011011a0dda008c003064200141c085f71ce60d7a004c0030322205c4ee8cb3110a004408d8037065a002420f8b2d00762c8a008c191102e27746598885194a0104015803901060e24574400b8006001c01a8191000a0e04008801f00fe0234880800b14120fe440b89dd18ea00bc05083091c660212017c5bd0b823a3a00fc0030b7a0c840c8881713ba31d4017801f0b7a170403587d70a5e01b4219837b030a343a015cadf07122b2200fc59910f228fc0504011800616f40038191006e0bcc71081110bba17dc30680890cfe08cc0fd81f70c02205c26281330b0a278c5d2878900563ccc3da801e800f000c01a8191000a12d4008881713ba278c4ed8ca5196630bc63a8ba518522214003804120c6026c0418049163e2e64596409b84d22d0a024c0030642025c03c85d9014212d447e809b0fae00fe2919180805b000c304809721b215548df40078006064425a8005006a004440b89db1852278c5d289dd064217640508311070216f433f803f000e0fe42fc85fb09aa0a3c08b83750432103a003c0030642176433f85bd0142388408886630466180426284d50b0a09d4068815d0ada01e4127800700573e2c39f40078332001a008c00306421764050855d096a0c4412381910eaa0174270802d013200ac0248b23167628d440b89dd13b630bc63a8d210021012604f804911f9027e04d809e8143000c6398598813f16743eb87fc81371e2c02488328133000c30280970b4612cc1d0402d8006138402e8755096a0c842ec81910b7a00b433f8601023200542ae859d00aa02643e1809b13da23f204dc19118522f5404d8b3b168612ec88b84491785026e0358049809227ca04cc00300aa0c443fe858902f21534295856d0a364ab2035c19111f901563eb8054805700ac0c88ad315962b241c588171236278c4ed8351174a30a488b864e807328644ee89e313b62e946148c75032200e4569403583222c3c0018b05006a12d456b881713c6276c0548ba51852024c053403580060c8458280050702205c4ee89db015231d461485bd11fa204c53f87031412045c14785d9006a166403587d70a5e070410487a5230102565d680028117000c04a8219019100862dd80208113170430d40058a0a0012018c27d01d10016018808b000a022400e80ff01ba0644074833d0f8a09f2049c5bd0dfa01ea018c0030062022400284b515d22c3c384801d00062cb41c783211492064440c8e2b133a27744f189db07d20fcc1f88c2f195e0d7c45e80d30406175c6bb854308de201427988e103da092203bc003071e01dc0eb865b206a0e4c43c407d80062e842ba81d48063022c0448bd7000a01f400ec003096a0c841c7801d011a00c42e181dc80fb279465689dd18ea30bc652800310ca024c19f883707d201f2049c003071e2194419878b096a024c0468a09013200042088083195e1f7c59140998006219485881aa8127000c1c78321065a17742fb87d703ea0d7a045c08b01120014047c003096a19741c781ef04d600c4880808d141208a416385e512f636f42928482811702240028003001616f41c784b501161ed42f5801f8006)) (q (ReplayFast.packedGroup 6 0xc04e80090016011402c8065014e00ea008c00300f6002e0008007000a0024001829d0016003400789fb003a10da005c00300120074009800700020a7400187a1013a001400483cd0b5a10dc0c8808312fa3fac2e780d3091a029405780010b860644156804d00b2027c504806b0a4e171c50b805e80130204001400580020a74004817d002e0004001829d001205f4002808e8013001c0008003053a00241db8045006a10b4006800f0de6002c21b808702120fea005c007009242dc68189f5083e26e471f83de801300040028003053a0ab4004842d001a003c005808f086d002e0008013000e1bcc1e690b71a0627d44f689b918521dbc6c882830782092c3bb8df68013024c001400580fe000e00180050122002c0228059084e029c1438ce108ba117c70d80c70151001600080050012002c15680030002001c009832f08720f342d686b50dd6016400d807d07f612a41d680111c8236644c0831d12fe1e5c4a88018800b0024005800300020f342d68004802300041e688b907f500160038001062200f41e6832f009a0094218807d0bb20014062400b8086000e003801300020024197829d086e064400183b70092011400a83cd09ee25e44f690b7087a1e64019400380020cbc0c88009086e0a7434280110eb60ab4005801f0872000c0008013000e0f342d682ad086e1a1419786eb075a00840418cc1126e0efc172400380b201340338111011a000c04d89190fae012c0fb809516e9007e0008013000e0a7421b8191079a007c1fd804d0b5a1a1419786eb09c2020c14f83ad12fa24dc4828feb1b320c7418d8497061a1c1c2ec879912b602845ae855d0a31007e000800700260cbc5cc897d0105002e004800b000210e414e84370322007c01b83ac803f00040038013065e0ab434286eb004227ec4288cc10f321e5c50089ff140a0fa41f98489135625944cb80990afa4a1c82b8739040620942388c1b1f8e007a010c0010026001c1568685065e1f3c3e880210f321e5c00f802310aa27fc5028c75132e0dbc41b40238026001c3a983a3038a387a010c001000e004c3e887cf065e1a14375883317d227cc4f689ff091224d4775885517a205ac05c869c803f00040038013065e1e643cb801f13fe281463a899720c601d4059401f800e004c3cb87991dd621544ef864b0ea627dc0e2904c801700041978191001210dc14e8685001600460008007053a10b400788888017013404487a500f200f42dc8311005a176405087d70a461e14081800a80130024008801780ae011402480590571004600082ad002e002414e80590022007c216800d001e008421c8001000e004c19783ad079a1ad437585bd00a219741fd84a91c5a095c0d984c71336268c5ea8bbd12a6415c5e08f85049214e2010c00100b20f3419786eb00a20fec254899f0045007e03b8d0f004d005e01c80098002001c14e81910012005c4ff8c750051005e02280350002001c024842d001a003c47e911b13ea107c4dc83df04f631b200ac06f008a109c6708a99016900260008007065e005c21b8015079a0644004842d11fa27cc4fa89ed135626e4614913d027d002602c804d00120234050887901161c640424017800e000400a83cd055a0644197801707f635e4006804d0bb20284004c7d70011005e000800709b201640268191086e0cbc375829d00ba176433f80a10aba167402a842d001a003c47e88891a0627cc345841f084226ac1478d510c62119c119894900c1005600082ad002a0004003832f00b201340c8829d004210b40078071135227fc8768047223500562dd804d011219842ec867f078e0282009c0010869001e000813a800b00bc00a40018a0a004c00080dd01620014039817c800b005c000801f016200140318007008a0374213806500e6027c6798031012e1f0c055819e802f01fc0584001800202c40c880730025000600980010162007c00283b7002e0104039802b00b601fa01dc09f00d2190a00bc03f0e9202b447f8cf3009e01b2000c0010b96004e0028045003e0d6c04f4001903202c400280630146004c00f89e5195a0004039800500c602ec00f8053008a3294024807f0132016404f80b7002e080c06986870075028e058800500f71e8405186fd00f603d405040bb93b630a44f18ba5003e00141db8ad302022b3205cc207104a2432009c01f000a0edc00980e7165902ce05986a28163001405880b4816f2ba40418ade816b01141438e1b013102c60028091808a0242051c4290536028a048c4270121000e2fb8002815f394400140ad82ea000a055c40b000502a62518002814f02ac00140a59c8e000a051ca1f0005027e6578002813b12d4001409b8c1a000a04ccbf90005025e3418002811b1774001408b8b32000a044c09700050216507800280e34aec001406f99e2000a036c40d000501ae8ba800280d3023400140679c42000a032c4070005018e62c800280b30e3c001404f81f6000a026c3210005012e1af800280930c8c001404587fa000a01fc227000500f61c880028077276c61489e3174a00141db8b1f15b20f5c58c4035800616f41fe832300c9007e7d480058a0a0012009cadb07122b12003c0670712042a002c0050702001c009810b0712019c00f803b000612d406e80c1008603fc0f48311086209ac35a80a50dd6) (ReplayFast.packedGroup 0 0x5050002001c14e80050022003400789fb086e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446800 : (runProg 6 (evenMask 217) (s2446800,get4 s2446800 0) p2446800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h46 h51 h52 h58 h59 h61 h91 h96 h107 h120 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u43 := (R u107 Z2170 107)
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446800 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u120 Z2910 120) u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z840,Z3883,Z840,Z840⟩,(R u96 Z1510 96),(R (R u107 Z2222 107) u123 123)⟩,⟨⟨(R u7 Z287 7),Z3333,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1019,Z3975,Z1019,Z1019⟩,(R u65 Z1676 65),Z2382⟩,⟨⟨Z472,Z3524,Z472,Z472⟩,⟨(R u96 Z1191 96),Z4079,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1847,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z664 70),Z3713,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1375,(R u71 Z2000 71),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3098,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z3907,Z880,Z880⟩,Z1549,Z2265⟩,⟨⟨Z315,Z3385,Z315,Z315⟩,⟨(R Z1053 u69 69),Z3997,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1715,Z2416⟩,⟨⟨(R Z549 u44 44),Z3589,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4114,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1880,Z2571⟩,⟨⟨(R u7 Z701 7),Z3780,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1411 91),Z2048,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z929 91),Z3933,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1576,Z2306⟩,⟨⟨(R u1 Z383 1),Z3441,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1095 70),Z4018,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1744,(R (R Z2457 u44 44) u46 46)⟩,⟨⟨Z578,Z3642,Z578,Z578⟩,⟨Z1280,Z4145,Z1280,Z1280⟩,(R u6 Z1921 6),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z743,Z3816,Z743,Z743⟩,Z1439,(R u121 (R u107 Z2102 107) 121),Z2804⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3261 u125 125) u128 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z3951,Z986,Z986⟩,(R (R u96 Z1637 96) u128 128),Z2360⟩,⟨⟨Z437,Z3489,Z437,Z437⟩,⟨(R u7 Z1129 7),Z4041,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1812,(R Z2484 u128 128)⟩,⟨⟨Z618,Z3670,Z618,Z618⟩,(R Z1318 u122 122),(R u7 Z1965 7),Z2704⟩,⟨⟨(R u1 Z798 1),Z3861,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1477 u125 125),Z2161,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2928 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z3895,Z854,Z854⟩,Z1514,(R u107 Z2253 107)⟩,⟨⟨(R u7 Z296 7),Z3341,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1028 u5 5),Z3979,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1685 65),Z2390⟩,⟨⟨(R u91 Z503 91),Z3547,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u120 (R u96 Z1198 96) 120),Z4085,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,Z1851,Z2541⟩,⟨⟨(R u70 Z673 70),Z3737,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1395,Z2005,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3102 u122 122) u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z3915,Z889,Z889⟩,(R u96 Z1562 96),Z2269⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3413,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1063 6),Z4001,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1721,(R u107 Z2421 107)⟩,⟨⟨(R Z553 u44 44),Z3598,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4120,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1886,Z2580⟩,⟨⟨(R u71 Z714 71),Z3786,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1415,Z2059,Z2784⟩⟩,⟨⟨⟨Z161,Z3211,Z161,Z161⟩,⟨Z954,Z3937,Z954,Z954⟩,(R u96 Z1615 96),Z2315⟩,⟨⟨(R u65 Z403 65),Z3456,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1102 70),Z4024,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u51 Z1752 51),(R (R Z2461 u44 44) u46 46)⟩,⟨⟨Z586,Z3651,Z586,Z586⟩,⟨(R Z1292 u58 58),Z4151,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1938 70),(R u120 Z2686 120)⟩,⟨⟨(R Z763 u32 32),Z3824,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1451 u61 61),(R u121 Z2109 121),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3270,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z990,Z3957,Z990,Z990⟩,(R u1 Z1644 1),Z2365⟩,⟨⟨Z446,Z3500,Z446,Z446⟩,⟨(R u71 Z1144 71),Z4047,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1823 u44 44) u52 52),Z2488⟩,⟨⟨(R Z627 u69 69),Z3690,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1349 91),(R u7 Z1973 7),Z2712⟩,⟨⟨(R u1 Z806 1),Z3866,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1481,(R Z2167 u122 122),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2944 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z3899,Z863,Z863⟩,(R u96 Z1519 96),(R u107 Z2257 107)⟩,⟨⟨(R u71 Z303 71),Z3372,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,Z3983,Z1035,Z1035⟩,Z1696,(R Z2404 u43 43)⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3564,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,⟨(R u120 (R u96 Z1207 96) 120),Z4102,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,Z1863,Z2560⟩,⟨⟨(R u70 Z679 70),Z3758,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1403 91),(R Z2034 u56 56),Z2760⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3173,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z3921,Z896,Z896⟩,(R u96 (R u91 Z1566 91) 96),Z2289⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3424,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z4009,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1727,(R u107 Z2427 107)⟩,⟨⟨Z560,Z3611,Z560,Z560⟩,⟨(R u121 Z1261 121),Z4133,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1895,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3792,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1419 96),(R u57 Z2074 57),Z2788⟩⟩,⟨⟨⟨Z187,(R (R Z3232 u59 59) u61 61),Z187,Z187⟩,⟨(R Z973 u52 52),Z3941,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1621 96),(R Z2325 u125 125)⟩,⟨⟨Z417,Z3471,Z417,Z417⟩,⟨(R u7 Z1113 7),Z4030,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u107 Z1774 107),Z2466⟩,⟨⟨(R Z601 u5 5),Z3656,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1296,Z4161,Z1296,Z1296⟩,(R u70 Z1946 70),(R u120 Z2690 120)⟩,⟨⟨(R u96 Z775 96),Z3837,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1455,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3319,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z999,Z3963,Z999,Z999⟩,(R u1 Z1653 1),Z2369⟩,⟨⟨Z454,Z3510,Z454,Z454⟩,⟨(R u71 Z1152 71),Z4054,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1830,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z635 6),Z3699,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1360 91),(R u7 Z1978 7),(R Z2725 u61 61)⟩,⟨⟨(R u65 Z824 65),Z3875,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1490,(R u107 Z2201 107),(R u120 Z2897 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3074 u52 52) u58 58) u59 59),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z3903,Z873,Z873⟩,Z1525,Z2261⟩,⟨⟨(R u71 Z311 71),Z3378,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,Z3991,Z1043,Z1043⟩,Z1704,Z2412⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3570,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,⟨(R u57 Z1226 57),Z4108,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1875 u5 5),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z694 7),Z3763,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 (R u91 Z1407 91) 96),(R u120 Z2040 120),Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u51 Z905 51),Z3925,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u91 Z1571 91),(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u1 Z376 1),Z3434,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1086 70),Z4013,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1736,Z2444⟩,⟨⟨Z574,Z3623,Z574,Z574⟩,⟨Z1272,Z4139,Z1272,Z1272⟩,(R u6 Z1909 6),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z730 71),Z3806,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1429,(R u121 (R u107 Z2093 107) 121),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3257,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z977 u52 52),Z3945,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1630 96),Z2356⟩,⟨⟨Z428,Z3481,Z428,Z428⟩,⟨(R u7 Z1122 7),Z4036,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1799,Z2476⟩,⟨⟨Z610,Z3663,Z610,Z610⟩,Z1307,(R u70 Z1951 70),(R Z2697 u115 115)⟩,⟨⟨(R u96 Z784 96),Z3854,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1465,Z2148,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3325,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1003,Z3969,Z1003,Z1003⟩,Z1661,Z2377⟩,⟨⟨Z463,Z3517,Z463,Z463⟩,⟨Z1158,Z4060,Z1158,Z1158⟩,Z1837,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z647 6),Z3707,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u91 Z1371 91) u123 123),(R u71 Z1993 71),Z2738⟩,⟨⟨(R u65 Z832 65),Z3879,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1502 u32 32),(R (R u107 Z2217 107) u123 123),(R (R u120 Z2906 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u120 Z2911 120) u128 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z845,Z3884,Z845,Z845⟩,(R u96 Z1511 96),(R u107 Z2250 107)⟩,⟨⟨(R u7 Z292 7),Z3335,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1022,Z3976,Z1022,Z1022⟩,(R u65 Z1679 65),Z2384⟩,⟨⟨Z473,Z3534,Z473,Z473⟩,⟨(R u120 Z1193 120),Z4081,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1848,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z667 70),Z3715,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1389,(R u71 Z2002 71),Z2749⟩⟩,⟨⟨⟨Z35,(R (R (R Z3099 u122 122) u123 123) u128 128),Z35,Z35⟩,⟨Z882,Z3908,Z882,Z882⟩,Z1550,Z2266⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3386,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1054 u69 69),Z3998,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1716,Z2418⟩,⟨⟨(R Z550 u44 44),Z3591,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1249 121),Z4115,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1881,Z2573⟩,⟨⟨(R u7 Z703 7),Z3782,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1412 96),(R u120 Z2049 120),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3208 u125 125) u128 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z935 91),Z3934,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u91 Z1578 91),Z2309⟩,⟨⟨(R u1 Z386 1),Z3443,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1097 70),Z4020,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1745,(R (R Z2458 u44 44) u46 46)⟩,⟨⟨Z579,Z3644,Z579,Z579⟩,⟨Z1283,Z4146,Z1283,Z1283⟩,(R u6 Z1924 6),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z746,Z3817,Z746,Z746⟩,Z1440,(R u121 (R u107 Z2104 107) 121),Z2806⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3263 u123 123) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z987,Z3952,Z987,Z987⟩,(R (R u96 Z1638 96) u128 128),Z2361⟩,⟨⟨Z440,Z3491,Z440,Z440⟩,⟨(R u7 Z1130 7),Z4043,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1820 u44 44) u52 52),(R Z2485 u128 128)⟩,⟨⟨Z619,Z3675,Z619,Z619⟩,(R Z1319 u122 122),(R u7 Z1967 7),Z2706⟩,⟨⟨(R u1 Z800 1),Z3862,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1478 u125 125),(R Z2164 u122 122),(R Z2858 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z3896,Z856,Z856⟩,Z1516,(R u107 Z2254 107)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3351,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1031,Z3980,Z1031,Z1031⟩,Z1687,Z2392⟩,⟨⟨(R u107 Z504 107),Z3550,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u96 Z1200 96),Z4087,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1852,Z2547⟩,⟨⟨(R u70 Z674 70),Z3739,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1396 u27 27) u32 32),Z2011,Z2753⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3103 u123 123) u128 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z3916,Z892,Z892⟩,(R u96 Z1563 96),Z2275⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3415,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1067 6),Z4002,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1722,Z2422⟩,⟨⟨Z554,Z3602,Z554,Z554⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4121,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1889,Z2583⟩,⟨⟨(R u71 Z717 71),Z3787,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1416,Z2064,Z2785⟩⟩,⟨⟨⟨Z162,Z3220,Z162,Z162⟩,⟨Z959,Z3938,Z959,Z959⟩,(R u96 Z1616 96),Z2317⟩,⟨⟨(R u65 Z405 65),Z3458,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z4025,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u51 Z1758 51),Z2462⟩,⟨⟨Z590,Z3652,Z590,Z590⟩,⟨(R Z1293 u58 58),Z4152,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1940 70),Z2687⟩,⟨⟨(R u96 Z768 96),Z3830,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1452 u61 61),Z2117,Z2820⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3276,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z992,Z3958,Z992,Z992⟩,(R u1 Z1647 1),Z2366⟩,⟨⟨Z448,Z3501,Z448,Z448⟩,⟨(R u71 Z1146 71),Z4049,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1824 u44 44) u52 52),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R Z628 u69 69),Z3691,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1351 91),(R u7 Z1974 7),Z2713⟩,⟨⟨(R u1 Z808 1),Z3868,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1486,(R Z2168 u122 122),(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z3900,Z866,Z866⟩,(R u96 Z1520 96),(R u107 Z2258 107)⟩,⟨⟨(R u71 Z308 71),Z3373,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,Z3984,Z1037,Z1037⟩,Z1698,(R u107 Z2409 107)⟩,⟨⟨(R u91 Z512 91),Z3566,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1216,Z4104,Z1216,Z1216⟩,Z1866,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z686,Z3759,Z686,Z686⟩,(R u91 Z1404 91),(R Z2035 u56 56),Z2761⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3179 u46 46) u58 58) u61 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3922,Z898,Z898⟩,(R u96 (R u91 Z1567 91) 96),(R (R Z2297 u46 46) u61 61)⟩,⟨⟨Z368,Z3425,Z368,Z368⟩,⟨(R u6 Z1076 6),Z4010,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1730,Z2432⟩,⟨⟨Z563,Z3613,Z563,Z563⟩,⟨Z1269,Z4135,Z1269,Z1269⟩,(R Z1900 u69 69),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3801,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1420 96),(R u57 Z2081 57),(R u120 Z2790 120)⟩⟩,⟨⟨⟨Z188,(R (R Z3233 u59 59) u61 61),Z188,Z188⟩,⟨(R Z974 u52 52),Z3942,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1624 96),(R Z2326 u125 125)⟩,⟨⟨Z421,Z3472,Z421,Z421⟩,⟨(R u7 Z1116 7),Z4031,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u107 Z1777 107),Z2470⟩,⟨⟨(R Z602 u5 5),Z3658,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1301,Z4165,Z1301,Z1301⟩,(R u70 Z1947 70),(R u120 Z2691 120)⟩,⟨⟨(R u96 Z777 96),Z3839,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1456,(R (R Z2141 u44 44) u58 58),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3320,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1000,Z3964,Z1000,Z1000⟩,(R u1 Z1655 1),Z2371⟩,⟨⟨Z457,Z3512,Z457,Z457⟩,⟨(R u71 Z1153 71),Z4055,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1832,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u6 Z638 6),Z3701,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1362 91),Z1979,(R Z2726 u61 61)⟩,⟨⟨(R u65 Z826 65),Z3876,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1491,(R u107 Z2203 107),(R u120 Z2898 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3075 u44 44) u58 58) u59 59),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z3904,Z875,Z875⟩,Z1526,Z2262⟩,⟨⟨(R u71 Z312 71),Z3380,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1045,Z3992,Z1045,Z1045⟩,Z1705,(R u107 Z2413 107)⟩,⟨⟨Z527,Z3581,Z527,Z527⟩,⟨(R u57 Z1234 57),Z4110,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1876 u5 5),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 Z695 7),Z3775,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 (R u91 Z1408 91) 96),Z2042,(R Z2775 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3204,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z919 u27 27),Z3926,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u91 Z1572 91),(R Z2302 u61 61)⟩,⟨⟨(R u1 Z377 1),Z3436,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1089 70),Z4014,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1741,Z2445⟩,⟨⟨Z575,Z3633,Z575,Z575⟩,⟨Z1274,Z4140,Z1274,Z1274⟩,(R u6 Z1912 6),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z732 71),Z3810,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1430,(R u121 Z2096 121),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z978,Z3946,Z978,Z978⟩,(R u96 Z1634 96),Z2357⟩,⟨⟨Z431,Z3483,Z431,Z431⟩,⟨(R u7 Z1124 7),Z4037,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1800,Z2479⟩,⟨⟨Z612,Z3665,Z612,Z612⟩,Z1312,Z1952,Z2700⟩,⟨⟨Z787,Z3858,Z787,Z787⟩,Z1466,Z2154,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3327,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1004,Z3970,Z1004,Z1004⟩,(R u65 Z1670 65),Z2379⟩,⟨⟨Z466,Z3519,Z466,Z466⟩,⟨Z1163,Z4061,Z1163,Z1163⟩,Z1839,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z650 6),Z3708,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u91 Z1372 91) u123 123),(R u71 Z1994 71),Z2742⟩,⟨⟨(R u65 Z834 65),Z3880,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1505 u32 32),(R (R u107 Z2219 107) u123 123),(R (R u120 Z2907 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z2926 57),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z847,Z3885,Z847,Z847⟩,Z1512,(R u107 Z2251 107)⟩,⟨⟨(R u7 Z294 7),Z3337,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1025 u5 5),Z3977,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1682 65),Z2385⟩,⟨⟨Z474,Z3545,Z474,Z474⟩,⟨(R u96 Z1194 96),Z4082,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1849,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z668 70),Z3733,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1390,(R u71 Z2003 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z3911,Z884,Z884⟩,(R (R Z1555 u27 27) u32 32),Z2267⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3388,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1056 u69 69),Z3999,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1717,(R u107 Z2419 107)⟩,⟨⟨(R Z551 u44 44),Z3593,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1251 121),Z4116,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1883,Z2577⟩,⟨⟨(R u7 Z704 7),Z3783,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1413 96),(R u120 Z2051 120),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z947 u115 115),Z3935,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u91 Z1579 91),Z2311⟩,⟨⟨(R u65 Z396 65),Z3445,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1099 70),Z4021,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,(R Z2459 u46 46)⟩,⟨⟨Z580,Z3645,Z580,Z580⟩,⟨Z1286,Z4148,Z1286,Z1286⟩,(R Z1926 u46 46),(R u120 Z2684 120)⟩,⟨⟨Z752,Z3820,Z752,Z752⟩,Z1442,(R u121 (R u107 Z2106 107) 121),(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3265,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z988,Z3955,Z988,Z988⟩,(R (R u96 Z1639 96) u128 128),Z2362⟩,⟨⟨Z442,Z3495,Z442,Z442⟩,⟨(R u71 Z1139 71),Z4045,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1821 u44 44),(R Z2486 u128 128)⟩,⟨⟨Z622,Z3680,Z622,Z622⟩,(R Z1320 u122 122),(R u7 Z1968 7),Z2707⟩,⟨⟨(R u1 Z802 1),Z3863,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1479 u125 125),Z2165,(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z2942 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3897,Z858,Z858⟩,Z1517,(R u107 Z2255 107)⟩,⟨⟨(R u71 Z301 71),Z3352,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,Z3981,Z1032,Z1032⟩,Z1693,Z2396⟩,⟨⟨(R u91 Z506 91),Z3555,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u120 Z1202 120),Z4088,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1858,Z2548⟩,⟨⟨(R u70 Z676 70),Z3756,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1400 u27 27) u32 32),Z2016,Z2758⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3104 u122 122) u128 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z3917,Z894,Z894⟩,(R u96 Z1564 96),Z2276⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3417,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),Z4005,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1724,Z2424⟩,⟨⟨Z557,Z3606,Z557,Z557⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4122,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1890,Z2586⟩,⟨⟨(R u71 Z720 71),Z3789,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1417,(R u57 Z2070 57),Z2786⟩⟩,⟨⟨⟨Z163,Z3221,Z163,Z163⟩,⟨Z965,Z3939,Z965,Z965⟩,(R u96 Z1618 96),(R Z2323 u125 125)⟩,⟨⟨(R u65 Z411 65),Z3469,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1105,Z4027,Z1105,Z1105⟩,(R Z1768 u43 43),Z2463⟩,⟨⟨Z596,Z3653,Z596,Z596⟩,⟨(R Z1294 u58 58),Z4159,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1941 70),Z2688⟩,⟨⟨(R u96 Z771 96),Z3833,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1453 u61 61),Z2126,Z2821⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3317,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z995,Z3961,Z995,Z995⟩,(R u1 Z1649 1),Z2367⟩,⟨⟨Z450,Z3505,Z450,Z450⟩,⟨(R u71 Z1148 71),Z4051,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1825 u44 44) u52 52),(R u57 Z2493 57)⟩,⟨⟨(R Z631 u69 69),Z3696,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u91 Z1356 91),(R u7 Z1976 7),(R Z2721 u61 61)⟩,⟨⟨Z814,Z3873,Z814,Z814⟩,Z1487,(R Z2169 u122 122),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3052,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z3901,Z868,Z868⟩,(R u96 Z1522 96),(R u107 Z2259 107)⟩,⟨⟨(R u71 Z309 71),Z3375,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1039,Z3987,Z1039,Z1039⟩,Z1699,Z2410⟩,⟨⟨(R u107 Z513 107),Z3568,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u57 Z1223 57),Z4105,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1869,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u7 Z688 7),Z3760,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1405 91),(R Z2036 u56 56),Z2762⟩⟩,⟨⟨⟨Z88,(R (R Z3180 u58 58) u61 61),Z88,Z88⟩,⟨Z899,Z3923,Z899,Z899⟩,(R u96 Z1569 96),(R (R Z2299 u46 46) u61 61)⟩,⟨⟨(R u1 Z370 1),Z3427,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),Z4011,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1731,Z2435⟩,⟨⟨Z565,Z3620,Z565,Z565⟩,⟨Z1270,Z4137,Z1270,Z1270⟩,(R Z1901 u69 69),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3803,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1421,(R u57 Z2083 57),(R u120 Z2791 120)⟩⟩,⟨⟨⟨Z189,(R (R Z3234 u59 59) u61 61),Z189,Z189⟩,⟨(R Z975 u52 52),Z3943,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1625 96),(R Z2327 u125 125)⟩,⟨⟨Z424,Z3477,Z424,Z424⟩,⟨(R u7 Z1118 7),Z4032,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u107 Z1783 107),Z2472⟩,⟨⟨Z607,Z3660,Z607,Z607⟩,⟨Z1303,Z4166,Z1303,Z1303⟩,(R u70 Z1949 70),(R u120 Z2692 120)⟩,⟨⟨Z778,Z3840,Z778,Z778⟩,Z1457,(R (R Z2142 u46 46) u58 58),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3321,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1001,Z3965,Z1001,Z1001⟩,(R u1 Z1658 1),Z2372⟩,⟨⟨Z459,Z3514,Z459,Z459⟩,⟨(R u71 Z1155 71),Z4056,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1833,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u6 Z641 6),Z3703,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1365 91),(R u71 Z1988 71),Z2727⟩,⟨⟨(R u65 Z828 65),Z3877,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1499,(R u107 Z2205 107),(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z3905,Z876,Z876⟩,Z1532,Z2263⟩,⟨⟨(R u71 Z313 71),Z3382,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,Z3993,Z1048,Z1048⟩,Z1707,(R u107 Z2414 107)⟩,⟨⟨Z538,Z3582,Z538,Z538⟩,⟨(R u57 Z1235 57),Z4111,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1878 u5 5),Z2568⟩,⟨⟨(R u7 Z697 7),Z3776,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u91 Z1409 91),(R u120 Z2043 120),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z3929,Z925,Z925⟩,(R u91 Z1573 91),Z2303⟩,⟨⟨(R u1 Z379 1),Z3437,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z4015,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1742,Z2455⟩,⟨⟨Z576,Z3635,Z576,Z576⟩,⟨Z1275,Z4142,Z1275,Z1275⟩,(R u6 Z1915 6),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨Z735,Z3811,Z735,Z735⟩,Z1431,(R u121 Z2098 121),Z2796⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z3947,Z981,Z981⟩,(R (R u96 Z1635 96) u128 128),Z2358⟩,⟨⟨Z433,Z3486,Z433,Z433⟩,⟨(R u7 Z1126 7),Z4039,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1803,(R Z2482 u128 128)⟩,⟨⟨Z613,Z3666,Z613,Z613⟩,Z1316,Z1958,Z2701⟩,⟨⟨Z792,Z3859,Z792,Z792⟩,Z1468,Z2156,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3328,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1013,Z3973,Z1013,Z1013⟩,(R u65 Z1673 65),Z2380⟩,⟨⟨Z468,Z3521,Z468,Z468⟩,⟨Z1164,Z4062,Z1164,Z1164⟩,Z1842,(R u121 Z2519 121)⟩,⟨⟨(R Z656 u46 46),Z3710,(R Z656 u46 46),(R Z656 u46 46)⟩,(R (R u91 Z1373 91) u123 123),(R u71 Z1997 71),Z2745⟩,⟨⟨(R u65 Z835 65),Z3881,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1508 96),(R (R u107 Z2220 107) u123 123),(R u120 Z2908 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2927 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3886,Z849,Z849⟩,Z1513,(R u107 Z2252 107)⟩,⟨⟨(R u7 Z295 7),Z3339,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),Z3978,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1684 65),Z2386⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3546,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,⟨(R u120 Z1196 120),Z4083,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1850,(R Z2537 u115 115)⟩,⟨⟨(R u70 Z670 70),Z3735,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1391,(R u71 Z2004 71),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,Z3912,Z886,Z886⟩,(R u96 (R u91 Z1561 91) 96),Z2268⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3390,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z4000,Z1057,Z1057⟩,Z1720,(R u107 Z2420 107)⟩,⟨⟨(R Z552 u44 44),Z3596,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 Z1252 121),Z4118,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1884,Z2579⟩,⟨⟨(R u7 Z706 7),Z3784,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1414 96),(R u120 Z2054 120),(R u120 Z2783 120)⟩⟩,⟨⟨⟨Z141,(R (R Z3210 u122 122) u128 128),Z141,Z141⟩,⟨Z951,Z3936,Z951,Z951⟩,(R u96 Z1614 96),Z2313⟩,⟨⟨(R u65 Z399 65),Z3446,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z4023,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u51 Z1749 51),(R Z2460 u44 44)⟩,⟨⟨Z584,Z3647,Z584,Z584⟩,⟨(R Z1291 u58 58),Z4150,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1935 70),(R u120 Z2685 120)⟩,⟨⟨(R Z760 u32 32),Z3823,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1450 u61 61),(R u121 Z2107 121),(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3267,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z989,Z3956,Z989,Z989⟩,Z1640,Z2363⟩,⟨⟨Z443,Z3498,Z443,Z443⟩,⟨(R u71 Z1142 71),Z4046,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1822 u52 52),(R Z2487 u128 128)⟩,⟨⟨Z625,Z3689,Z625,Z625⟩,(R Z1321 u122 122),(R u7 Z1971 7),Z2710⟩,⟨⟨(R u1 Z804 1),Z3864,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1480 u125 125),(R Z2166 u122 122),(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2943 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3898,Z860,Z860⟩,(R u96 Z1518 96),(R u107 Z2256 107)⟩,⟨⟨(R u71 Z302 71),Z3353,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1034,Z3982,Z1034,Z1034⟩,Z1695,Z2398⟩,⟨⟨(R u107 Z507 107),Z3563,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u120 (R u96 Z1204 96) 120),Z4089,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,Z1860,Z2551⟩,⟨⟨(R u70 Z677 70),Z3757,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 (R u91 Z1402 91) 96),Z2022,Z2759⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3158,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,Z3918,Z895,Z895⟩,(R u96 (R u91 Z1565 91) 96),Z2287⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3422,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z4006,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,(R u107 Z2425 107)⟩,⟨⟨Z558,Z3610,Z558,Z558⟩,⟨(R u121 Z1260 121),Z4132,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1892,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z721 71),Z3791,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1418 96),(R u57 Z2072 57),Z2787⟩⟩,⟨⟨⟨Z164,Z3231,Z164,Z164⟩,⟨Z972,Z3940,Z972,Z972⟩,(R u96 Z1619 96),Z2324⟩,⟨⟨(R u65 Z412 65),Z3470,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1110,Z4029,Z1110,Z1110⟩,Z1773,Z2465⟩,⟨⟨Z599,Z3654,Z599,Z599⟩,⟨(R Z1295 u58 58),Z4160,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1944 70),Z2689⟩,⟨⟨Z772,Z3835,Z772,Z772⟩,(R Z1454 u61 61),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3318,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z998,Z3962,Z998,Z998⟩,(R u1 Z1650 1),Z2368⟩,⟨⟨Z451,Z3509,Z451,Z451⟩,⟨(R u71 Z1150 71),Z4052,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1828,(R u57 Z2496 57)⟩,⟨⟨Z633,Z3697,Z633,Z633⟩,(R u91 Z1359 91),(R u7 Z1977 7),(R Z2722 u61 61)⟩,⟨⟨(R u65 Z821 65),Z3874,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1488,(R u107 Z2200 107),(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z3902,Z872,Z872⟩,(R u96 Z1523 96),Z2260⟩,⟨⟨(R u71 Z310 71),Z3376,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z3988,Z1041,Z1041⟩,Z1701,Z2411⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3569,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,⟨(R u57 Z1225 57),Z4106,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1874 u5 5),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z691 7),Z3762,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 (R u91 Z1406 91) 96),Z2038,Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3181 u46 46) u58 58) u61 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u51 Z902 51),Z3924,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u96 Z1570 96),(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u1 Z373 1),Z3433,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1079,Z4012,Z1079,Z1079⟩,Z1733,Z2443⟩,⟨⟨Z569,Z3621,Z569,Z569⟩,⟨Z1271,Z4138,Z1271,Z1271⟩,Z1905,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3805,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1428,(R Z2086 u43 43),(R u120 Z2792 120)⟩⟩,⟨⟨⟨Z190,(R (R Z3237 u59 59) u61 61),Z190,Z190⟩,⟨(R Z976 u52 52),Z3944,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1627 96),(R Z2328 u125 125)⟩,⟨⟨Z425,Z3479,Z425,Z425⟩,⟨(R u7 Z1120 7),Z4034,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1795 u115 115),Z2474⟩,⟨⟨Z609,Z3661,Z609,Z609⟩,⟨Z1306,Z4167,Z1306,Z1306⟩,(R u70 Z1950 70),Z2693⟩,⟨⟨(R u96 Z781 96),Z3841,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1462,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3323,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1002,Z3966,Z1002,Z1002⟩,(R u1 Z1659 1),Z2374⟩,⟨⟨Z460,Z3515,Z460,Z460⟩,⟨(R u71 Z1156 71),Z4058,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1836,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u6 Z644 6),Z3706,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u91 Z1370 91) u123 123),(R u71 Z1991 71),Z2736⟩,⟨⟨(R u65 Z830 65),Z3878,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,(R u107 Z2214 107),(R u120 Z2904 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3078 u44 44) u52 52) u58 58),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,Z3906,Z878,Z878⟩,Z1534,Z2264⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3384,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),Z3994,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1710,(R u107 Z2415 107)⟩,⟨⟨Z539,Z3585,Z539,Z539⟩,⟨(R Z1237 u27 27),Z4112,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1879,Z2570⟩,⟨⟨(R u7 Z700 7),Z3778,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1410 91),(R u120 Z2045 120),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z926 91),Z3930,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1575,Z2304⟩,⟨⟨(R u1 Z382 1),Z3439,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1093 70),Z4016,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1743,(R (R Z2456 u44 44) u46 46)⟩,⟨⟨Z577,Z3641,Z577,Z577⟩,⟨Z1277,Z4144,Z1277,Z1277⟩,(R u6 Z1918 6),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z739,Z3813,Z739,Z739⟩,Z1434,(R u121 Z2100 121),Z2797⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z984,Z3948,Z984,Z984⟩,(R (R u96 Z1636 96) u128 128),Z2359⟩,⟨⟨Z434,Z3488,Z434,Z434⟩,⟨(R u7 Z1127 7),Z4040,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1806,Z2483⟩,⟨⟨Z616,Z3668,Z616,Z616⟩,(R Z1317 u122 122),(R u7 Z1962 7),Z2703⟩,⟨⟨(R u1 Z795 1),Z3860,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1476 u125 125),Z2158,Z2846⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3331,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1017,Z3974,Z1017,Z1017⟩,(R u65 Z1675 65),Z2381⟩,⟨⟨Z469,Z3522,Z469,Z469⟩,⟨(R (R Z1187 u32 32) u56 56),Z4078,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1846,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z661 70),Z3712,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u91 Z1374 91) u123 123),(R u71 Z1999 71),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z837 65),Z3882,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1509 96),(R (R u107 Z2221 107) u123 123),(R (R u120 Z2909 120) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446800 ok2446800)
