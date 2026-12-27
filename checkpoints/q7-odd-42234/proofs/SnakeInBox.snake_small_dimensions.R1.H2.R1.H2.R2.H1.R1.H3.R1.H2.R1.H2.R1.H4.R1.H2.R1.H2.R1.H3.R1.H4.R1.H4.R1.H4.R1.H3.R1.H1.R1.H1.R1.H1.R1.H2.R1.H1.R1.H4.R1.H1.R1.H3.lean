import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140753461969072) (lf 155653) (lf 155653)) (node (lf 6644080675) (lf 3441003) (lf 6644080675) (lf 6644080675)) (lf 4228259873) (lf 9150593986187843141784)) (node (node (lf 647175) (lf 140754602934462) (lf 647175) (lf 647175)) (node (lf 1400875) (lf 15435874309) (lf 1400875) (lf 1400875)) (lf 1646665) (lf 9298167940976811278492)) (node (node (lf 47830836387863) (lf 3391773) (lf 47830836387863) (lf 47830836387863)) (node (lf 11215841098488869093392) (lf 17046839422) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14832771277) (lf 141302345474257)) (node (node (lf 1286173) (lf 3162439) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 126458870415456) (lf 32439015923739) (lf 32439015923739)) (lf 1531274456545771588) (lf 15638012073))) (node (node (node (lf 1089541) (lf 206716307046456) (lf 1089541) (lf 1089541)) (node (lf 10773096719422698307588) (lf 3252619) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 97322144410151951708749891) (lf 121510733373595)) (node (node (lf 139273) (lf 3195139) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 11275395112) (lf 129205167022243) (lf 129205167022243)) (lf 128107132035271) (lf 69825364451407)) (node (node (lf 31337759301653) (lf 3227943) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825623061) (lf 117659019165736) (lf 3825623061) (lf 3825623061)) (lf 14966989007) (lf 15637979301)) (node (node (lf 10805813397) (lf 3227987) (lf 10805813397) (lf 10805813397)) (lf 102816351084699) (lf 972894631594852500) (lf 15973834954))) (node (node (node (lf 1368199) (lf 8523833451) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 3539325) (lf 127005338443943) (lf 127005338443943)) (lf 13758931139) (lf 68725718605909)) (node (node (lf 3422773267) (lf 3227913) (lf 3422773267) (lf 3422773267)) (node (lf 11879686315) (lf 15704580202) (lf 11879686315) (lf 11879686315)) (lf 58829979607107) (lf 122610245099727)) (node (node (lf 119309428007061) (lf 3309873) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819308695) (lf 138550948364346) (lf 12819308695) (lf 12819308695)) (lf 123709085573321) (lf 13208364209366475784230)) (node (node (lf 6375596055) (lf 3490139) (lf 6375596055) (lf 6375596055)) (lf 1024061) (lf 122610110881943) (lf 69826438291503))) (node (node (node (lf 368669) (lf 140754468700348) (lf 368669) (lf 368669)) (node (lf 57727112224777) (lf 10200743941) (lf 57727112224777) (lf 57727112224777)) (lf 98531217785703672605851654) (lf 123709890977949)) (node (node (lf 46731190509587) (lf 3277077) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449468967) (lf 14228267092) (lf 7449468967) (lf 7449468967)) (lf 1053962173398221003) (lf 1585320401457348688)) (node (node (lf 10404369013426501148690) (lf 3375425) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8120639513) (lf 136353669906516) (lf 8120639513) (lf 8120639513)) (lf 6107586579) (lf 1621361843598065704)) (node (node (lf 53328528793625) (lf 3473761) (lf 53328528793625) (lf 53328528793625)) (lf 8523341855) (lf 136903762043081) (lf 140203773485263)))) (node (node (node (node (lf 548871) (lf 1007699) (lf 548871) (lf 548871)) (node (lf 6644129827) (lf 3309933) (lf 6644129827) (lf 6644129827)) (lf 1441185969646010400) (lf 52233044189211)) (node (node (lf 9961593105864873607174) (lf 17249067261) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 16643981317) (lf 58827831861283) (lf 58827831861283)) (lf 57729796874309) (lf 53332690034775)) (node (node (lf 118207768879251) (lf 3211553) (lf 118207768879251) (lf 118207768879251)) (node (lf 797232803100295312) (lf 116558433779736) (lf 797232803100295312) (lf 797232803100295312)) (lf 5436465227) (lf 9445746397716005191888)) (node (node (lf 6241361947) (lf 3408201) (lf 6241361947) (lf 6241361947)) (node (lf 94905178124558541550600218) (lf 139653010145376) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1531274456545656852) (lf 136904835670185))) (node (node (node (lf 565253) (lf 141303956054201) (lf 565253) (lf 565253)) (node (lf 774711505958748292) (lf 3449251) (lf 774711505958748292) (lf 774711505958748292)) (lf 13624729795) (lf 999920078253867210)) (node (node (lf 1187977) (lf 3260675) (lf 1187977) (lf 1187977)) (node (lf 1053944578930204834) (lf 13422878792) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 128107132035269) (lf 105784551419033653416149022)) (node (node (lf 10330428896601853558792) (lf 3408169) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825508373) (lf 128654135607336) (lf 3825508373) (lf 3825508373)) (lf 16040714443) (lf 15570862244)) (node (node (lf 14832345237) (lf 3473749) (lf 14832345237) (lf 14832345237)) (lf 846779546229620890) (lf 52232641470535) (lf 130857655943338))) (node (node (node (lf 79791760533807327459983364) (lf 8255266875) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503515811) (lf 3441023) (lf 15503515811) (lf 15503515811)) (lf 14295867589) (lf 53332555767885)) (node (node (lf 12013707411) (lf 3260685) (lf 12013707411) (lf 12013707411)) (node (lf 12685025453) (lf 16912539772) (lf 12685025453) (lf 12685025453)) (lf 113813212455107) (lf 140202699612319)) (node (node (lf 7969822190145161576596) (lf 3473717) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819161239) (lf 119860189937736) (lf 12819161239) (lf 12819161239)) (lf 15101206733) (lf 131407143297191)) (node (node (lf 10805829783) (lf 3244381) (lf 10805829783) (lf 10805829783)) (lf 8389107741) (lf 999917878962176198) (lf 16040943847))) (node (node (node (lf 1286289) (lf 69826438225983) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582280) (lf 12482723845) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 118211393167559) (lf 139103053766861)) (node (node (lf 5704458261) (lf 3227927) (lf 5704458261) (lf 5704458261)) (node (lf 12819243183) (lf 14630920282) (lf 12819243183) (lf 12819243183)) (lf 5167996997) (lf 1585320401323032608)) (node (node (lf 102814874558611) (lf 3506497) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279021593) (lf 123159664394326) (lf 66524279021593) (lf 66524279021593)) (lf 14295916739) (lf 15638257833)) (node (node (lf 6509830169) (lf 3309923) (lf 6509830169) (lf 6509830169)) (lf 12819325103) (lf 136904298930389) (lf 9372022478413690945710)))) (node (node (node (node (lf 9518817198302440767492) (lf 679987) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013838499) (lf 3342703) (lf 12013838499) (lf 12013838499)) (lf 1597507) (lf 104576584825608357357961242)) (node (node (lf 1302663) (lf 17249067233) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 17046683653) (lf 102816082665643) (lf 102816082665643)) (lf 12101532526851584983048) (lf 53332690001999)) (node (node (lf 10671546515) (lf 3457315) (lf 10671546515) (lf 10671546515)) (node (lf 417811) (lf 126454038577176) (lf 417811) (lf 417811)) (lf 5302214727) (lf 9445746397715736690848)) (node (node (lf 4093878293) (lf 3539273) (lf 4093878293) (lf 4093878293)) (node (lf 105016045559979) (lf 139653412798566) (lf 105016045559979) (lf 105016045559979)) (lf 121510330785941) (lf 7449960491))) (node (node (node (lf 1613957) (lf 140754200232120) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 3187075) (lf 56628003266595) (lf 56628003266595)) (lf 1613893) (lf 990912328639266970)) (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 14362402902) (lf 3020251173) (lf 3020251173)) (lf 8560226109437932765320) (lf 123710025195727)) (node (node (lf 101715094462613) (lf 3522857) (lf 101715094462613) (lf 101715094462613)) (node (lf 1387141674337452052) (lf 109963645616186) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 8781650092566125297862) (lf 61029942616163)) (node (node (lf 2214846491) (lf 3408215) (lf 2214846491) (lf 2214846491)) (lf 8389107771) (lf 12617996332616565440534) (lf 200119438377004))) (node (node (node (lf 7379382255801213173892) (lf 68727731888189) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 57349) (lf 26940786663461) (lf 26940786663461)) (lf 56629748359235) (lf 68725987057693)) (node (node (lf 14161207443) (lf 3211535) (lf 14161207443) (lf 14161207443)) (node (lf 3288719403) (lf 10201735192) (lf 3288719403) (lf 3288719403)) (lf 129206375243971) (lf 9371954918371161129118)) (node (node (lf 1269787) (lf 3391803) (lf 1269787) (lf 1269787)) (node (lf 104465954029718) (lf 136352864600136) (lf 104465954029718) (lf 104465954029718)) (lf 5839167571) (lf 127558852591782)) (node (node (lf 12819095707) (lf 3211615) (lf 12819095707) (lf 12819095707)) (lf 138551150198956) (lf 999917328870719638) (lf 17114718439))) (node (node (node (lf 1417373) (lf 1720444884026638398) (lf 1417373) (lf 1417373)) (node (lf 92919941079177) (lf 14227767301) (lf 92919941079177) (lf 92919941079177)) (lf 127007486173379) (lf 123709890928797)) (node (node (lf 117108525670547) (lf 3424537) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452267) (lf 15436226662) (lf 16040452267) (lf 16040452267)) (lf 663629) (lf 123710025212065)) (node (node (lf 120407194820755) (lf 3391811) (lf 120407194820755) (lf 120407194820755)) (node (lf 136901614182553) (lf 138552827412566) (lf 136901614182553) (lf 136901614182553)) (lf 14430134419) (lf 136904835915977)) (node (node (lf 123705863938201) (lf 3457383) (lf 123705863938201) (lf 123705863938201)) (lf 140200551866527) (lf 136903762026649) (lf 17248936113)))) (node (node (node (node (lf 1335443) (lf 2039929) (lf 1335443) (lf 1335443)) (node (lf 801734203301724323) (lf 3424627) (lf 801734203301724323) (lf 801734203301724323)) (lf 6644342851) (lf 122610379350219)) (node (node (lf 1695903) (lf 17249018081) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 1187975) (lf 129205167038635) (lf 129205167038635)) (lf 119310502125765) (lf 69825498701855)) (node (node (lf 7895918115861830975622) (lf 3227941) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466531) (lf 139648178307096) (lf 1466531) (lf 1466531)) (lf 7449731143) (lf 6913024035)) (node (node (lf 10805813403) (lf 3178833) (lf 10805813403) (lf 10805813403)) (node (lf 103916399583387) (lf 138555109113976) (lf 103916399583387) (lf 103916399583387)) (lf 121510330671253) (lf 61030076801099))) (node (node (node (lf 319495) (lf 8523849851) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 3416479) (lf 96218610196643) (lf 96218610196643)) (lf 11953832472922519257092) (lf 53332555817037)) (node (node (lf 5570207763) (lf 3514795) (lf 5570207763) (lf 5570207763)) (node (lf 401453) (lf 15033491552) (lf 401453) (lf 401453)) (lf 1663051) (lf 140202833862871)) (node (node (lf 119307817394327) (lf 3260715) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819308723) (lf 123157785346106) (lf 12819308723) (lf 12819308723)) (lf 53331750395977) (lf 13208364209916567371846)) (node (node (lf 2080595991) (lf 3539287) (lf 2080595991) (lf 2080595991)) (lf 68723570860077) (lf 12617996332616565440534) (lf 61030076833839))) (node (node (node (lf 630801) (lf 17181941980) (lf 630801) (lf 630801)) (node (lf 57727649128487) (lf 139269) (lf 57727649128487) (lf 57727649128487)) (lf 47834057990211) (lf 105181121517887267174711324)) (node (node (lf 1220629) (lf 3326223) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 12483436602) (lf 3154468903) (lf 3154468903)) (lf 129207314800843) (lf 53332690051153)) (node (node (lf 50031738707987) (lf 3162431) (lf 50031738707987) (lf 50031738707987)) (node (lf 466969) (lf 119860995244116) (lf 466969) (lf 466969)) (lf 6107619411) (lf 66527500755017)) (node (node (lf 14966841503) (lf 3342687) (lf 14966841503) (lf 14966841503)) (lf 4228341807) (lf 119311441764505) (lf 17114718383))) (node (node (node (lf 253969) (lf 141304358756543) (lf 253969) (lf 253969)) (node (lf 97318121808009) (lf 14630469637) (lf 97318121808009) (lf 97318121808009)) (lf 8486430125394151096454) (lf 139103053717661)) (node (node (lf 954848892909928580) (lf 3162395) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8781505959783715651750) (lf 16644186232) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432139) (lf 141302345490641)) (node (node (lf 981871590655615122) (lf 3195205) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33539064487963) (lf 128657491050586) (lf 33539064487963) (lf 33539064487963)) (lf 1744981) (lf 1908937)) (node (node (lf 1335331) (lf 3228009) (lf 1335331) (lf 1335331)) (lf 4228358201) (lf 136903761928345) (lf 17248690353))))) (node (node (node (node (node (lf 286725) (lf 1153052362061512880) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 3457387) (lf 2886000675) (lf 2886000675)) (lf 4094107681) (lf 9150593986187708924056)) (node (node (lf 385055) (lf 1153061708313116862) (lf 385055) (lf 385055)) (node (lf 25841543503907) (lf 15436128358) (lf 25841543503907) (lf 25841543503907)) (lf 44535120453701) (lf 9298154428528259072156)) (node (node (lf 10256524826167014998022) (lf 3522845) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879702701) (lf 92369177608216) (lf 11879702701) (lf 11879702701)) (lf 14832738501) (lf 141302345474209)) (node (node (lf 2214830107) (lf 3227975) (lf 2214830107) (lf 2214830107)) (node (lf 67623924883483) (lf 128657893703776) (lf 67623924883483) (lf 67623924883483)) (lf 1531274456545771540) (lf 16712016073))) (node (node (node (lf 73733) (lf 206716307046456) (lf 73733) (lf 73733)) (node (lf 11342749859) (lf 3375481) (lf 11342749859) (lf 11342749859)) (lf 13356277955) (lf 122610245066907)) (node (node (lf 270353) (lf 3219847) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 12482723847) (lf 837765199746654370) (lf 837765199746654370)) (lf 114912455614601) (lf 69825364451359)) (node (node (lf 31338296188951) (lf 3260711) (lf 31338296188951) (lf 31338296188951)) (node (lf 4094058533) (lf 119858042454056) (lf 4094058533) (lf 4094058533)) (lf 16040730831) (lf 1900740)) (node (node (lf 12684894365) (lf 3375445) (lf 12684894365) (lf 12684894365)) (lf 855787295844221098) (lf 990909030104334484) (lf 15973834922))) (node (node (node (lf 1630343) (lf 8523833435) (lf 1630343) (lf 1630343)) (node (lf 15503532199) (lf 3359103) (lf 15503532199) (lf 15503532199)) (lf 14295802051) (lf 51133398294557)) (node (node (lf 5570256915) (lf 3178765) (lf 5570256915) (lf 5570256915)) (node (lf 11611234469) (lf 16643981319) (lf 11611234469) (lf 11611234469)) (lf 12175256455500821782594) (lf 140202699612375)) (node (node (lf 119309428072601) (lf 3375413) (lf 119309428072601) (lf 119309428072601)) (node (lf 12416508055) (lf 139650460008506) (lf 12416508055) (lf 12416508055)) (lf 14027448521) (lf 131407277777095)) (node (node (lf 6375858207) (lf 3539291) (lf 6375858207) (lf 6375858207)) (lf 8389107757) (lf 122609976631447) (lf 13503516619794991923246))) (node (node (node (lf 630813) (lf 2089087) (lf 630813) (lf 630813)) (node (lf 89462576903014139050622984) (lf 10201636888) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 98531217821735768159698950) (lf 121510733455565)) (node (node (lf 5704425491) (lf 3293461) (lf 5704425491) (lf 5704425491)) (node (lf 7449600047) (lf 14362001425) (lf 7449600047) (lf 7449600047)) (lf 1053962173263995074) (lf 1585320401457348640)) (node (node (lf 87421711769747) (lf 3408193) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825541145) (lf 138552693194836) (lf 3825541145) (lf 3825541145)) (lf 102157552558725185994768402) (lf 1908967)) (node (node (lf 6509830175) (lf 3490145) (lf 6509830175) (lf 6509830175)) (lf 69823216705583) (lf 119311441666201) (lf 140203773485231)))) (node (node (node (node (lf 286739) (lf 1007667) (lf 286739) (lf 286739)) (node (lf 87650737709102135901454371) (lf 3342701) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1441185969645944864) (lf 51133398278171)) (node (node (lf 1302673) (lf 141304359002337) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 16644087928) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12101532530700077023300) (lf 53332690034767)) (node (node (lf 10671562903) (lf 3277089) (lf 10671562903) (lf 10671562903)) (node (lf 1466419) (lf 117657945423896) (lf 1466419) (lf 1466419)) (lf 5436465223) (lf 8302034753247350751392)) (node (node (lf 2214830101) (lf 3424585) (lf 2214830101) (lf 2214830101)) (node (lf 94905178115550791936065562) (lf 128658296356966) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 121510599237843) (lf 1925227))) (node (node (node (lf 1122437) (lf 136904835801273) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 3473785) (lf 1368103) (lf 1368103)) (lf 14161600707) (lf 8191345281055680184474)) (node (node (lf 1319057) (lf 3285391) (lf 1319057) (lf 1319057)) (node (lf 1053944579064422562) (lf 14227767303) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128107668906181) (lf 105785658228184424664121374)) (node (node (lf 10330428900450345598984) (lf 3424553) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4093943829) (lf 136350717116456) (lf 4093943829) (lf 4093943829)) (lf 14966972615) (lf 1605796)) (node (node (lf 14832607389) (lf 3490133) (lf 14832607389) (lf 14832607389)) (lf 855786745484361882) (lf 52232641470487) (lf 8389484621))) (node (node (node (lf 79791760605864921497911300) (lf 8255135803) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15503581351) (lf 3473791) (lf 15503581351) (lf 15503581351)) (lf 7822338331541218279556) (lf 68725987057749)) (node (node (lf 14161191059) (lf 3293453) (lf 14161191059) (lf 14161191059)) (node (lf 12684992677) (lf 17046683655) (lf 12684992677) (lf 12684992677)) (lf 120410416455883) (lf 140202699579599)) (node (node (lf 7969822186296669536392) (lf 3506485) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104465954128038) (lf 123158724870216) (lf 104465954128038) (lf 104465954128038)) (lf 15101206729) (lf 130857454854342)) (node (node (lf 12819112095) (lf 3277149) (lf 12819112095) (lf 12819112095)) (lf 139100906021037) (lf 999917878962176150) (lf 17114718443))) (node (node (node (lf 1417361) (lf 1720444884832075870) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678565896) (lf 12483338298) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 127007486189767) (lf 139103053766813)) (node (node (lf 5704491029) (lf 3277079) (lf 5704491029) (lf 5704491029)) (node (lf 16040468655) (lf 15033171985) (lf 16040468655) (lf 16040468655)) (lf 630859) (lf 123710025212121)) (node (node (lf 120407060603027) (lf 3522881) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416524441) (lf 126458199326806) (lf 12416524441) (lf 12416524441)) (lf 14295916691) (lf 16712016103)) (node (node (lf 87046200935750735069642768) (lf 3359079) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12819325087) (lf 123709622493337) (lf 17248936169)))) (node (node (node (node (lf 1204359) (lf 1666398938913718322) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 3482023) (lf 11476983971) (lf 11476983971)) (lf 4765294659) (lf 104576584816600607743361050)) (node (node (lf 1433735) (lf 17249050873) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 17046741118) (lf 129204361732267) (lf 129204361732267)) (lf 12101532530700077023240) (lf 69825498701911)) (node (node (lf 118208171532435) (lf 3522851) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959840803) (lf 128653061865496) (lf 3959840803) (lf 3959840803)) (lf 6375989323) (lf 9445746396616225063072)) (node (node (lf 6241361941) (lf 3162443) (lf 6241361941) (lf 6241361941)) (node (lf 105016045559963) (lf 136355146301546) (lf 105016045559963) (lf 105016045559963)) (lf 121510599237829) (lf 7181459531))) (node (node (node (lf 1105927) (lf 136904768684216) (lf 1105927) (lf 1105927)) (node (lf 10846892702916925472774) (lf 3219847) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 46734143692867) (lf 999919527894007962)) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 14630469639) (lf 4094009387) (lf 4094009387)) (lf 8560262138234951729288) (lf 140202833862875)) (node (node (lf 119307280507029) (lf 3162411) (lf 119307280507029) (lf 119307280507029)) (node (lf 1387139474911428628) (lf 116560715481146) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 1712209) (lf 61029942616135)) (node (node (lf 2214846487) (lf 3424599) (lf 2214846487) (lf 2214846487)) (lf 4094124077) (lf 1540282755446358038) (lf 1957999))) (node (node (node (lf 7379454313395251101828) (lf 8389369917) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833174565) (lf 1105925) (lf 31338833174565) (lf 31338833174565)) (lf 47834058006599) (lf 68725718556749)) (node (node (lf 12013756563) (lf 3244303) (lf 12013756563) (lf 12013756563)) (node (lf 3288719399) (lf 11274616849) (lf 3288719399) (lf 3288719399)) (lf 129207314784459) (lf 9371954918370892693662)) (node (node (lf 50029725442067) (lf 3440955) (lf 50029725442067) (lf 50029725442067)) (node (lf 104465551376534) (lf 138551887888456) (lf 104465551376534) (lf 104465551376534)) (lf 6107603027) (lf 1071984270166769830)) (node (node (lf 14966579355) (lf 3244383) (lf 14966579355) (lf 14966579355)) (lf 138551150198940) (lf 123709622509781) (lf 16040911055))) (node (node (node (lf 1679517) (lf 14093884496544365527102) (lf 1679517) (lf 1679517)) (node (lf 101716705222823) (lf 14228168788) (lf 101716705222823) (lf 101716705222823)) (lf 127008023044291) (lf 139103322218701)) (node (node (lf 117108525703317) (lf 3473689) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 15704342545) (lf 12819226791) (lf 12819226791)) (lf 6241755205) (lf 123710025179345)) (node (node (lf 120409073901723) (lf 3457347) (lf 120409073901723) (lf 120409073901723)) (node (lf 136351858360472) (lf 139652339056726) (lf 136351858360472) (lf 136351858360472)) (lf 14698569923) (lf 136904835915945)) (node (node (lf 725166411895472272) (lf 3506535) (lf 725166411895472272) (lf 725166411895472272)) (lf 17114325167) (lf 136904298930377) (lf 17248886993)))) (node (node (node (node (lf 1597587) (lf 25233924200) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 3473779) (lf 1351717) (lf 1351717)) (lf 5033746499) (lf 122610379350171)) (node (node (lf 1695919) (lf 1157564759124410592) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 10200743943) (lf 102816082649251) (lf 102816082649251)) (lf 128106595147973) (lf 52232909938767)) (node (node (lf 1253401) (lf 3309861) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 102265856147496) (lf 1466515) (lf 1466515)) (lf 7449862223) (lf 7181459523)) (node (node (lf 10537361557) (lf 3211601) (lf 10537361557) (lf 10537361557)) (node (lf 105015911276715) (lf 139654620758136) (lf 105015911276715) (lf 105015911276715)) (lf 990910679573217476) (lf 61030076801067))) (node (node (node (lf 581639) (lf 8389615723) (lf 581639) (lf 581639)) (node (lf 11342766243) (lf 3441021) (lf 11342766243) (lf 11342766243)) (lf 11953868503918561476612) (lf 68725987057755)) (node (node (lf 1812127763) (lf 3547567) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 15435874311) (lf 4094009381) (lf 4094009381)) (lf 58829979623499) (lf 123710025162911)) (node (node (lf 101715094462601) (lf 3309867) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416606375) (lf 126456320278586) (lf 12416606375) (lf 12416606375)) (lf 12396576851988690042896) (lf 13208364209916567371814)) (node (node (lf 4228112411) (lf 3359067) (lf 4228112411) (lf 4228112411)) (lf 68723570860061) (lf 119311441748167) (lf 69826438324303))) (node (node (node (lf 237573) (lf 17181941948) (lf 237573) (lf 237573)) (node (lf 57728185999399) (lf 1187845) (lf 57728185999399) (lf 57728185999399)) (lf 56630687883331) (lf 123709890978005)) (node (node (lf 1677893651) (lf 3178773) (lf 1677893651) (lf 1677893651)) (node (lf 4228243499) (lf 13422362641) (lf 4228243499) (lf 4228243499)) (lf 129207314768067) (lf 53332690051105)) (node (node (lf 10404224882845128286226) (lf 3277119) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 991289) (lf 123159530176596) (lf 991289) (lf 991289)) (lf 5839151171) (lf 66527500754985)) (node (node (lf 8191210140627843104918) (lf 3375457) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341791) (lf 123709622509769) (lf 140203773485287))) (node (node (node (lf 385041) (lf 140203773386943) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 14630821978) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8486466154191170060422) (lf 9298167940976811344076)) (node (node (lf 954848893111279748) (lf 3195163) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1450033) (lf 16912449553) (lf 1450033) (lf 1450033)) (lf 13758980293) (lf 123710025113761)) (node (node (lf 981886983952629915) (lf 3227973) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33539064422427) (lf 136354072559706) (lf 33539064422427) (lf 33539064422427)) (lf 51132995624981) (lf 1908905)) (node (node (lf 2617548835) (lf 3309929) (lf 2617548835) (lf 2617548835)) (lf 4228358193) (lf 9150593986187843240136) (lf 140753462165712))))) (node (node (node (node (node (lf 155655) (lf 140753059315888) (lf 155655) (lf 155655)) (node (lf 3422871587) (lf 3178861) (lf 3422871587) (lf 3422871587)) (lf 4094042145) (lf 1794139)) (node (node (lf 647199) (lf 140203706269886) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 15704342533) (lf 58827831877675) (lf 58827831877675)) (lf 57729259987013) (lf 9298167940976408625308)) (node (node (lf 10256777031044682629126) (lf 3522847) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11879702697) (lf 102264782405656) (lf 11879702697) (lf 11879702697)) (lf 990906280989769924) (lf 141302345441489)) (node (node (lf 1946378261) (lf 3342663) (lf 1946378261) (lf 1946378261)) (node (lf 94905178124558541550665770) (lf 136354475212896) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1531270608053633044) (lf 16712016041))) (node (node (node (lf 172037) (lf 141303956185305) (lf 172037) (lf 172037)) (node (lf 11611185315) (lf 3408249) (lf 11611185315) (lf 11611185315)) (lf 13624713411) (lf 122610245001371)) (node (node (lf 401425) (lf 3227907) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 12483354682) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107668906183) (lf 69825364418639)) (node (node (lf 18143619751945) (lf 3309863) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094058517) (lf 123156577386536) (lf 4094058517) (lf 4094058517)) (lf 13893198023) (lf 1900708)) (node (node (lf 14832378013) (lf 3391829) (lf 14832378013) (lf 14832378013)) (lf 855787295844221082) (lf 990910679573102740) (lf 130857655943338))) (node (node (node (lf 40134926082057) (lf 8523833403) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745419427) (lf 3383707) (lf 11745419427) (lf 11745419427)) (lf 13758963909) (lf 68725718605901)) (node (node (lf 10134659219) (lf 3195149) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 16644104312) (lf 12684992683) (lf 12684992683)) (lf 12175328513094859710530) (lf 122610245099679)) (node (node (lf 6789122479188201341064) (lf 3391797) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819259543) (lf 116561655005256) (lf 12819259543) (lf 12819259543)) (lf 15101206735) (lf 131407277777063)) (node (node (lf 86441664369572614550798358) (lf 3178845) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8389107741) (lf 118211661586583) (lf 13503584176538449985582))) (node (node (node (lf 630829) (lf 69827243663455) (lf 630829) (lf 630829)) (node (lf 89464347826477860678582308) (lf 11274616837) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 118210990497987) (lf 139103053766869)) (node (node (lf 1946361877) (lf 3162391) (lf 1946361877) (lf 1946361877)) (node (lf 11879702699) (lf 14362484822) (lf 11879702699) (lf 11879702699)) (lf 1679437) (lf 12986944728738600452128)) (node (node (lf 102815008792731) (lf 3440961) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 139652204838996) (lf 8120639529) (lf 8120639529)) (lf 14430150867) (lf 16712016103)) (node (node (lf 2214830105) (lf 3514795) (lf 2214830105) (lf 2214830105)) (lf 69823216705567) (lf 136903762043033) (lf 140203773452495)))) (node (node (node (node (lf 548883) (lf 811091) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 3285391) (lf 11208532131) (lf 11208532131)) (lf 1441185969377509408) (lf 52232909905947)) (node (node (lf 1433745) (lf 17249067257) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 16912449541) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12101424440460528091144) (lf 69825498701915)) (node (node (lf 118208171548823) (lf 3326241) (lf 118208171548823) (lf 118208171548823)) (node (lf 483379) (lf 119856968712216) (lf 483379) (lf 483379)) (lf 6376005711) (lf 9445746397716005191840)) (node (node (lf 4093911069) (lf 3457353) (lf 4093911069) (lf 4093911069)) (node (lf 94905178124557991190806554) (lf 136354877866086) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 119311307530437) (lf 7449960547))) (node (node (node (lf 1220741) (lf 140754200363224) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 3506553) (lf 56627600613411) (lf 56627600613411)) (lf 14161633475) (lf 999920078253867162)) (node (node (lf 1450129) (lf 3293443) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 14228185172) (lf 1417261) (lf 1417261)) (lf 8560262142083443769540) (lf 105785658223678075989245982)) (node (node (lf 10330428900450345582600) (lf 3457321) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11363464596172407341076) (lf 138549740404776) (lf 11363464596172407341076) (lf 11363464596172407341076)) (lf 16040714439) (lf 15570862244)) (node (node (lf 8117414157133615939732) (lf 3539285) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 52232641372183) (lf 8389484589))) (node (node (node (lf 110512261243017) (lf 2072701) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486285992611741450374) (lf 3506559) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1630279) (lf 53332555767837)) (node (node (lf 10403111059) (lf 3326221) (lf 10403111059) (lf 10403111059)) (node (lf 846773498580123812) (lf 17046757502) (lf 846773498580123812) (lf 846773498580123812)) (lf 129206509478091) (lf 140202699579551)) (node (node (lf 7969822190145161576584) (lf 3522869) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104465954128022) (lf 126457259802696) (lf 104465954128022) (lf 104465954128022)) (lf 8265082710607389065360) (lf 130857454854310)) (node (node (lf 14966595743) (lf 3342685) (lf 14966595743) (lf 14966595743)) (lf 139100906021021) (lf 972895731106496662) (lf 16040943823))) (node (node (node (lf 1679505) (lf 1720444884832075838) (lf 1679505) (lf 1679505)) (node (lf 97318121824421) (lf 13422362629) (lf 97318121824421) (lf 97318121824421)) (lf 127008023060679) (lf 123709890928845)) (node (node (lf 83418980732527781374738436) (lf 3375385) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 15033573472) (lf 11745452199) (lf 11745452199)) (lf 5436448837) (lf 123710025212113)) (node (node (lf 120409073885339) (lf 3547567) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622825) (lf 128657222615126) (lf 16711622825) (lf 16711622825)) (lf 14698602707) (lf 15638257865)) (node (node (lf 123705863954589) (lf 3408231) (lf 123705863954589) (lf 123705863954589)) (lf 17114325179) (lf 136903762026697) (lf 16040927441)))) (node (node (node (node (lf 1335431) (lf 1728691) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 3359091) (lf 12013854883) (lf 12013854883)) (lf 5033730115) (lf 104576584825607806998102042)) (node (node (lf 1695879) (lf 141304224751841) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 1187847) (lf 102815948431523) (lf 102815948431523)) (lf 12101532530700077006856) (lf 53332690001951)) (node (node (lf 14429642899) (lf 3178789) (lf 14429642899) (lf 14429642899)) (node (lf 3959840787) (lf 136349643374616) (lf 3959840787) (lf 3959840787)) (lf 7449731147) (lf 7181492323)) (node (node (lf 6241624093) (lf 3195211) (lf 6241624093) (lf 6241624093)) (node (lf 103916399648939) (lf 138554169589866) (lf 103916399648939) (lf 103916399648939)) (lf 121510599237781) (lf 7181459499))) (node (node (node (lf 73735) (lf 1153058409375531192) (lf 73735) (lf 73735)) (node (lf 10847144904496058220550) (lf 3375485) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 46734412128323) (lf 1810525)) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 368683) (lf 14630838362) (lf 368683) (lf 368683)) (lf 8560262142083443769480) (lf 123710025195679)) (node (node (lf 88520954929289) (lf 3195179) (lf 88520954929289) (lf 88520954929289)) (node (lf 1387141673934684180) (lf 117660227125306) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 53331750412365) (lf 61029808365639)) (node (node (lf 4228128799) (lf 3473751) (lf 4228128799) (lf 4228128799)) (lf 4094124061) (lf 1540278906820018198) (lf 69826438324327))) (node (node (node (lf 237585) (lf 1711436586065559612) (lf 237585) (lf 237585)) (node (lf 22542605918217) (lf 1089543) (lf 22542605918217) (lf 22542605918217)) (lf 56630151028807) (lf 68725718556701)) (node (node (lf 14161240211) (lf 3260687) (lf 14161240211) (lf 14161240211)) (node (lf 4228259887) (lf 11275477032) (lf 4228259887) (lf 4228259887)) (lf 120410416439491) (lf 9371950412022486253726)) (node (node (lf 50031738724379) (lf 3506491) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515577) (lf 139651399532616) (lf 1515577) (lf 1515577)) (lf 5704933443) (lf 130857387475110)) (node (node (lf 12819095703) (lf 3277151) (lf 12819095703) (lf 12819095703)) (lf 138551150084252) (lf 119311441764553) (lf 16040911023))) (node (node (node (lf 1679533) (lf 141304358887647) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 14362001413) (lf 128105521160359) (lf 128105521160359)) (lf 127008023109831) (lf 139103322218653)) (node (node (lf 702645114753925252) (lf 3490073) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16040452263) (lf 15704662122) (lf 16040452263) (lf 16040452263)) (lf 630853) (lf 141302345490649)) (node (node (lf 120409073868947) (lf 3490115) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 123159932829786) (lf 1531963) (lf 1531963)) (lf 14698569875) (lf 128108608430249)) (node (node (lf 1008894837821505680) (lf 3539303) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 17114325151) (lf 123709622395033) (lf 17248886961)))) (node (node (node (node (lf 1597603) (lf 206716307046456) (lf 1597603) (lf 1597603)) (node (lf 2751766563) (lf 3506547) (lf 2751766563) (lf 2751766563)) (lf 5570617411) (lf 121510733439179)) (node (node (lf 927837191354318982) (lf 3162371) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 10201653272) (lf 129204361715875) (lf 129204361715875)) (lf 110514274869385) (lf 69825364451415)) (node (node (lf 18143619768341) (lf 3162407) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824099) (lf 109962437656616) (lf 12550824099) (lf 12550824099)) (lf 14027448523) (lf 7181459491)) (node (node (lf 12684861595) (lf 3342673) (lf 12684861595) (lf 12684861595)) (node (lf 105015911276699) (lf 139654889193596) (lf 105015911276699) (lf 105015911276699)) (lf 8117540287063797563540) (lf 109412288176132714901618730))) (node (node (node (lf 1122439) (lf 8389615707) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 3473789) (lf 127004935774371) (lf 127004935774371)) (lf 117111478853827) (lf 53332555816989)) (node (node (lf 3422740499) (lf 3383707) (lf 3422740499) (lf 3422740499)) (node (lf 368677) (lf 15436144742) (lf 368677) (lf 368677)) (lf 58829174300739) (lf 140202833862863)) (node (node (lf 119309428007063) (lf 3178801) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416606359) (lf 128655343566906) (lf 12416606359) (lf 12416606359)) (lf 12396644407632502292496) (lf 13208337187768711561254)) (node (node (lf 6375596059) (lf 3391835) (lf 6375596059) (lf 6375596059)) (lf 499757) (lf 119311441748119) (lf 69826438324271))) (node (node (node (lf 368645) (lf 140754468700348) (lf 368645) (lf 368645)) (node (lf 26940786647049) (lf 1089553) (lf 26940786647049) (lf 26940786647049)) (lf 56630687948871) (lf 123709890977997)) (node (node (lf 46730922074131) (lf 3195157) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468971) (lf 13422960712) (lf 7449468971) (lf 7449468971)) (lf 981897982156300482) (lf 53332689952801)) (node (node (lf 10404368998033204142098) (lf 3309887) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825541145) (lf 126458065109076) (lf 3825541145) (lf 3825541145)) (lf 5839151123) (lf 57731273269289)) (node (node (lf 1318945) (lf 3408225) (lf 1318945) (lf 1318945)) (lf 8523341883) (lf 136904298930391) (lf 131407411994831))) (node (node (node (lf 647185) (lf 140754603065566) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 15033171973) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8486466157489772093574) (lf 8265136760400524181660)) (node (node (lf 1237015) (lf 3244315) (lf 1237015) (lf 1237015)) (node (lf 3288719401) (lf 16912621692) (lf 3288719401) (lf 3288719401)) (lf 14832738507) (lf 123709890961617)) (node (node (lf 981886983818403986) (lf 3293509) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34638576115739) (lf 138553095848026) (lf 34638576115739) (lf 34638576115739)) (lf 46734814781461) (lf 16712016073)) (node (node (lf 2885984291) (lf 3359083) (lf 2885984291) (lf 2885984291)) (lf 4228358177) (lf 8265118743802991411352) (lf 140753462165680))))) (node (node (node (node (node (lf 286727) (lf 1007715) (lf 286727) (lf 286727)) (node (lf 3422904355) (lf 3195245) (lf 3422904355) (lf 3422904355)) (lf 1441185969646010416) (lf 52233044189259)) (node (node (lf 647215) (lf 141304359002361) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 15704563818) (lf 58827831894059) (lf 58827831894059)) (lf 57729796874311) (lf 1826911)) (node (node (lf 10268893331) (lf 3178785) (lf 10268893331) (lf 10268893331)) (node (lf 11879686313) (lf 109961363914776) (lf 11879686313) (lf 11879686313)) (lf 1695823) (lf 141302345441441)) (node (node (lf 4093878299) (lf 3375433) (lf 4093878299) (lf 4093878299)) (node (lf 94905178124558541550665754) (lf 138553498501216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 12544200348022960848916) (lf 15638012073))) (node (node (node (lf 303109) (lf 141303956185273) (lf 303109) (lf 303109)) (node (lf 11611218085) (lf 3424633) (lf 11611218085) (lf 11611218085)) (lf 14161584323) (lf 120410684874907)) (node (node (lf 663569) (lf 3252619) (lf 663569) (lf 663569)) (node (lf 1053944579064430763) (lf 13422362631) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119311039013061) (lf 69825364418591)) (node (node (lf 10330428900450345598996) (lf 3375401) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4094107685) (lf 126455112319016) (lf 4094107685) (lf 4094107685)) (lf 14966972619) (lf 15570862244)) (node (node (lf 12684861589) (lf 3424597) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 1761367) (lf 15772237994))) (node (node (node (lf 79790579942186610048679940) (lf 8255266907) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338427555) (lf 3408255) (lf 127005338427555) (lf 127005338427555)) (lf 14295834821) (lf 68725718605853)) (node (node (lf 10403094675) (lf 3244301) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 16912449543) (lf 11879686309) (lf 11879686309)) (lf 12175328519692063703115) (lf 140202699612367)) (node (node (lf 7969714099905612644488) (lf 3424565) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12013854871) (lf 117661166649416) (lf 12013854871) (lf 12013854871)) (lf 123709085556937) (lf 128108608413863)) (node (node (lf 10805829787) (lf 3195229) (lf 10805829787) (lf 10805829787)) (lf 8389107757) (lf 122609976533143) (lf 13503584176538181550126))) (node (node (node (lf 9887797121271134814212) (lf 69827243663423) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826474012186542088) (lf 11275378728) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127007083520195) (lf 121510733455517)) (node (node (lf 46731190542357) (lf 3211543) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 14630469649) (lf 11879702695) (lf 11879702695)) (lf 5436448843) (lf 1585320401457250336)) (node (node (lf 120407194837147) (lf 3473729) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639513) (lf 119861129461846) (lf 8120639513) (lf 8120639513)) (lf 14698586323) (lf 15638257865)) (node (node (lf 6509830173) (lf 3260771) (lf 6509830173) (lf 6509830173)) (lf 11732696719070832476190) (lf 123709622493385) (lf 140203773452463)))) (node (node (node (node (lf 548899) (lf 811059) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 3309935) (lf 11476967587) (lf 11476967587)) (lf 1441184869865881632) (lf 104576584825608357357961290)) (node (node (lf 1695889) (lf 141304358969569) (lf 1695889) (lf 1695889)) (node (lf 10994736881380318609451) (lf 16912523388) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 99135754491495030974873608) (lf 53332690034719)) (node (node (lf 14429659287) (lf 3359011) (lf 14429659287) (lf 14429659287)) (node (lf 417827) (lf 123155503644696) (lf 417827) (lf 417827)) (lf 7449747535) (lf 9445746397716005126304)) (node (node (lf 6241394717) (lf 3490121) (lf 6241394717) (lf 6241394717)) (node (lf 105016045559987) (lf 138553901154406) (lf 105016045559987) (lf 105016045559987)) (lf 121510330785989) (lf 7449960523))) (node (node (node (lf 1351813) (lf 140754200363192) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 3539321) (lf 56628003282983) (lf 56628003282983)) (lf 945866985711370435) (lf 999920078253801626)) (node (node (lf 1712273) (lf 3326211) (lf 1712273) (lf 1712273)) (node (lf 3288703019) (lf 14362001415) (lf 3288703019) (lf 3288703019)) (lf 7969930299079227113608) (lf 123710025195735)) (node (node (lf 88520954929301) (lf 3506473) (lf 88520954929301) (lf 88520954929301)) (node (lf 1387141674337452068) (lf 139649252048936) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 16040845519) (lf 1892455)) (node (node (lf 1302559) (lf 3359063) (lf 1302559) (lf 1302559)) (lf 499771) (lf 1540282755446358086) (lf 200118230417452))) (node (node (node (lf 6198790635083801870468) (lf 8389615709) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 3539327) (lf 1384489) (lf 1384489)) (lf 47833655337027) (lf 68725987057741)) (node (node (lf 12013723795) (lf 3162383) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 10200743953) (lf 1433647) (lf 1433647)) (lf 120410282221763) (lf 8265145767599913156766)) (node (node (lf 7969822190145161560200) (lf 3359035) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101167016493206) (lf 128656283091016) (lf 101167016493206) (lf 101167016493206)) (lf 1728595) (lf 1071984270166769830)) (node (node (lf 10671579287) (lf 3162463) (lf 10671579287) (lf 10671579287)) (lf 103916332482716) (lf 999917878962077846) (lf 16040943791))) (node (node (node (lf 1417349) (lf 1720444884831944766) (lf 1417349) (lf 1417349)) (node (lf 101716168335525) (lf 13422862408) (lf 101716168335525) (lf 101716168335525)) (lf 118211393151171) (lf 139103322218709)) (node (node (lf 117108257235091) (lf 3408153) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 15435874321) (lf 12819226795) (lf 12819226795)) (lf 6241787981) (lf 141302345490653)) (node (node (lf 102815008776339) (lf 3359043) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622809) (lf 136353804124246) (lf 16711622809) (lf 16711622809)) (lf 14430134467) (lf 15638257833)) (node (node (lf 123705863954585) (lf 3424615) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866543) (lf 119311307448473) (lf 17248936145)))) (node (node (node (node (lf 1597575) (lf 1720498) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 3391859) (lf 12013887651) (lf 12013887651)) (lf 5570601027) (lf 122610379350227)) (node (node (lf 1433759) (lf 17249050849) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 1105937) (lf 129204227498147) (lf 129204227498147)) (lf 114912455614661) (lf 69825498701903)) (node (node (lf 14429708439) (lf 3195173) (lf 14429708439) (lf 14429708439)) (node (lf 1532083) (lf 138548666662936) (lf 1532083) (lf 1532083)) (lf 6375989319) (lf 6913024067)) (node (node (lf 85837127663781805736280084) (lf 3342667) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399648923) (lf 139653681234026) (lf 103916399648923) (lf 103916399648923)) (lf 119311307415701) (lf 7181262891))) (node (node (node (lf 188423) (lf 1153058409375531192) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 3391869) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 46734412161093) (lf 53332555817045)) (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 15033171975) (lf 3288703013) (lf 3288703013)) (lf 8560262142083443753096) (lf 123710025162959)) (node (node (lf 101715631349911) (lf 3244331) (lf 101715631349911) (lf 101715631349911)) (node (lf 1387141674337337364) (lf 119859250413626) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 53331750412361) (lf 61029808136231)) (node (node (lf 6375612447) (lf 3490135) (lf 6375612447) (lf 6375612447)) (lf 8389107771) (lf 1540282755446259734) (lf 61030076833871))) (node (node (node (lf 368657) (lf 141304224522429) (lf 368657) (lf 368657)) (node (lf 26940786663433) (lf 1106053) (lf 26940786663433) (lf 26940786663433)) (lf 56630687899719) (lf 105180088500219139439820828)) (node (node (lf 7748434236364146507923) (lf 3293455) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449485359) (lf 12482723857) (lf 7449485359) (lf 7449485359)) (lf 129206509461699) (lf 1843297)) (node (node (lf 50031738740763) (lf 3522875) (lf 50031738740763) (lf 50031738740763)) (node (lf 466985) (lf 117661971955796) (lf 466985) (lf 466985)) (lf 5704933395) (lf 1908841)) (node (node (lf 14966579351) (lf 3318163) (lf 14966579351) (lf 14966579351)) (lf 1564735) (lf 136903762043093) (lf 17114718415))) (node (node (node (lf 918828892453732484) (lf 141304358887615) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222821) (lf 14362386518) (lf 101716705222821) (lf 101716705222821)) (lf 7896134315035445444742) (lf 139103053717709)) (node (node (lf 954846693886673028) (lf 3522841) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16040583343) (lf 16643981329) (lf 16040583343) (lf 16040583343)) (lf 761933) (lf 123710025179297)) (node (node (lf 837756402579759250) (lf 3178821) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638710399003) (lf 126458467762266) (lf 34638710399003) (lf 34638710399003)) (lf 8043744303020015894674) (lf 2040041)) (node (node (lf 1008894837821472912) (lf 3211625) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1144019321196232862) (lf 136904298930329) (lf 15638077617)))) (node (node (node (node (lf 873787397950718084) (lf 25233924152) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3020234789) (lf 3539315) (lf 3020234789) (lf 3020234789)) (lf 6644359235) (lf 121510733439131)) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 11274616839) (lf 129205167055019) (lf 129205167055019)) (lf 119311039013063) (lf 52232909938719)) (node (node (lf 13745439023113) (lf 3211559) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824083) (lf 116559507521576) (lf 12550824083) (lf 12550824083)) (lf 14027448519) (lf 13060772241828601151522)) (node (node (lf 14832345243) (lf 3162451) (lf 14832345243) (lf 14832345243)) (lf 105015911211163) (lf 990910679573217428) (lf 131407411765419))) (node (node (node (lf 1237127) (lf 8389615675) (lf 1237127) (lf 1237127)) (node (lf 11745435815) (lf 3506557) (lf 11745435815) (lf 11745435815)) (lf 13490495683) (lf 51133398294605)) (node (node (lf 5570224147) (lf 3178761) (lf 5570224147) (lf 5570224147)) (node (lf 499757) (lf 15704342535) (lf 499757) (lf 499757)) (lf 58829979639883) (lf 140202833862815)) (node (node (lf 101715094446217) (lf 3211569) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819308711) (lf 136351925076026) (lf 12819308711) (lf 12819308711)) (lf 14027448525) (lf 13208364209916567142438)) (node (node (lf 4228112407) (lf 3440987) (lf 4228112407) (lf 4228112407)) (lf 499741) (lf 122610110881991) (lf 69826438291535))) (node (node (node (lf 630789) (lf 16980345020) (lf 630789) (lf 630789)) (node (lf 57727649128485) (lf 1187973) (lf 57727649128485) (lf 57727649128485)) (lf 98530627489893313900199942) (lf 139103322218715)) (node (node (lf 1946329107) (lf 3227925) (lf 1946329107) (lf 1946329107)) (node (lf 4228243495) (lf 14227767313) (lf 4228243495) (lf 4228243495)) (lf 1053955576194228418) (lf 53332555735073)) (node (node (lf 10404369013426366930962) (lf 3350935) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639529) (lf 128657088397396) (lf 8120639529) (lf 8120639529)) (lf 6107586627) (lf 66527500509225)) (node (node (lf 2214846489) (lf 3440993) (lf 2214846489) (lf 2214846489)) (lf 8523341871) (lf 123709622509721) (lf 131407411994799))) (node (node (node (lf 385031) (lf 140754603065534) (lf 385031) (lf 385031)) (node (lf 8560118009301034123400) (lf 15033475168) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8486466157489704943750) (lf 9298167940976811344028)) (node (node (lf 47830433718291) (lf 3277083) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288703017) (lf 17046683665) (lf 3288703017) (lf 3288703017)) (lf 14027432133) (lf 141302345474265)) (node (node (lf 981886983952621714) (lf 3342661) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638576050203) (lf 139652607492186) (lf 34638576050203) (lf 34638576050203)) (lf 51132995510293) (lf 16712016041)) (node (node (lf 3422855203) (lf 3391851) (lf 3422855203) (lf 3422855203)) (lf 4228325409) (lf 9150562459341049888920) (lf 130857454665904))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x26cc5148a4892731d5c3af8a6d08da1d421c1ca21130501760dc82d918520e0c1bd83810246017402d8a590006000452882591272057461f8a750ab230ac62088bd135e2854621808911a2228c49a828d188f1c544094c4588ae1242621c5590d3611742d74c41804e00944a1832c9857156416c822b14b2009c012800314a22a0411b8921114e234c044869b185a2a241968943128a22f445989af131230ac3b885af089a1d4261fc2d901fa017452c8027004a000c0008a510b4e041447388e911d6228c45388ab126a234c491828d011208dc38a87b7185a2a241968943128a252c45e88b3117227ac4c489ab187e30ae6158a6c987f178461f844d0e7130fe014802518761734538854f0b0930f62a98584987715942ea85cc987322dc5158820986f1f444014c2d804e00941968821181330244a24c2b8052008c616493984b20b6402e8a590006294447d88ff114622ac46888e7123e24e40448c2b051930d60f48a7d18671774618c76b185f22644164c2b8246009c012832d128622f44f58c2a985b124428584949857000c0008a51020a08dc22e87150f6e1ce2614c05d00b6000c000815b051623fc613ca0d1271309618683b7065d307e52289ea97c313f442c4bdd8aca175c2e54bd38a5a2f4a5ebc2a10f5127f652289fc97a70bdc04e4bcf911a21f21cbcbcf170620ec5c38bd310be0e5c60f8bd3179e2e0c4208b8910762e1c4238b7515da2ae453f83cd079601dc5eb862f0996305c4424bd7979e2e0c1cb8c1f10822e241c98884872f2f5c5f0839717b92f865e78b83108e2dd45eb8623102d2f5e5e78b8310822e2455c8aed108e2dd45ff83ef14fe2f5c40a8be118470a6c1d54bd7979e2e0c41d8b8710822e2453f8aed108e2dd45e98ab917fe0fbc42c88870d862da45c28ba1144a22cc4a28a23117a26bc343880b101218c442f83ad079a0f2c03b835b099e0cc406c85b301fa2f5c1d580d70536007a60fcbd3179e2e0c4208b8910762e1c60f887510b1307e5e98bcf170621045c4883b170e211c5ba8aed1572307c43b8c170a5218bc1c9885c984320541cb862c983f2f3c5c18841171220ec5c38c1d9112220260dc20f0e552f765e98bcf170620ec5ee4c1985220e9a60bc3f107de02725e9c317179e2e0c41d8b87108e2dd43348aed14fe19ac03b83cb17a6304c1d24bdf8b021134218842e97a72f4c5e78b8310762e1c4238b750cd22bb453f866b00ee0f2c4208b8915720fbc5ff8bdf182b0ea4609c61f102d30463eb888910f9302651c8a2497ef03a45874be3942627c25efc295073e2f843194bd3979e2e0c41d8b87108e2dd43348aed14fe19ac03b83cb10822e243108c0e979f2f3c5c48aed15722f4c14f8c11013a0fc46048b8717c61e7c405888510fe2ffc0eb8887170a2e8451288b3128a304c42f83ad17be0e5426e84fb17ee2e9a609cbcf17122bb455c8bd3053e304404e83f117c61e7c4428c09170e21fc0e98857180130466048b87179e2e245e98be305420a645768ab914fe133426b8077003e0f340b4831f181f0fb41d24bcf98122e1c5f18bd3053e0a8414c8aed157229fc4218bcf16ea136c26c84d317c2007c04e807702ea0c7c3358c0a98132f8c5e9829f05420a645768ab914fe20e441e8b8916ea136c26c84d317c2007c04e8077181205d418f83f1181b06ac1d24c0b874a07643164c0997c62f4c14f82a115da2ae453f8839107a2e245ba84db17fe007c603c1750c592f8e5f187a0980b2c3c2fc8b4a97eb16cc2c18be597ea26ba5f1ca7f15722f4c1508be317c22dd442187cb17112f8e5e98be30742205a5f1cbe517c618cc5ba88431712300e1f6888497cb2ae45768be517c618cc5ba884317122f341f88c01862e0e925f1cbe517a60a7c150829917c62dd4421883d17122e1c3d0887510b52f8e5768ab914fe18c45ff8b8910722e1c5f1866b00ed2ffe36486c701392f965f28bfb17112ff63e5887e97f71f2c3d04bf981c6160a5fbc35506992fd645e89a297e71cac391877f04512fc63ab872297df22f44d785ae97db1d5c4164beb8e762fa6115835297cf109c3954be597a60e64150829915da2ae453f883910862e1c5ba83cd00ee2f8e334863117c315d42b9801e97b719a403b4bd395722bb45ed8b8917a62f343d14bd397b62e245e98ab914fe0fc41d383ab063a0c7c00f87a717bf2bb453f84db09a22dd441e8b87079a0f2c03b4bdb97a62ae453f884316ea1e9c26d8bcf07522f5e18e831f003d2f3e41c8b87079a2f3a5e9caed15722f5c0ce8bd302e61e8c5e68b89179e1e9a5ebcbd702ea0c7c5ba83a310860fb45c44bd7957229fc5ed8bc5003e0c745eb4bdb97b605e40cf8b75107a2f7642f8b8697b72dd44218b8907e22f6618b83a297af0e8c3d181d115da2ae417b809d17ab14a43d34bd396ea210c5c48bd18f961e8a5e7caed14fe20e44218b8716ea0f2c2698076979b1f8c3f0809c979723445e4c067114623125e3c89d00212f1626d87a697870044033889d1462230a5e0c3cb10bd2efe26c86c70c512ef623685c89777004404488a1146623425dcc8d101112ede45a8a3a976b28545228a22976710943d04bb186d605325d7c56f0ae2007a5d6c23d0ea12eae08785cc9753090c3a84ba7865e2e9610d872a9747110c3954ba186b6207a5cfc4470e45) (ReplayFast.packedGroup 6 0x29a462888131286291450a4cbf997e326652d8a53110221fc35e86bf193132fe01380251116207c5468a251166251465f8a69062e0e941d68336997f009c6124cbd8d8213643194cbb8c96162265cc7d110fd32ce659881e996f11cc2e84cb5904232ce42a8cb1944a32be51c8a36995b207c652ca251166251419b494f94ea253c5448003024606e402d800114a2041447388a311f632940ad4ca98bae20ca652cca514ca32a46514cab8bae20c2654c027004a008c2ee830d06662514459892911322fb413344a18bba223c35c87110b96173c2b7851f105a128423c4c3d8052009461e4ca586da07a453e85dd113220c2651c1e914f932562b285cc929f048c0dc805b0002294408288e7114623ec4a7815a98531a34437494f861a253a490c5650ba61ae42e548ab9852099a11ac6c50ba1017601480251446289445e88b3148626942c28a710aca174c2e586870d723232001c123037203f4115805d14ca22ac11a8757000624846458a8906da0d3c18b882f14d220fc42281e9151a2a444458a7c9917202c4a74c898ace3292001ca650456016c001800114a20f5c16f8233123e228c47d815b06fa0ddc1a8836d1512009c5ffcc91065d248607e81b90246017445582350eae29941158027004a2ffc544836d06a20d3c1858317105e29a41d783371242250c54088bd0e9a290c3d9887710da2a425ffc0fd0372048c5ff830b0456016c52c800114a20d4c1868a6902b6316c1f688fb0a0e2a4445188d1103e022451182e119292ffe091894f804e0094649423594ca08ac0a88a5b14a6009c012823515120db41a783510616205418b8c6307ae29a41d78337128a22cc4c4894f15022484422884910962a445428a7907e62ffc616c4db0c65253e631802900461dcc5d4844d08ce1244536492180b629640138025000600045288337128622f44a789af070a0b64119891f1242228c45388fb11a605746218088846b009c0128c2d046a202c6444c2d80b6000c0008a5105be08cc48f88a311f6056c1be8377185908d6115805b000600045288c8b194608d448f88a311f60c340ad4ca3991620444108a23117a290c4f589af101e30fc6514ca783d229f443786870d3a29e4652c65b0c59328e185805b14b200045288353061a29a40ad83ed11f62a44451886d11a21f04044494d91762532650c77b0e49327e2ee8c2e993b1b0c4404c9b8d9a32663ec809c992f323c4d24c95917a290c4364c93866632464a28c8f9166248e512881e9157017409181b900b6000c0008a51020a239c47588a3115623ec491815b02ba08cc42582df05b20c346288943117a253c6264c8d90de2a42645c027004a32264108a25190f28e44a28332990b22e44d54c83935632064f2894a98ff262463eca39134931ee223872c98f315942e985cb0d721abc548884314f131de445885a98eb288c639ca45148531c64118c6f8e7231ae60f8a2298d31b0c2e84c418c762152615c4550e7124e64c68a13145501761158123037203f40148027004a0174620875704b224e46158a8918d631a4404880b0666252c45c89ab0b0a29c40f48a7d0bd220b4636c88f112a2a4441c8a8c98d3141c115805b14b2009c012800114a231a4534815b062e23ec1a988a307ae0fb44688a91011207a41708a7d10da290c45e8943066e0eb41e08a8d112a216a634cc51061a250c4a588bd1172253c4d581e9075e29f4634838498d7316c53481e9075e314453e8945129622cc45c89631356101c634c029004a0f5c1ee8a91111e220441686b30bd229e453885590b0930ae3ab822b0eb62a043a687b30f921f445428a91108230ac62c82df10da319e52188bd18cb288c40f4c6394a60084630c31b0632007a62cca5900062944044823711a6314e510892098571d6c540875704561d343e88a910f922a14420875f14da1d442358c5b14d2016c001800114a2021c3528237123e228c47d815d0ab20f7461549399882017409181b900b629640008a5114ea041447388e911d6228c45388ab11f6234c491815b02ba0c34628884b128622f44a7893901120b7c626c3af070924e6115893915121d5c0018a51010e08dc3ae8a6d03d217846178a7c92731d6c49c8a80988301741158123037203f402d8a59004e0094011800114a2314c620826b124e24a445e88b3148625146288a6902b60c5c62d88fb06a6141c45183d707da2344548808905c221b44058332988308ac02d8a590006000452882d31882316411b8c4d0112234445188fb02b6212c0ae4c4184561004169805b14b2000c0008a5118b208dc626808911a2228c47d815b061a10146208c5f870a317645e894e989b141c2028c5b14d20c346268c41100e202445e89af13d630fa62dc31718ae0d4a62cc05b0002247c45188fb02b605744258c4c98af296c52983eb07d2027262ac76d0fa21d4a629c05d024606e402d802700460004528810511ce228c47d815b02ba212c6288945116624a4626826a98a30c34627c027004a0cca626c30d080a310445e8401129e10141c24c4b94da30e62368c3a985330e44964381888e12da1bfc76510590dee248832d9172263a02ec1230372009c01282d918520dfc1c0837b00ba0cb44a288b312c6101a624c66f10b130fe22e85af0a361ce2615c7570e9a1d443d987d1089a2a442d788731307)) (q (ReplayFast.packedGroup 6 0x20442c2400180be29d400180fd00520094011837b14e2016c1eb8001152222d453e81e9025a23bc45989a50b1218dc64e8a78800303f40018a7500be016c0df83d714b2000452883df07ba29a40828317069a0db41a988e914ca08ac4538d2311a622f40448a431a3634dc6968a809a6f0c5c1a98a53004209245d785cd0e8e20b245aca5b14a61ae42e7882d110221f45e987430396128202dc37b14e2336c53688b514fa20b43ab8c350052009401189a3134a22f445989bb11de26240968491092a077422685330b9e173438986870d5e153c31a805a916b00a4012802303d204b447788f1116622d44d289650b12102431a864b075a21745464d35951a26ac1e088b912960cda1bdc027004a008c2b28bdd0b9a1a1c69988b711e6252409681e914fa2484548837b07fa0cda699c82d0eae15942e6844d0052008c4c6849119b629b21bdc44d06f534c6211847886f720b43ab80290046336c1bd405f94ea03f402f8d310bba175c4148a7d14e20f5c0148025004607a409688ef116626942c4864b151a221c54883dd198629a2698ca7501fa00a401280231a622a44447888714fa2a340f4812d11de23c445988b5134a277c6998bdd197629c2699c6870d861b8c31d8a789a63017c0df83d714ea03f45298a590042000452883dd07be29a40828317069a23a41a9836d114e08ac53288d31a46022445e8d1b148634b45408249175e205a696c7bf10d5017e53a8029004a008c02f85dd0bae29f46968a7080bf0094011805f1522223c4438a7d151a07a409688f1116a2594697c3c10811017e02f8a7119a200a401280231a5b07a409688ef116626942c4864b19d3224c5464c3580520094674405f94ea03f45298025004615945ee85cd0d0e14ac696805f025a07a453e86ef0b36108c61a847880bf017c4764d2d8d0e1594012802310de290c45e88ed025a07a453e86ef1a57111c2cd4d2982ea0eaa498c931145d349e3ab88049a4b152c692493184ce22ec4984d25903a288c51388bd116a290c4b2886d081a1ecc17d87790ffd24ae514892a9a371a1c3508d1b0b95348e01380250046249c4a1826307f60cda690c3371a3f2edc42a4d1d99e60cda02dc61114f1000e001805b06b2202c01380250046321e0968c8711dd346e2b68a789a3301dc224872a80b7000c68c805a976f2edc4a34d1987ae05441ac8cff075a0ddc6008a689a2f1dfc5324cf78c9633dc66748a3976e269a02dc1b90006016c4514d1586ba29943bf882e9a2717b4688c77d1065016e1ac805a9a1b333c538405b99fe016c6868a909a1f090c3a64d0d82a20eb460783af14d1303e18b8c0e80b7008c012812d11da22f452188f1116a259402d840c9a171a4c437405b80b629640008a5110de21b4352869d05ae3262684c6cb1a0f1f9443e4d0588da1d2a681c86b1a0331cc4ed4cff804e0094011812d066e33d667688ee993721fc64d88809147016c0dc800114a2041447388a311f6056c0018cf499fb0bcc04e4cfb934e1ba467cc8b513bd33d61ac8cf499ef26ac42a88b9147d33d60128023025a23bc459894518a133ce676896299df23d445c8cee99e31a5c373850f8a1e21aa677ca2d103d33b651c894499d71d644104ce98b0a30f42a78a7919cf1abc2e54ce58a96338e3c3880499c328b466fc9e511e90dee4378a6d06f6293266ecc1f13b5336e3c1882c99b311b42e74cd78f6a1d0266ac8b5144d334e49e88f9946223e2664ca2714522592653c86f0a3621b264cc08902ba2344645ca3311f5253e63a886e824716bc28c886a80bf22f4521886e8007253c001812302a207a453e805f1932322c5444c99993233546648ca7152132664058027004a3264548883906662a3444a8cd299ab2a3441f883914d20fb45484ca7908a210c4208a6914f22a1462b865f0d621364317405f83d2253c001812301fa017c20083fd07ae29f401380250046329c40f8a89066e251466988b3111e24a4548826307ba2994534836d19870c5c1a64ca7804e0094652405f80be07a453e894f0006048c0138025194e2a246618a8d19a2334c1e0833699a7009c0118945129622cc45c89291356333c53885e9106220b41b6875704ce2992668c89914f9333e01480251989330e0138025112a33245488cc3066e33361d6885a9997115c1218a809993296c52983f307ea331c04e4ca780be07a453e812314b6294c0138025194e2a441f683f307ea29a404e8cc7151a0ec46564cc78d7a30425e6c89710b116ae224807680bf253c07e81510246000c0f48a7d179a2a440dc805f00b629640148027004a29446538a89198e2a341e08337128625144a3894b117a22cc45a88b91486258c51d89ab10da21bc20388550b561a9434e82d70b0a022432b88cf14622712663c0fd179a2a44013802519860cdc19983ad075e0c2c1d28a68998722540148025129622e44d58cc314ca0db441885e914e233162a885849987252c45c89ab128a22cc4948943117a290c44a8029004e009401182670eae21bc41685ab0bd233062c28a70994f253c09181510052009440f8a23144a22f44598a43134a21bc2d5869d0b0a29e45388567194d32664478c98997f22dc4964c5b911621625e6ccbf1512223c52d8a53110221fc35986bd0d7e29e404e8bcd0ab21f9c17a8a8515020d4c62d87150616) (ReplayFast.packedGroup 6 0x1bec53a898f125a34f65388ccf134a34964598d17944a2e82496c05f131e009c012892d07f62074643ca2511662514643492d8002298402680fd1a8205340a581a1125a0004530804d1a2d24b64c7835b14b607d404c892c9a2f152c69e46fb94b6294c07e800114c2178c0268d41029a052c0d080211a2e03e42b885cd08d2172c0e6809d019207744c7805f06b607d467386fb0d7229e454888431a8634946a2c3d70699350e3ab830510060bd413f4d17800229840268d410002298407e85e3029a15942e581cd131e30e45408c3b089a052c0d08a5b06b607d437d8d169a8300041b58a609a7f201417587fa993b088c3924c9391662774371405f931e0d6c02f4baf94a6008440a8baf191f08ec1a74c5998b22a04121847318c60d3a62cc75918b132365248cd510353166014802318b13116509898c916f31143ac88b698b3124445bc98d116e28ac40d4c578d6e11a42e743fb86b6263a02fc98f004e0094649898f07f629c4647805e98971f4c3a543fb87f6263c07e8027004a312c53a881f1446289445e88b314862514199833718a20c2c534834d07ae0fb454883c11a1632745464c4b931e000453080fd0bb215942e685cb0a5624b664880fd18ad0fee4c7800114c2009c012802306d629946258a75103e288c5128a2b117a22cc45b89af148625144968333066e20441e08a8d112e222453e8a910d26342c4358c8d0b5e06fc1ef83fb0eb6146462c4c4b931e000453080fd0bb2159462585cb0d0e323268bc98f01fa009c0128d3d103a288c51288bd116627ac4a283330616203c68b4d3d8eae0e02646c98f01fa009c0128023103a288c5128a2b117a22cc45b8a43128a24b41998c5104ce0c2c534822b06a60f5c1f68c8c9a7709241a74d378d121b8a68dc4430e4533de3e8874c988b00a401187591889334663e8a24999726ac660c81d117228b2636c2cb00ed263e5448cc106aa34345448cc106ae29943bf80fd1512263c660835506ae29946368a7d101200045308d3714ea20cc2fc8cf719a229b454889a3108a1a4c45e8a69135e0c5c2d78ccb069d33a61b7883099832a243bb898f10162024544800114c200a4013802519d20ccc4a588b9135620cc2f88cc099ef22345444ce99a362a224c7ca89131e33a43bb8cf69a2f1cf4115834e99ef0d544174ce9931e2a2467483571a2d33a61aa800114c234dc53a88330be217dc5388a7d19d20f0467b4d3998e628d269bc00114c234d62f28832931f2a244c7800114c234861b78d0d8eee20ba668c5f11a1930d63e58bce931f2a2461a8cd1000229844c785f11a71263e68d8027004a34845388ccf1a6e26ac54688b9110e252c4198a9106660c2c4c74d219a36009c01288331a42221c548898f06160c5c1998a6912860f74699c8bd1486342a4c7c75701fa009c011834d069e0f5c115877f0efa2994536898f04cd348654683c11a4218d431d8a790ace166c2218c63102d30d6544800114c203f4013802514ea179468d8d3314e234ec53e88951a6a30d269dcd331a7329c44498d371519017e0148027004a017a69bc3c10c963482699c029004615945ee85cd1066113429587570efa29b424889891166251462bc027004a0ccc628830b14d2315c1a64d21804e00946904d1b80020dbc5304d158d26342c65dc9830b5d328e51489b297cb2f942d7405d948a26ba000c00115120d9c0008a89004e009402e8c939016324a63bc8d5141a256a62ccc5904c501760008a8900ba2a4401380250046207c5128a2d116622e44a288f5025a07a453e8337075a0f0463b8a8c98f3115c39c405d80022a2402e8027004a008c40f8a23144a28b445e88b31172290c4a289a511ea333c0968a7106660cdc18583fd10de1a7468d405d80022a241b38a7500ba03f40008a89103e202401480250046289451688b31172269447a8585025a29c40f48c7914f9017607e8001151229d41b08027004a008c40f8a25145a22cc45c894511ea0cdc199812d07fa20440f4805d14f9327644b8a7c98971d6c3af8c4a8a1f143428749cf9462273a625cc4b150123660148025197522c64ec8003811222c446c40018002000c64e8ca306aa3452651cc9d1016009c0128023066633ec4a2894b116622e447789ab025a333c53885e9194532764058027004a008c1ac8333128a22cc477812d03d23272001c3590005348e1db83869a3729e445ac567102d21764f58a45130d000e0008003116a33ec013802510ba07a453e85e914e2333c4d588b91296321e19b83ad0782216c546485d80520094011812d11da23bc45e88b31376269467f8c87075a2a3442e86350b1229c42f4866514fa29e42ac86890c2133ee3bb882c931f00a40118927125e22f445c8a43131e21bc2d68490916b22d46684c87878233fa45ac1e919fe0f04674400181fa29d40008359190e33ec53e85dd116a2a444218a7919cf15b46734cfb901200a4012802319f6175c5388585134a22cc4778d1a99f7321c4048025004633ec68dc1e9025933ee014802511de23cc45988b7134a34cc6604c879016321c64ecc6d14f9321e0138025004607a4643400186b2000252cccfb0b110dee4d28a3913b9000653a80010bba175c53e837b14e1229e2c486350c962164546437b8052009c012802303d204b447788b300bf25144d2833300b7))) (q (q (ReplayFast.packedGroup 6 0x11345d54df787fa1b8a5fac0af015a200245cc06d00d222e45fa86b90d8619f25facbf511721a1c0368069160237dc33e856d0c32186c7078e19015a02bc40087b31c2a387445e8a4310e2387e1ee8e029c3b1d5c511881b1c371ddc57c4e199c2a385e3f587a09c2b02bc0568e110f66201442b889315f238546edcddb148538564358871108a0f5c600cc0115b1383e7078af49c271dac4024e0f96022104707886b0f661ed457887631c2302bc05687fe9c1f02bc0568a43117a288c5d08af91c1b224c705c777100938266a88ad49c0f1ecc4354e0590d61ecc3d04e0395b2380618b88169bff17844194dfd81d20cca6fbc6eb0dde37dc67d8af89bf729244f7ca2913dd37de6fb8b009bf303a464bcc970b0535760748d5d1041378605580a906aa0d846f04df791721abc57488430dde1a1c05780ad06b637ce6328def917a290c6f6c86b0f6620026f0cad11b93043c0a64bf5917201b403486850d5e1a0a45cc635011e022c45c8b010da61b54375865f17ea378457e8af9107237bc40f8dc5944a2f7e4598a371ab522e6036806911721a1435986829173022c0478df30d9e18645708ae51bda37146fb88b906322be434386351532297c18d801f174215445118a25117a22cc4d789a517be16ba45cc6351172221c68648b986de22e26b4c06b14be084411448b995c22b442fe8355061635a407489ab1172252c19883171b9137de6e288169beb26c451c8a169927324c4d24df395c22b9431a80ab01521bac5fa8de115f237bc40f8a25116626946d78df181b2051c0748ad09bdf02ac054835506ce05345684ded95c22b946f08af917ea1a1c31a8aed015602a46f38ad1029a051c1aa80d9103e33446d74de786ce07a440f86e319f333e45134de1811e022c03680691bc21bbc36988870d0937866f088309bc70eb442a4de195ca2b8434386351bc61bbc6f38de09bd722e44d58dae9bd315443be876515ba2bc422b8be597ca36ba6f3c55101d236bc4d188bd135e20b42d78de70eca2bc26f3c4570efa2b726f1cae50d0e18d46f18aec9bcb26bc45e89db0dc5378e5708ddf1bc30dbc5684ddf81d236bc4d288b313ba37760f486e29bb722f46ebca2317412fd607e8ae115ca15443438635015602a45fa8af90b66375c4d780d901d222f45688a231b2336440a74bf595c218d434380fd15ca15446ed8ad101d22fd26edc0ab015201a452f810706de03e40a74dd986d237326ebc55117e93716047808b00da01a430b86830daa19f44458dc510b5373e02e8a229b9b1d7c4104dc9875e2b626e2c6171ba201b4034867d0dd61a0c045808f0daa222c6e2881515c22b9434386351b8e37245688dcd069a373c4d788bd1346359a6eac5811ba710c43954dcf90fe0eb46e747458e8a1c926e7c55101d236bc6418dce9ba3022c03480d502f1373e05780a9011a2a64035835506620c342d78ad9089a0d4c1d582a50fb62bc4126845704ea12d456e4dcd81162a6406881189b9302ac0548a9900d6297c6e48147029e034400f836b084e08a43954cc1998226da6e5c1470682053a6e4c06914be032c07c4dc780d601a41f683ce9b8b007400c861700da01a433e86b90aed370e05780ad0f9620026e0caf5108202bc0568dbf9b0e21aa6dec6b30e1d36ee2a885809b731a243704db78cca18a26dac36d069d36ce19b8db1875a217a6d7c5510b0536b60f086e69b5731e45784da9815a02a41aa8d50976b204c5da88209b4f09243aa4da584921d422cac06d00d2165433e4da389be18ca6d0c88910b5367e44488589b3b293c4b5c409117722ec4b54d9b8f6a1ce26ccc69310d5365e22b873c9b2b1d5c40d4d938f6a1cea6c8c355103d363e2ad889e9b1b15542ab8bc29b170fb456c4d898cca21626c3c7b30ffd36160f280e5024d360e1eb8352914328cc4504d8183d2103a6bfc1e717972f2c0444d7d85760adc20744c38f3a13ac2614d7b917a288c40d4d7981ca0cc2662c0e9198935de1ad830d075e0cba61bc0af015a222461b4d7595e21f444004d739186019a6b8c0af015a20126b7c73915e132ce1e0835b196535b6658881e9ad71f443ff4d698bc217e45728ad11acf15446b2c0e90b05358e1b0881e978f10c4258489f913e2f1a6b0c4570b5d357e40d80e91abb28b464285829ab70f0442a4d5981d20cc265ec56d1979355e04487c311ae275c5074d55850a0a24308860f02aa056426084bb17850f4e518899287a30f4c03883d09aa7159c3164d51848609fa6a7c4ff0e4535362b685650d05352e3ea82470e9935265f084dc989711d46254d478a06112a6a1c56f08e61d2c2e887d50fa6045c04e4d41815602bc5728aed0bba1c4269ec7d115e1325601f80430ba22ac2643c35d18b301140964bdb96e6175c5b24baf8ada18cc31485d1019a19ac0bb49458b96127c2e8492d8cd62f6a453c46b0e950fee2ec8c9480bf0fec532898f00be229a45bc7d10ff5229e1b28027004a321c40f46fb8eda1d321fdc3fb000229841b5898f0df629b44538a7501fa009c012881f116e289454088b3048625141a7830b0665229e4c7835b0002298449685d914e2177c53e805f005200945d78a25116626944534baf903e263a496cd4101fa24b45d785cc925b11344c786fb14da03f462c46fb931e1bec53a800114c224b42f78d3c925b) (ReplayFast.packedGroup 6 0x1d5c3ac8e538e4636462238adc9abb1ecc1be8ae9015e02b405580a900d201b431a8af5108e35743b187d10e4620145808893112e2be4576867d0d1a16644358a49148628a45228a2713b61b8c0f48d9115a1357657a87b306fa22cc05780ad01560234034808f00da2bc43f4871511121c44402867d0eae1ddc3bc877b15f22b7456a835f104228ac50989f11a4e1ce45728c81889a121e2b285c886fb2ba445984870dae1bfc1be8ae51a822be437f86350ba62b842ef8d5d15a126ae4d58c81066135762a98367015e02b440287571ab937be1ee886c9bd3289441048fb997621aa1bec37d15f2121c2f485f315ba17dc5688ae115d2156431a88fb1602210c34e80e91b5e37a44d18a45135e290c2d7844d08ae2bc46c5ce070e9523ee24386ff06fa2be42f488b3110217dc5688ae111f6362a2bbc019003a15da47dc63501d236bc4d589e512960d641d7830d06610df657484870dfe22cc034806d06fa1a7458088fb0d0622041f6806b00d20f3c42d4dab8bea2b7269ec7690e45234e469808891f72ba41be869d1602121c37f85e711f516563ab85949a4f1ecc3e88c6f9c7e36aa47dcadd015e02b447d8800934b115c2da49939b8a206a47dc7b30fa238fc578875908ae1e66637881a8a2332c440d437d890e2ba42ac86ff152a027c31a85111602210c1ad881f144a289c5118a39145229144d289bd142e29244d7860f0c2221ac43785af0b660b8c28c81bf083602ec04488d1146623ec4ca837d15c219bc6f78afc86fb36bc2c0818509d2056c262837d0f32204a45ec7630e4514465748559090e01a40368511117a1a0c2f588c386ce2b4245ec355015602a431a866f15c20d9c56885f515ba30dc40d8a25144628e452289a5135e36bc2d980d901fa0512288c48715d2156437f88b30c6a207c5128a39134a14443378ae11b5e22f42fa8d2715b922f65118a45135e16cc5138a2912ca2b4408e888107ae3334204451195d215645118a45135e16cc2d78a251472285c4de8a37152a027c52d863515fa20f442a860f0c2213ac1d68187057e144420d81510176019c4618c0f14622b6444e899306f20044262871d1025165640187591a79121e57488b3015602a4034806d15da19f434085951ca622f40a285d90bde0d545728add0ab21a242438b011112349a243c5f115f2176457285ef15ba046c72d88430c6a156434484871a1606fc43582e30f662a5404f8e110eae208c5128a23147229144de89af0c1e18442d785110176384e04488d5141a23ac08144879492290c5148a451366289c4ed85af1046121c37048bd95da394c45980af015a22f457c85ed0bae2b7457285590d12398c58088431126384c44980af015a2bc422b85af136e279452688011c0e2c02731c5d715ca17b456e88871a4f349c43e4e618eca20ba693c7b3015e02b43e88e3f15e2115c2d789b5142627c469387389cb302bc0568d269adf07a437448bd917a2c04568858b15da22cc31a88891cb228ac50989f11cc22b942ea8add0ba221f461b844d0f661f4471f8d6e9cc3289c51489df0d12377272cc889015e02b472c8e5f8ef2201272cc81915ba180461b8e0f104522f65688aed0c6a1a346ee89e313ca293434688431cb228a4513886b0f6622f272ec77b15a9396631a89df1bb9394e07e8e531602396472dc8430d1a18d42ec85f115ca2be42ac85b3135e26dc52289e513b6288c52686e31a1621ac3d98e110eae0ffc4114e599ca62c0434680fd0c6a2b4472c8ae50ab216cc4d78a4513b6377272ccad10c6a175c6f38af89caf34043714e538b1622cc7294e5583d21b8c67c88229b530da46d48ad4986f1d5c3ac8c3715e1394e4448881068b0d1440b4e518eb22bc2727c6e91c9b27944f14c1387da304a725c565177939261d683a8895f12bc56e4e478f962212721c4dd0f41304e7238317074a304c72143a1902a136c31983a117891d0e3918743085d391e42b8e4580d601a41ea4e439ba2205a71ec54f102d38ee40485b29b871d943924d259a4a28da45cc569102d22ce71e8e3b1172223457c86350dde370c045808f0d9e186c43a88b29c8320fc6ad48b395fa01ac03488bd144a22cc51b83d519bb356c607883f15b122f605780ad1b2a1ffa45cce3b1b862b9445c86870c6a22f457c8777015e02b4416882f100617c42f685e906da1ecc3e88e3f15a22b745768ad515e207a422b875d0dc6337439c48bd815e02b45fa87b30fa238fc57888bd100927ae1f6887e917b1d5c6ca8a23117a27ac39c84570ef22b7271fc7d10f962bc438a8af49c7b370c45c808f0116199433786ce9c77370c45c808f01161b4c32d86d49bdf20e405780ad1ae21d5c40e8def144538e61e08e379a72215271ac3b115b138ce646886a9c5307a43718e1f97be27726e1c8b91b862c047148afd1072159434386350782215451a88bd1486387c4374e318dc62154717ccaf13b938b605580a9021e38ae1b7814c9c5322e4047808b0cca19bc3684e278632205a712c447095d388e38a87389c430f5c43f4e1d8bae0dfa70cc92b13bd383e05580a906aa0d9c568810f0bb205326e1c06900da1ae4361868111722bb43438635015e02b44448dc3100a20043d987d11c1e2bc270ac10f07f5383e57a8e1b0aca379c56885d91bce2b4438a87571036288c45e89eb0e72)) (q (ReplayFast.packedGroup 6 0x21646d085d70bba06ac6a3806f079619f47628501045209dc4024c179d8e3adc4468c9b1d8e3adc60b8eb499fb010467e4ecb87da3a9a764c7d907de21fa763c6cb1821200e18287d910053ad644684a100de3682250c5e119b501be75a87d90fae1f2c75b888d0b4e367c03786c30ada19a44408c95013a07440ea86330ba210a426f406f9b3e06ac4468eb71d6a1f5c3ec87d11d8e01d403782cb0942005c3bb8ec5105a164c6a344a1813a1b3444081cb03aa12845ee867c9d8f367c0d583ce9d8b1ddc3964ec387ea2202760c859100a06ac75fc2c9079d3ad61d68eb7111a21f443f86b90d961b343bb882f105a175c2f285e106da3ad275ec2e90ff93ad61aa83f31d6a02741868aa915722a845568a9d008a07a4074812d19eb33d41984ebb85d2200275cc5650bae167a75bc5a711ea367a75acaa5013a3ace1fa86cd11013ac6562809c9d5f07542e84ead8c5a18bc21684de919f28c44674eab884a137a754cb7b0bda2d226fac8131bea16ba740c02d0062168a6bdcd7b135d290e186832e93670fb41a949a79c1a0df44d3865b15da23d431a89b30be22b443bb8afd14862c0441c86931c51290e05780ad111a20124d9c77713662c044f1c88d105926ce31a837d11ea278c4d3865b15da1ddc57885a71d522b7422b8afd015e02b405580a90d261ffc3d98d991492290c3918a29148a16644d989db0b6e1b8c07e81e91d013aa63c1843c9b3320e46cc44af815e02a42268457095d269e57e88f5116602bc055806900da18d4570868511321c442fb8ad1134e2c0444083ed15b239046f5c0e91bd628fa4d3c551134d382e05780ad1c153a9e18b83529d470a843d349e393c61d9474ec0af015a3a5e3e487fe9c2317b470849a7907202bc05587110bee2b446b289a7145238b651d8d5a9b83228c2c04d419452269a5d7c4db0f41278e3b289e315ea23d431a8baf15fa20ec4168e3911322bb44468b010d2637025d7c8931059278e3b28baf11ea01a403686351ae21bfc57686850be22b444468b010d2607a437189e313ca29346e04baf8eca224c6b848f594be022c459837d15ca350447a8af90ada205c7168c61062e2ebc212831900d62fca716c37d15ca15b44598e2d102d23c651488f09c5b3a747168c60946f28dc5254e2d885218ca6a0cae511ea2be41be88b30c6a3a5c36b865b0bba35045708e2d111e2b445808afd10720f0407483591ab628ec51489a7128e0cc474fc8110b053a5e57288f515f20df42b688b300d2297c03686850bae2f742e48e2d022a03d42d084231d4127c63bb8832931728a44c548f595ca01a403688f51d2e27c474f8e0f0d09392e2ea8e4a9d3f22cc05780ab1d461c442ef8e9e9d470df42b688b30dfe172c0878e9f9ac62b4274bc81f13e32bf44f88b0110723a5631a8dc49cb302bc0568763100937460c686e291eb0df4572856d116623d42e885cb1d460df42b688b31532023c6e885e31d3e11e26e8c37d0cbe199440c856d0c06119475048f586fa197c576866515c22b9407e810f15a2358c1b381e9145a279447a8e94946f2f8c39c49f186fa15b44598a3711123964749888110fa2bc43d98e3f13e128de51b837d0ada22cc05780ab11221c44440887d0bb61ecc3e88e3f15ba2bc43ac89f1903628ac50989f10e7211341a285d0946f0df42b688b300d201b43428dd1103628ac50989f1146e1ecc3e88e3f15e21ce422684870b26205c39587230ef635a251bc8b315fa01a403686851ba2206c5128a39146e18d443e8e411d2d374605780ad0eae37446b5cd6b15e137463ac8add0baa3742752c84110d93a7e2148e9f0c653a8e2398ea1902e318652f8a9918c13a7e40b8e9d811601a418b8e9b863605da74cc8091ab53a5e6098ad89d2b03a40934e9391123a463e8887c9d1f210c7194e8d88ae3a2e2d7873917c626d221ec0af01522a6404784b5096e10f423f4e8998ea21aa743ce7b10dd3a166fd886a9d03051c5684e7f91222c026aece4117eb32c440e437d86fa2fd4034806d0d022ba457e883d1aba22cc31a8e7f1d013a0e6e2881c9ba31d5c3ac8dd09d032be457e8d5b147628a45138de1103d26365158045142626342484e7f815e02ac44c87109cc71ecc4364e458eca1d326aec8b3015e0df4055806900da2fd4340871115fa18d46ae8b01111e304c57c8ad91a4a39026aecbf51c8a3572721ca29136616ba708c77d070137461c08adc9abb2b94574869d17ea2bf441e86351c723572600c3d707ba30026aecae915fa20f4046808b00d601a4047806d10de21ac1eb83dd0f662b6418b83a3074a05e400c801b1c860a925fac37d15d222cc05780ab1aba383457c8bf510ae384473187630ef21dec444875715da2bc456e8ad516021a341b288431046289c5118a29148a29244d7886f1ba22b9473ec5591ac139ee63a881c9cf310c47354e77998216ba73ac2110e5537461eb808b00d20f7456c8317074a05e46e880cd0b952fd66ae8bf4870302bc05483809ce70d944114e71889a16ba737c4b90f4139b60a78ad09cd7206c734ccd10b01399e3b38b9e9cb7023c036801d041e13743d34d5d8f660df457488b3015e02ac034806d1aba1f2c3e48b0115e2383457c8e6315da396c33e4e658ef22e7a731c8970e21383605780ad1c19396e346884310d629245148a271036) (ReplayFast.packedGroup 6 0x10ba54ec091012a1b3a54cc043007e173254bc83d10762de2547c7151b252a1e0e98176950720fc41c8b4294ef075c08c4a6f8152014a535c63b16d1298e2d081a90b35297e08a834c94bb20f441f8b3694ab0b043d14a5392be18ec5094a45808601043aa4a39941a084c1a54a338f4628c63958a1b841e286a514c5ed0ee220ca510c319063627a250fc4db085d28760f48363081d286e1618228803f29dc00f4a1994e6287a50aca8f1439284e53f8a1a941b2a2c50c4a07952628524fcca87142527a65378a0c93cf298c50349e5950627e24ebca6713d1271e53589e692bf29ec4f2409d94be275a01eca5d138d00ae015803c8067295401940218042257a029c02b00a5013e015804e80a300ac028404981420122023c0a1008d012e050804a809300d40244047806a011a025c0350095005e00b809c802b005404e40138026027200fcab1003d287e556801e943b2b2400f4a1b9572007a50ccac5003d2856566801e94272b0400f4a0d9552007a503ca9d003d27e655e801e93d32a8400f49e7954a007a4f2cab5003d275e54c801e938f2a5c00f40938126007a048c091003d010e021801e8083010400f403d807a007a019c033003d257e529801e812b025400f403f807e007a033c95f00cd00464af8010921b257c486408993ae0222456c9d71159238e4eb88e28e3f283438f48c9941a2322457ca0d115d22a650688a8921f288448748a5944222924e0ca2113f12466510891891d3288447448df9442237a460ca21118126f65198a06937728cc4e349959466265249aca331269245e519891691bb28cc46e45639462158a4acca3112b124ce5188932923b28c448e48e5946223924b8ca2912e126de51c8c16920b28e448241979472065a4d0ca391379254651c895092df29144b74901948a240246aca4511a925b652289ba91af25b446b41c592da0712466c96d1199255e4b6895691ef25b447b490393ca240a4cfc9e5138125d64f289b68843284c210420b9426082a409ca1f102525ce50e881292e32864409496f942a204a489ca1b10251c7e4f3871e922327a438f4563933e158a487c9a10ac510864b98420920b25c4210490392ea1082480c96f0841082e488820a91af244c10548d5921e082a0e2c9050389065e4808196919b240c0cb408991ae0222464c8d50111019e4668066918f231c03348af9192019a008c8af002122b64568010915322a400848a5914a00426aac8491aa9350e00b8d429e9b207c5c24ed380863b4a44ec027113936161ac8d8499af1c5466b483586e220d2768c0431da13b6e18c8eda9def0dc477b4301814a0c020f5c0a303d503b601280ec8443009c1104105806e0412081c037020508ce01c8232846f00e411b445f8076117a231c03b08c5118601d8460887300a421c443b805210ea024c0230091011e01180468a7b029c29e453b814e14ea025c02300953a7641c886c9bff1df46ff4d478ec63a72698c0431a6115360188d4688ff010c23f4477808611da23dc04308f511f6021847c88f3010c23c4053807a014a07ac0af0a9900b601680f481ef00b407b40f9805a03e2184c0ad061107ce05581f283ef02ac0fb404f807a013a028c03d00a12f4e0218bd2823300fc08c444b8062112a07dc02d01f507d605581f4849b01041264229805e08a277cc02d1df13aae27d8eaa913b1c5c38c80110442227451889149e970c5c76e4f4983d20d642044f4783561a147a2c07507a93d0e26c86289e8313643d34c4788ea1d5250bca39142e311a79fc4d90f413cf63fe852310093cee3d987fc9e7313643ee87a09e6f013425a4d019a021b9a501ca1314053cd666a881e9e6701340a74f3198ce3662797c32f128f28a44a34f2d8ab232ea795c69d16b13ca6113872493ff28e44ff48d190723c543dd88c58112234451988c50f5a1eac0334f278f4213ec3914f2583a60e92791c55916ad3c8606d81269e3f0a641d14f1d83262152467c8cf011138ee22b8e3a9e37140c3954f198d722202711c4571c453c5e2498495082610ea78ac6511e270f2442a4f118d3221ba787c0e507920cc2786c1930661232e03389d711953c2e34e85590b5d3c260d4870a9e0f18ec5ac4f05995e26c2781c44d0b9131de63b808891432284008497d93ae25f24bdca2112f53c0614f83a29dff086c3964efd933625e65198978906b1e242fc88349df711342db4ef9818e066c07c4215842a084c1d14ef7809a17e40a64ef58c6a1b8a779c7b311091c9e11187269de31ed44354e8f8d1a3a3a777c2a107453bb61d6821b065d3bae21f872284f7086c13d4ee98d862212773c56d102d3b960b981da9c7738ec39c4ee38efe20ca770c55916b138ee40685b4944f10fc25849af944629144d78a271452292471d886a9dbf111439149819462260276ec24306953b6e12483529db31d6422b881b1b9e16da6e8ca3b13be19446e888549daf1a9c4374ed59016203c51b886c9da711dc28f852d0ffd3b461f58bd29d9f0bc41524bff90162ffa766cc09065d19d633c867700ed19ce339867500ed3b1e34886e70a1616ba75bc07300ea0f3a75ac1d907ed326e1d88b3c992b0c2c40b4c17942e204a52bc4830dc101be763888d1d6e169c03786c30ada220443e8c950fb20fd404e406f911a128460b8015002e295c3bb882f105a)))) (q (q (q (ReplayFast.packedGroup 6 0x33b41868ae7156629e43da8715151e1ce44db822f045a113422888d3114a02fc05c84870666176412a812916193f964bf86871f2e1ccc7b08a9317362a445658aff16022cbc5ce8b7f1eda0d7c345868f172e3f947258b911fcf1d6c40e8a25041628aa7f2cb2f06be2bfc5658a9116aa1d7c40f8a25145633b41058fdb17213f8e38d8c398abe26da105cbe3061a1c544db85610abe2a2c39d87b911a62294144821d04152a2e117822d177525fe7cb87331ec22a2c5498b9b17122c045978b9d16fe3db41af830d172e30e45c8875b0e2a207451289b70ac2157c4bf4fe1875e0cc24bfcb9b165e0d7c5c8875b103a2894676830d0aca25fc22385d50b4203647d7cccd066125fe5cd8b2f06be2e443ad881d145a39345128ced19aa2d54186835f15fe2b2c54885650af20ebc6bb8faf0662087458c889f0bb2236c4bf80ed0c6a3f7e0f386e298732cbc1af876318722d546e68fdd944a33b47edc7631d113e262ec859a9d131c9410d8d769ce73a2440e4a8b9f2e1ccc7b08a8b165a2e641af8f89171e1d6c7394f899ec23e247bc8a4919aa20743af8c3916a53e263ab8e739f122072545cf611ce63de45248a4f128e27bc66a88bb17422cac1ee83af15160d5c203825f14853f6631c8fb295170ebc1ee8a8b15f22cac7b683571726101c5218251151d3ece29c86e09ce73d8473983dd10de29244a38cd517420ebc59583571f653f5e12f84069873392c61c8d050a5e075c3684fd588621c8a7e9cd4f01e939ce7b0875707ba21bc5248cd50ec62e347398b2692ff25fc2cf4fd1821e0d327e7c3b31f8b087c197423784d609a40fd82369f2f1ccc7bfc5d719f53db67b6867510b13db642d82cb058a1cac3d187a7088614a46a4497f81b23dfc19847339ec23d3c399897f16c62df45c38ac7151a2dc45ce8637061a3de47b5c551149229346a08ca31ed625c24bfcf4f1ec23f1c4bf8b9b17122a445658b2f16e62d947b68b7e92ff3f1c7a78f611f2e3d847a78fc712fe3f125f7cbef14453f3672686e092ff1d5c1868fcd0ab225fc5c2881b144a288c4db805d18e616bc43587350ec62e027e6c75716b22dec2a8881b144a288c4db805d18e616bc43587350ec62dda4bfc30d0eae3de42ac8a49149a35046518cd512e239342d785b3103600ec4c78b610c6e25fa7e1c7a110b2216c5f08fc29f97254c4df8d559aaa0e127e4c7930c1d3f1e3bb8fc49dff10c477f4fc590b2216c39185031f8706ac33e4fc1915223aa7dfc82f06de17f27dec20d0e493eee4c1886a9f3f03a431b85828e673d843998f9f170e2dc45ce8777105a17c41ee83af162e3ee66858f491f6f22ec5274f9f9f3e2c0454987770e4a216442d82cb0ce93ed64a38fb394863ec610d87249f5f07a41d7896513be3d2450e86e30dce0f641ed82ff0c7a18e429b8bca9f3f3d3c7b08f9f164a0f741d7835710de29244a38fad94863eae10d8fa98eee1c927cfcf4f1ec23e7c7bc8a4f11760f741d78f491efa2c2a7cfc30d0af23d847cf8b2307ba0d5c1d78d0b1f4f29245238a4f128e254445d8fa586620e1c7a48409030602d40d88fa382ba03b446f88fc9f3f0c342ac8f9f14ca2a7c1ee83af1a1629245238a4f194625c44a888bb0b5e16cc1c283871e92107c104815702b23dda7d0c7150f6a26dc523886a9f3f1564186857907ba0d5c1d78d0b1492291c5278947194625c44a888bb14860cc42d785b3070e3d24013821d016600ec20f81551f013e7629684769f33111c3be8722915b1d943a547339e9e3d84186873317362a445658b2f16e62dfc1af8559103e28945118ced136e01742d785b3083e0ebc6bb83310436087405988ad0e4a3e6448884570e563e6e2238b549f331c543b18b908e673d3c7b087331f2f2dbc7c68b208e673d3c7b087331656376c7bc4f8799aa2e82399cf4f0e663d847c78a4919aa3e5c7c38f8316f53e5e7c18b849f0f292466a8f83149e22ec7c3895119da0c342bc8a8915860f741ab83af1e920cc41c383851486101c0aa815903fa087c17e80ed11b63e56499889f0e360a327c9c7670e453e462b48443085d3e3e7b08f788e670c347b08f8f16562c8c2ac8df5136e11345128a47103621ac3ab87330f661d2c5934f8f861a3d847c389b70ab22dec7c6c35f1f17207c7c4ca2318e63de27c3ca471ef13e1628f80f49f070d7c40f4d339a66288a7c0c0ed115223827bfc3ad10c13df62f88ce89ef705645e14f7987ba21ba7bbc8a11eeb239c0814f7391be231a7b8c0a701461b9a7b7cae9002e004c00a895e9edb0d7c18685510c6e207c5128a23145a31f44db805d1ed739342d7897f93021b82008c439002225fa4c0c41f0a16160c2c080e3090613b44c04f698bf233a27b3c30d136d3d567aa815a9ecb229447e4f6386de20ba7b0c84510962dfa4c0c43912ee260444f871908c13d7e18c824c9ebb26dc5234f5b8c6a21627acc68916693d5e5ad8b590d122d5a7aacc8b17713d4e2ac85b29ea321144218b369e9f3d3c7a88b750d3a2da27a8c68d0d262d9a7a7cb8916e61a245bf4d938b42108c2e64c17970a18ec5bd4acd8d961b3400b4ac98a4214ac25a4ac583a605e2560c369008a09aa55ecb890c762dfa55cc2f105ea086255ac2470ea92ac615087a2955b149c3d04aa98eda1d2a552c83f10762cf2550c52b0a4e) (ReplayFast.packedGroup 6 0xa347ba88a51a422a6a7bac5550e3625c2193c3270d262c847ba8355106217947e3c35916053dd656a8a67064e1a1c3498b2110b224b43358669061a0dd47ba87b310d20ebc7e38b03203b03a47a48cf306613f1e2b685e50b961724086810902ee18cc292842909be2a6414b87a29eeb2b54533832710b224b415686990c0a0f747ba886c864f2a7c5328ad3061a0c9c1ee83af10de29245238a4f1946254445d8387070a3d2416e8b031f460d5481088310bca2c842a889710b5e16cc1048519083e3f1a7d1ca4f1176291c4a88a49128e0ebc1ee860514863f7c7d18f74864f21ac5248ca3148e254419383e5203a40861aa830d075e0d641c38b03037220c42f28b21203f15442d9501d864e40461f2886b149e22ec7efc3af03c61022193ca6715aa0c9c156892d10b13e8e1d9830d05620f741c24f759492251c80d8a4712a20c341ee83af070e0e145218331016a3e8a193c86b149a39341938ccd8c9a3f7a194c55112e10c9e666886b0c0a0c9c1aa8a4d1c9a291c4a88a49128e2994569830d07ba0ebc1ac8387066a2c0c05a815d106223fc2fc88af1fea2c72193cccd06aa21ac52389511492328c6a08a6515a60c34194832707ba0d641c38b031062179459085511b5e16cc7fd80bb1ee933364358a49128e406c8088ccca0370c341da901981d60cc2808ca4712a229244a3830d0c0a0f741d78331070e0e140718fa383fa057447e8eed92320882539c73314e621147d18b9c94e71ccc5398eed20222e7280bc01700260102725cb2d1c962e6280ac331030a0e1a809c4eb0f3940465cc8b2d0c0a392a807cc8b126a0a341c5900d816a0572805ca1b0f4540260228494a00f1d8c3924e4b86be2bec5638b6307ba3e94685886d10de2dc428d86870d32400440e875b0ebe2e3c7258b529ddb3e8c6c48b61163e0d7c5558adf1dda1a6434b9003903e40065128a2f19da254445d8fa7861a0f741d7900094e71ccc3028a7316c62e747d386931efe2dc27d3cb2d06ae3de47d2ca4f1176291c4a88a49128e0c341ee83af1f49196603389cd0cb129ce5398fa39b122d92539c30d0c0a36245708a73163e2b7c5558eed0d0e1a6434b869316ae15b442c8669125a3e9c1ee83af20063e8c436896512c6251c4a88331070e0e1405a8185200b0b7464c5003875e0c345248a47149e251c4a888bb20030cc41c384071e92102405a818305fa03b446f88d29f4f0d541ae88310bca2c227d1c85b075a0b241ee8f4910da2c243d985e5094220047c285c89ddb0c3430283dd075e0d5c7d3886e983702d47d1497f8a4e3aaa399c97f18362e1c5928733170a0d7c6488f5b16ea2d6c592835f0aa63bb27f7c6a30d423f8c7f74eed861a207c5128c7d0b0210c442d8eed0e553fbe38e88a117720f8c3de886c9f5f1f243a5473392fe306c5ad8b750aa62c945c387331fde3fb458780e91f5e252c6428f5b0b053ffe3b287229f5f0c347d74ffd92ae293a7f7c35506ba20c42f28b0e9f1f10c42c24c1b92fe1ccc60d8b2f173a2d945bf85530c6e3e3c5cd835f103e289463e8ced0b0233347e1c43117493e3e5b286370aa62cbc1868fed16320d740748ffc9f1b108c2e84c1b861a25fc3998f611fde306c1af8f8d0d1a1a6434b8b5914f22acc5738b7d103e28945118c7d19da31cc7e18bb911a63e3c4db8ff91ff616042c1841901c622941008d769ff719343248bc89ff30d7c7e7c30d1f9d3e3e5ac8ab314f215542ab88a5043a35da7c6cf8d1fdd306e7b08c1b16c62df45cc868d1ef218dc2a98a491a8235947f68b1698370c347b08c1b1f1e1a3434c869716b229e45598ae716f63f0c5dc88d3119e25e44748fed161a0d740748ff91ff63ff66b289ad129a3f827fdc0e906ba0c3436d864d0c9235cc1d9821f066e250c4a5896f190a337c2c28c87083210e27fcc6970d321a34343854f101a15542ab8ab314f2228410e830d0b4e0d7407483331ff2252c2f08cdf1692011408281289f870f8c43687b30f7a3f0a7fccae7156629e441685cb0b921d5c3be876501fa11345a48b77008a2a2c39e812911ee27d26c6c21d043e36327e3cbb9017622827e1cfc316f1306e52389a114920c341ba8fc716c22dec2a986370d1a25c430784b90f262e4c7e1885b10b21e9c0d582c505e219f4151850318353fde2aa8557113d3fd63248fb29fe329244a38ccd999a290a7f7c30d165a2c7c59185530c6e1a347f78b2b1fe221ac3d98fc316523e845938ff38ec634146258fd30ff53fc65248a4d1a82335472685830b02206c40f8d630dc21b8c06c848906aa2c0c0ee8b1d0bc6043c0a44fef96461a341ee83af10de293c45d8f4916063fb62f28ce88ac315844524feb87ba0d947434fd79fae20727f4c28d184e23827f3c5d710593f965778abb17953e5e0f4812a94ff287453dc36f163125fe3998f611f2e25fc3438a7b17122adc5c38a7d15d629fc5768b2516ea2e147b6835f0d421a8c5c18fe51c963f9c5c04fe5970a0d7c5758a7d156e2d2c3af881d144a28ac676820b1fb62e02640c5650bb22ba608785ca94f725fc3438f970e663d847f2868d0d321a5c53d8b2315d22df45bd835f1eda2de47f48e4b0baa2ddc3ad87b50e2a20745158be319021ce27f4ca7b15d23db45bc835f16921d7c40f8a25145628b46768be319be3fa47ed8b769fd3)) (q (ReplayFast.packedGroup 6 0xb746858947061a290c80d8fcf06620874074904b2076413248ac6970d32192c7208a3b128e3504302830d076e41245698a9f119e2ee448a8c8b17f2057403080eb20af0cd40fe8220a09318148245055861a406c19880e302b941263258e411476251c6a0830d076e2364824835f15862bdc5dc8c8b17f2057407583350b0608748224bf98aae2fe2824c64b1c8228ec6a088d9147e393451a8c7319aa251c18683b7103e290c80d8fcf06622b0c57b821d01c64122829cbe31225048e3528122a0a314642d7504f8d4a32ec696504d955e2b8c824504b959e2a6c824c96b20471a5c811496b919e25ac5dc504781ce04b27ebc76d1a093f062f18ae89f5b233c5dc8ffb1f5a411464b4fad81ce03744b5cd73086a2282399c693203d0c9e3998327170e25ac6c48b5a92d72e245928aeb14fa2adc30283af06ae25ac5398fac9f471ed45c14a7386ae0ebc1ee8845061a250c4a58ced18ba31cc6428963070e0e14436886f0812101c0de82dd0a36060c17f88cf1772000c4838d73191627640f5815d0d5203a42ae8daf09e616124b5cb2517120d5c1d783dd170a29cc6bb896b1492293c66a88bb1fad25ae5c48845164a0f74437886d06ae2e145758ab70a360ebc40f8fa3145e06dc4b54a73929a28bc7a64327861a1ccc5398327165a2e747e08b1706ba0f7481c50458aaa155c450504381760412820c4310e5140fe4678bb911a622946b98ffb086940f610982a2a04322940dc88fd02b93f065968357108a2cb43028fc117320f747f68b711a1629245238a4f12a222ec7ef9020a07715b42f28ae89f83211457d8ac7103e289467683dd08b30cac6bb432794e61ccc193884510922e5c22c8b9b15262c041ba8fc110b61df442c8725059624b27e0ca93160215e442d8eb710b224b416282cb178a39e6225872a88b32114597880906be207c5128ced1aee086c39288590e561d5c31a8e78864f0c9c5978357061a11647e08b1920730ebc80e49458aa22dca22ccb2f08b22e6c57f8acb15220c344a28b730aa23f0458c80e9075e0f641ed81e90662250c4a58ced00ba321472689631b5e3b1c50e864d0c92233c17f8d729f832cbc22c8d211735095612a873c928b0c341d78fed163203a40f483311296337c64384a116a9116657f8acb15220c34302835f103e28945178c7d19da254445d901b1f9e0ebc6bb8331043a038c81b84591fbe05741c3445986be207c5128ced061a2bfc5658a91075e0cc407480e31aee08747e7901b144601741ec83db128a22a45b986910aa216cc2d7810308b23f0281bc8fd11fe22944578649086925162b6835f103e2894676830d15fe2b2c54883af066203a458c80e31aee08747e7901b145a39345158c4507b20f6c454810f128a40d45aa875f1fea14dc6c68d730dc226dc44f857f083e122a81ac10f0bc61734232881720670c6418d8a06928b15b40748b1904361a1c28685170b96178c5aa875f1ba6122a193c327128a40cc1ad8b2aa063043c818503386ae2512818c5e308da1732817c24908ea405a812c0a1014a09aa488c2dd179522a640f8a2518fa4092195c81f144631cc43786970d3221b45128ced2036254463e821d004e0c34454895118fa087c10e8027061a19247fd8d8d11962ee44db87bd0f820b744888419070a0cac2c24fa38c0a3e8a454cebf115215542c0902d883226da454c8a9114a23fc469815d20530b741c65025919e234c5dc8d731ff610d475f88a49f47207c5128ced20362544186885b10b20eb431a8387070a401475fc55701c6325a21ac555086a16024a2c30d07ba0ebc80e8605064e3e8c7f8886d0f66409434986970d321a1c75f8a43128625346768c5d145e258c1c383850812101c0a8818305ba028c17d82ff103e2a245618b1516de2004467856d1ae618cc08784e50a3a251407a4ebf8c0a0c9c7d190250d321a5c34983dd1fe221b410f821b0d0e0dd442d88591d6e18d43358ebf061a0f741d7901d205a2534517881f20522c52816c30d07ba0ebc80e860520360cc4071902920572c545678a9b103e28944a88387200a0e12814c7b3075e0f7418690291286253462e8a2f070e207c0a88b6f0ada1ff440086330ef2147407a5029843a1ecc1d783dd061a181480d833101c6409c4a98965070e0e14204815d05ba028c47f8c2711920a343da87fd0ec62aea813cd411316335440f8ac315ee2dbc2b6810f0ba2172c22685e316a237542bec0271b1a15f429c848d04c2122a812c6051fe23de2811c50f0dc13fc652489471f9e406c1868c4f149e22ec523895119aa0f741d78fdf080e0e1c1c28a4306620bf412f81fd01c6206c0ae8ac311fa23fc4528c271eea0a327d1c30d0c0a2b4c54f8b2b07ba0ebc7d1881f10da21bc51286990d2e33b44a8901b06620e1c1c280e320090c9e19383571fe20dd442d88590cd60f3c42d82c90f6640463bb87fc9fe340447f88deea02337bc19390110d2e1a641ee8a49128e406c5238951043e0874186860510b60eb41988387070a038c0ae88ff1916309c52788bb149227bc10d8409080e028c17e825104be2ee41468a8f1b862aea808d01120453e56324857b1ae63e544b850238c0a0c9c4358a49148e254452788bb2043251c80d830d189e0f741d78f49080e290c1988387070a0bf417f821d01c6057447e88ff184e) (ReplayFast.packedGroup 6 0x311464c80ed20da0114248841f083a26da64cc0b501720e2c4db82db20f1002648a860506ea0c9c5418009164a0f741ab80c395d629f455b830d076e030c5c28c5f147628d44a38c5d18e60cc41c3886d10de329c0c280b51f6a06f464c50579916057262fc30d076e390427b8c5f122206240c983871f8f0cc4655c94712a5030e5758a7d061a0edc0618cab146a31746398387037a21ba655c30d076e390427b8c5f1e6a24444a98189070d244632b88af1395030e6b683b715d629f41868e411e6a254c06181930e3f324419840c389ee0c341db8657138a27344e588f900ce3f3c15a87ad128625341c58a2f02ba2074005800d01861d6c38f896e80132454302830d064e0edc1ba8a8307ba002458f8ad314ca159c4888355195621bc5248a47128e32bc4a88e411e2a0e1c1c2864f056a231c46f891920ae2cac7e385f11061415e1b09056a0e300544eb5057856a41c40769056a0e3002c05a8221066932ae1aa8693164241c46558b2aa0e30d84776d085160524465328ad3061a0edc80a891110de29245238947195e25445218e41070a0ac40fe864f1c3b3bb44634911a02a2a7c569830d076e1a6434b8911147628d44a38c5d18e60cc41c3838510da02d480249118d262c8434b86990d0e405454f8a6515a60c341db8e410c6a193c36c8911103e2cac2eb8eb91fce166c24380d90eae10c4226849b06622c744a48c45091524461868a25144633b44a88c7314860e1443682bd122100261ba8a8306ae002267fc0b501d9243e00a8a0c8f3741f458a4009a116181418683b7202a41c467a8a3b146a251c62e8c73189e290c7e78331070e0e14685886d10de087405a82dd0d32057447e88ff11be309c076828d0f6a1e6c4b8890f001242545718e1d15dd33d680a830d076e39043278c5f19ea21bc5248a47149a23c44a389511c9a313c1988387016a3dc45e49099118d33d672086db0d261a1c31a830d076e33fc84880a115c6320475c8bdd159e036407e8cf50255424672086db0d261a6434383b718be193c80a830d212222bc0028037006a2abc47f8c8102ba2a6c1c3812b11e2254a80ac30d076e405284cd0651336237c84d50718c0a0c341db9071147628d4478894718ba31cc6278a431f9e0cc41c383851a1621b4437821d016a0b7434c815d11fa23fc46f88e9184e03b4082828d0f3625c44878009212a028c050812aa0e3181418683b71c8218d43278c5f20e242644378a49148e2934478894712a239346278331070e2f2445780b520ca266c470909b810a06e40d880ed0dce04ac022853aa13339041db86870d261b6c84c8cff99fe29d46408a60a1334224848908f903e2b0a845d08b06ae423a80acf15147628d44a38c5d2029423e5558adf14e21814186908f212e425484650979e2a2edc78750958d2e1a6418683b7212228ec51a894718ba31cc1988387070a21b4849c0db2009424634b8699061a0edc720864f18be2f244658bb9141242444368a49148e251c4a89065070d42463de87ae98bf0c3462f508f95be29c418683b7211e1a4c6858a49148e251c6518caf1f9e0cc47208f152106193c7b9cf7301d9423e30290750d0e42367d2886ea1172b7c538860516c20d7c40f9089861a0edc5128a23195e33b44a88c731c823c541c3886f0c9e1a648325087947e39343714fb38c9e3eca05fc5b70b5e02fc08150858d0e1a4c6408b20a10702cc2ae85b2a1031ed45c6507f8a6e1b9a83ec6870d2632045b7507b8bae17c458550798f2a0a3283bc025004600040945043919628243d74f2187c60f9418686970d261b6c4648bb919fe23fc4758bc9056a0e2c0ae90431e4141d6584903b16ad41ce2b3859ea0e30c341db8af715be159c05080a7103e28945158ced188a0cc406c85a30862111c56d875f092941be4a58cdf025141b65218fcf20d708745e150698aba02ec2d950678886166a832c30d1f9e0cc445780b511fe0572831cc911ff12456193891517122cbc82dc35720b541860da86e2a0b7192c7208a3b19aa251c6a08aff15962a4418683b706ea2a0c40f8a4320363f3c1988b9b0436087407180e916323fb45b985511b7625c421884190e52227c3be8d73209310dc5aa4915864e0dd454183dd122a2c94824905b06ae0c341db906110de29245238947194632bc4a883311c820e1c074857b03722c3c2d98fed16d1418618683b7037a1a9c1c38b6912a6251c19880e920bb3fb4587505ba0922c94302905d06ae2bac53e830d076e3ed482d886c9f6b0c341db87c105ba2e041c2876b1f6a254a82ecb2515d629f455b860506ae417282fc30d147628d44a3897118ba0e1c1c282090f360a34030821f02ba038c19a505d861a0edc82c8ca720b729245238947195e254480d8fcf1c820e1c329905511f235ca82cc30d076e232446788ff209a390432986551ae6317e7e782b518be250a826c30d147628d44a38c5d20aa0e1a824cb25061a0edc5c2835f1e9a2894511895118e60e14436879105021ecc3d18b82922b0c341db864b1c8228d462e8c73070e0e14436886f05ba24543258e41146a31cc43786970d3221b41db830d18ba0e1416e8387147e393451d89471a82181446c8bf920922b4c54f88c9177223fc0ae80eb066a160c0fe9044a0930d5c824504b81d60cd2824cd4117f221bc34c868710da))) (q (q (ReplayFast.packedGroup 6 0x211481386d90db61a4c3438635214e3e0c0028a2b01422b3c5718c450ada043c2e585d10bc6113456d875f0925429e422830d16de15b4316815107ba0ebc1c38c5d12c20d5c20440058c92193434c8605108a0c341af90631f062894676895118a235cc47c83dd08b200140ae8fad875e0e1a195c6970d323eb41f1832a88b30d7c7c18a2519da211422c4c91908a32448538f78a157087419950a7861a429c5958b1f1fc30d846b180e9144a33b47f050a78d2e1a64422835d214e2b7c5558b612002358a854c30d076a35e2853c35d07ba40e61869038a14b40ac1c2432b81d20d7434b8699108a0c346b18fad144a01fc676832b0665428e05380a301421ba409688f113bd3eb6074835d061a358c8318a25145a31f46768cdf18a20ccc10e8fad006e00d40944c91908a32445958b1f1ef22a7c5328ad3108a0c3434c869707ba21b41ad83af1d7e207c5128c7d19da25446bb901b070a07f415882dd12d532464228c911ef140ae14087a29923211434c86971922409e56f8aab16c20d7c8014c91908a0f744368c91014e028c57b8cf98dd233e47c14c919922251c81383572035409e6488cd51f062c544a386930d0e0c341d7835714860cc410d902699231ecc3498687108a0c344a98c91076a42841c2838717322c545b7828102a215b4087862d0c66174433484290a4a1e8c26f4c918d2e1a643028845061a324458a835f1d7e0ebc8154c9192ca254c34986970d321814422830d075e0d5c2038409070a0e1c17e82ff0dba32445618bb91916057482a8c8317f132463028ebf1f0605745128a2b11fe33b46228be3184e2324521803b000e00d401c8aaf04be0a342498a8f154e324455d50a186be207c604901aa0c70d7c83143b987720ad41c243e587ca0f8c5dc509f8a6e114c24945198a1e1464249509d87ba240a1c4c38507120c540ae505d86320d3282dc4f901e932462b6903092070ec40f48408864f42145124009864e00246488b2f20b62d944818b2f20b62d9455e8e41147e393451d8cd51712207c5cd909d1efa377458c505ba0b62e22648c00906ea0c9c5418c9120b942166578e4099230d5c6484f078c963c1a648c009064e0dd45418c9120bb2c9459183dd12293246004830d064e0edc1ba8a8319222dd41ee905d1286253462e8c7314820e1c43786091c8141761ee908520ba2d6c18683b706ea2a0c5218fcf0662086c10e80d9211628d4639886f213b1ddc7f38f4ea1172dd45758a7d156e0c341db83751506390427b86350c8e231c75c8f4f16d221bc2ac8a49148e25c44a883870e4a05643b288a50e2e2e0282ecb75061a0edc1ba8a830c82390451d8a35128e31cc198886f01d241747a7508596ea0dd45418b85211628ec51a8cd518e62074436886f0eae1d6c3af87b3210a3d3a845c3b7061a390440f9089944a288c4a88c73070e18244375085969634145c04e439492115c7214c9180120dd41938a8307ba245453c8ae72112207c5bd891515ce2acc53c9015192215e48428b0d212a21bc5238caf19e9421648a9085146a31cc6858fed16cd421648a857919e910ee5e488c712f610ea806c7570e49324618683b707ba245453c8ab315ce2d643258e41146a3174639838510da21bc65382dd0d32416248ac63b0d1a3904041cd3910dd002648a8009165e2d94041890386be0d746488b9a810724540048b650ace2cbc57f8a91171218141868327076e0dd45418903202a2fb45cd80831292250c4a5894d188a317466f8a41070e0e1472082b50c9e22bc47f81b91efa2c6484585ed16aa0114095812903c240320dcc1b901760572041cb6517da2e6c1db8083148222ec7a48b6519233df458c4083876e0c3419880d906ea2a0c80a8aff15962a4472086350c9e3ae42cf85a316e617c42f6843116322d5406d804520da156c22790851f9e232c49d8a43043a0c341c3838520ca020c0de90791be92fb66488bed20fb35b47204bed876e0c3419880d91f9e2d941ba8a83202a2bfc54886350c9e3cd42d188c712a6111c46f8387103e2d5483280b5145a06e40d880ed19be01140954903922a00245b28567165e2e24302830d064e0edc1ba8a8319322e6c4818a3b146a28fc4a3898b18ba39341988f7d16322fb484b907c97db193c5f6507d861a251c1988b1901b62cbc521821d1f9e2bfc5658a9120fa232c836838b12760b6c146871b12e2156c7bf8b7297db03645b28bed0bda2d5429c8d6e97db1684218844716aa011429c8bec92072d94597856719322e6c30283b706ea2a0c7208f150c9e240c4a489431296311402e8cdf213a0ab43bb87250452084440b509d96ca2bfc5658a911792231c4bd8f7d1632422c5ed85ed16aa011484d83d9087742445dc8453213216bc20b843aa13706fc0da812aa13314dc229848ca123070c3488bb8a11718d42cf859b1a5603642188b55008a321c36f8bed97da1252481c63515fe2b2c548830d14863f3c198821d1196036449d8eb90b3e168c5b985f10bda10c458c8b5501b60114836855b089e240c83e838b210b254c4c58ca3091a1b642d7507d83764192481c2db051a41e43cb890312e532666b683751506390478a86350c9e32441db8b65061a3cd44a98aff15962a441ba8a8314863f3c198821d118e232c06c88df1276168c2188447103e2d545128a2b0ebe) (ReplayFast.packedGroup 6 0x192c07490a287cb0ddc1db8005108a0c342bc83e50d1a1a641ee90d106ae405467a8a3b146a251c62e833118360e1a868c68d0af221141ae90d119e9434e2b285671e9d43461ae8a411176240a1f2c579108a0f7448a83e510dd28de3df8455146e34b2867c4470b4143362ad85aea19700940138334a193390471786e0a16b18ec720503986b240e27cac14b029a06840fa437786ee0024002889316590dde002800906ee224c5b183dd06ae40e458b8f950d1a42d45be4f9586ae0f7481c8b17075e2a3457d8ac7108a0c344378a49148e293c3bb894712a222ec7e7901b14860cc41c38385080e087405a82fd1f2a3dac5b890c786de34d2862c44d218715442d74463808a118a715c10f0bca38aa860c36f106542fe1b790b98bf23442231d009092610cc23150938bc22ef21bbc845061a15e41bb90b9158e2a345be868d07ba0ebc1ab886f1492291c527894712a222ec52183311f9e0e141c38fdd080e08740aa815905fa424a85ec96d13b542ee1ae90a91f9e2f2285cc00511260022849c0ed11b624cc44f8fe305190dde2bc860507ba0ddc1f2884510de342c3438b71217221144378699194e21b457d8ac70c0a0c341ae83af1fba33e44b28963128e2544854833121260e121bbc3dd000a42ec3028579108a0dd41f28376a0bb1d9441943778cca159c4378d0b0d0e41ec3148d530b3e166c72580f301de10941b7837702ee007c0e881cf20b942ee33286050af221141f28cf910de05443438d52a16b1a1c34990b4a173320458b50b78bda34aa85ad03b16e142ce75c8e4b1aa542c629284dea007400c314400580120014426889aa15f237c076420b8c9641f2002c0051492251c66a820b164a2e141af881d0eae3a22105c0051bb62cac1ab820aa15b1cac853ca1b0f4d3fc632683b581d636ba105c20b000a376c5b08a47134229246a08845061a3fc41da8b7b0aa618dc4db860f09721e4c5c987a7143637527f8c0050416376c5958b61108a18147f84fe983720e1a7d3c5751d030c6c40b420b800a3a041058b2b16f640a48538b8d06ae211457b8ac30af2293c45d8a4712a229244f78947061a3f3c1ee83af1fbe3e9c1c38385080e290c198808702aa056410e825f04a203b45478fe8a14f2cac5248947075e0d5c521902b8436401a813c63d204d40a652788bb1fbb0f74471c3af1e91082e0028a4919aa3a046b1857904162c8c52788bb148e25445248947108a0c341ad83dd075e35dc1c38385080e0cc415b815502b20b4418080ed11c62502105c20b00093a060028ddb0af2181459583e5908a0d5c7d243778cca159c2ec859f01de166c740810f0b9a108c7138042841729241af8f34800b00141f28b87164a2e147bc868704162c3c1bb8c811e9d0dde59285670d0e2e1c332862d02a221141868f83144a25441bb420b8d0e40a45ba86a30d422e141af8aeb14fa2adc4228fdd17021d6c40e8a251456082c5c1835f0eb620745128951108a0c341ee886d0f661e8c1d7828107093f765c28fdd1ac540a608d8b850ace1994314862d1c96167c2d18431084a358c5158c45088e2d2c300875f008a124422685d1022a389c5094f79908a3de2813c1550c210f9642283e51ef140160228490a007074c31850019192242a7f7c6e709de1b8a28cc75f008a1462790c24506953c3622386009c97066c063802c87cb001442286870d1a0f945cc8b7b0cca354c0a883dd0f3633e618683af1e920e1c648c95112c50f9634680050af2211472583e506c2207c51289510d1a1a1c0028845061a324459186651aa605441bbc3dd06ed32461f28361103e289434b86990d1a00142bc884507ba32445598ae7200132464a88687108a0c343328d5302a20dda22cc5670cca167c06c8db106610f963498687000a32441f2868d0d0e33e434986871dda11645678c8115c51166349868708b20d7c7c18a2519da0acc628895120c61a1c31a8d5302a21a5c422830d1e420dda159c30d056533e67a78c811619324658b8c8116e10f961f280a7014633e456943e58d261a1c1f28b2119022c0a1f2c6930d0e0f9422cca9b19022aba1f2c35f1f061a5c34c8579108a40021bbcdb1070d00164228005170e2e147bc8b5b164a2bac53e8ab7108a0c3422c8b750d421a8c85090631f060ddc512863f0c1225445e483e5177240a443643778aa62c941af8aeb14fa2adc422830d1f063afc5128c7d19da26844db85811fde10c45c1872b0436286c52187a70f4612e43d9861306ee21b222ccb2506be2d6c5758ab7108a18148508f8308b2289431a8ced12a20f744368ca71b6229961868331070e0e1407181bd200911665928b5b15d629f455b8f83144a25446768c7d06be3afc83190a1108a0c341ee83af1aee21b46538385070e087416e81bd12d5001642280051ef20ed63468ab315ce2c8c5ac8b7b07ba1162002c845192200147bc432b8f6640aa159c3b51e19001631a830d0d0e1a4c0028b2b163e2c842b6862d02a22a7c5328ad30d2e1a6442283dd10da0acc7c3895285670e341c382b305ba3fec5dc40058d2e1a64422800506ba0cac56f8aab20062d82790c3e5076713dc5e4432b86ba1b6c074832b01422bdc0968ce11f050cae1ae860520720cac5618a890c9219341ae8697108a0f947fd83b31f9e250c4a58c5d19be3c82002c6970d32)) (q (ReplayFast.packedGroup 6 0x10241ed8bb9217629ec4194c99965e037c5cd8c2504360edc186833114fe2d542bc8fcf06ea2a0c57f8acb15222e2464c85f117b62c6478780db03d2363432788cb20da28242ad844f1bea375638d87ae9b1b421c7204c9981b20edc5978aff15962a445c48bed1c82432451f8a410a7214dc72688bb14e61b8c0298bc903c60bf45dc4bed8c6a41cc55e4a7f8efa31ea06fc35f20fa2e241af820b16ca2af431d856719322fb2004c00500122e7444980de8afb115c24545358aa2154c5b9903b16fd014e5978b01143a103c53f8b1903ba053c85c805286ef0f645e540df800a2e745c48b2f1736037c7c18a2f117628ac6228a2512a233b463e8b652142418c1af830d00120ddc34383af1aee4344198821b163214d42be8dd5043611645cb884910ae0ebc5b28b0115260c342a7855316fe24b439587250fea1de4166854d050210941c581510c65116678d84588afb2d9410d83751b1a2e5c4248dd501c608741d7868715fe2b2c548830d0a9e15442a9855516e62dfc452862d02a20e1c1ec83db11a640d428b857d16a936366c6885e8a6b2bfc5658a910c6e1b6c36c8ffb0afe2dfc204840f07b2424412f825d16e612542b6903516a90dde0028b89165e2e6c7c18a2d1c9a28944a88ced18fa288c5b28aff15962a440048d7704360ddc31a86e30dc2078c29a88491ec22e5c33484588a6b0c341af83af0662038c85090631aee087481b821b0a690dde6bb821b06ea0ddc424885f172e363675b845886ef2d94548830d06be0ebc19880e321422bfc8318acb1aee087481b821b06ea217c75b8459172e0ddc37186e103c614d66ea8d77043a0ebc850906306be0c342a98d8d20aa14d41c383d91151116639587250fd61de45d9844a86ef19242bd88c712de1c6c45240df800a2cbc5cd835f173a002440f8a25145a28bc6768cdf11760ddc3438f0d1632320458c90d30d0e0ebc186835f19da0cc406c8d77043a086c7fc89510af22c0457f8acb15222e245498f4f16e6181433284590c5218b42d1885f0bde12e427d8151033a10c45aa8077058a3e945cb8849070e3e041ec80df21222284227855b0e3624127d2c7a31f371fac3924f8182a21a541ba838707b2424446e900f01da1e2c0588eab013205da786c3af061a2cbc5cd835f066203646bb821d15962a445c4811b03d23d2450e80db06e60f5c1ed825d025603f478685a7020a0d34473903308222282786d0d31e9e199422c8f0d0b450dde0028b89165e2e6c1af8b9d103e2894676857915962a441bb8b191f363e947b08b7f1f022dca7d2c5d90aca2cbc5cd835f075e0c3419880d9103e167c2d08a2d0c6a111c7268a6f0dc6077408781469f030ebc1af830d174215645128a2312de33b44d0805d1aee0cc481385af043a420c20f8f809f372c641af83af061a3e6c2ec80c301b20cc46048f829f370ebc1af830d1e6a277c58c857915962a445c48b73174228945118ced00ba35dc198821d01b2420c06185ef16aa29cc07688db113e3bb622790cc94e7079c0c986e286ef0d7c1d78aff15962a441868d631bce07a48318a251456288c5168a2f19da311402e8cdf1c9a22ec6bb833121521b9c2048a1d01b2036c27783d907b6097c12e837720da42ec095855f11ce2ee4763810494cf17642cf465985aa09a21bbc6350af22bfc5488b7f0cb2159c27984ef0b4640247cd40c38ace19942cf4005861a0024422800506ee2adc53e8aeb164a224c5c383b707ba0d5c0618b5b14ce21bc653886d1f6a3bb45398a3b146a29044a38c5d1176406c1c38409037a40040f54a7394fa2bac1ab8ab71c8219045398c5f9f563092533c357076e0c345248a47149e251c65789511176406c72083870812190432981b120c9030e1ab83dd076e2114186857918be1a1c86980c30c0a3d3c2eb848714ce11347208a3b1482251c4c588bb0662309420380d904be09742d08431088e12445a54c5f8af20d5c1ee83b715d629f4422830d10de29245238947195e0cc46128fcf18be036410d821d0c0a422a776c3b7061a0d748688943129a317452083871c8206f432090588413082483c4a67861a18d43048eb9070e03647e34915928e0cc21f2c4f712210dde422830d06ee21341db83e515a62a7c5338b1f0c96390451d8a351a82317463983dd122a0e1c1c2886f1a16329c43681bd05ba1a1c5908bb919162c8c2b68151163e18b431984fd0d0a06045fc815c983743143a54a6787ca0ddc4268005108a00241ba83dd122a2c8c1e88a6710de342c3438b211dda046c1ac89032166258c31a908494cf2c8c2b3857914ce2b541db8845061a29245238fa5128e32bc4a8835506b239041c38385160618d40a882810be2167c2cd883301b203cc3fa833504360b3403b84fb0c610f961bb83b7000a211418683e507ba245460d90150c96390451a8c5d18e60e1c4378d0b194e21b40de86872095405660d8845122a0d5c7d2886f1a161a1c80a4c1b876e0c3484b835d108a245460d908ca097428c83a830d146a31741c282dd070e28ec4a390cb011223245dc893b11fe417c2ab904502ba087482550d58e4a1cac3be844aa12f192c8689095976e390260dc35d183621141869097122a29c45559094a1a30d746ac50a395662a6c81d8aaea0eb2b9c567903b15c5405683a8b5899eb2edc1984c1b95be) (ReplayFast.packedGroup 6 0x1a4c370474f8f921d3a8eac5b50a2e16ca8e9c1dd0e1d26ce0178041007e0c2c18689b3138d33466688584a3a3045c1a65095a12a30928e7c7df224547363ed887ea397222443f51c9839e04628e3c1cf02f147163b78d0ea38717cc41651c188ae46fe2ac86890b5d46f608b86c50b9546ee23c85d098ef31dc1f351b98c6a356a8cfc045233d46de08b8352a36b0f240728336a3671a9469651a78ab2469a8d8c7b51d4946be29991ad85f61ffa8d5c3d7110946a617d8406a34f1a742d951a58a8a1fea8d1c1e9024d4686404884f1cd5011e45f8046a33f1144248519b8c96466a8cec1e31795466e74c88111ac9351607e8d44a333216450a519787c22f2a8cac8430d3a21ba8c9c5590d1216ca8c8c64b1b75463e2a885b4a31b18a48c5c52f0f4146263f086c71109461e0da81b710dd461644287eb1101460e08785df19cd46060f98710a2ff0bcc126517d995e258a8bdc83b10a945e63c88384a2ef0d2c1a9810f06e50b4e16f82d2a2eb08140fd832e85a70b4c203517388662f0a8b8c4570a7545be41d8a16a2db190441e8854a2d7154c32085829f8b0ef47e25169877a0cbc15bc2b7080d459e1d683a4a2cb192c72051638c96447a8b0c29f0755457e28b8738a2bb2f7c4b1515b8ef61fea8acc29f07de0eaa041c8390c821a74041911e8063225401851578782101a8aac2a5075141ae10f906aa0330efc80c5153912221f2664c81f19921022229c6a508a616ba8a8c7731065453e4378ca7116145361e09072a297196c2d14e99878203a432583311296251c6428a3b1d32160a8a4c69120fd451e17883aa935703a44d58d66a28b1eec46751438eae1ca28a0c0b502b544fe40f913d9b9e16d289dc5670b4544e6346884310de18441eb8151074944de5328910a1cf154c87350618d2a4182873c0e921cd44d64b78a22a2670f5c898c68711093f7e1ed8fdea25f222c43e512d89da13bc6dd512ba25610240c7818b1b5d44ae0ca81911b5d449e40a9126872b0e5415151298d662202893c5df0b9544961de832ea2330f7488c5123853e1e8a890c8451bdd447e41c8d5aa23b07640e983a6a23707a4204896519aa358a88cc317138d445e1718bcaa22b1cf40808a8aa2271f64888c3f310fd443e3438880a21b25bc51a510b8e2a3a2a884c5270c61441e0e681f49e43174c790485d90ba124a882c42b0a3e11fa881c45b08ba2eea636c85b10b21c940d58c6c9f3f154c7cf50fb859643ea880c55101d226ac2c250ff8a9612d287ec42308fd3cee17d8f3aa1f706741ea50f9874a0b141d550f785b2080c14550f5878a079420750f3901e0cba878c3ed074543be41f90ed872e2ce2875caed002a004c50950e980762f2487150e7876e1904872c3311906160a871c51721c3070c5dc444f8ab6113c2da50df81b60c4419845ab8b3e16840d585aaa1bb005400b803ea1b71de463d50d98d4234b286bc7c90e99432e2ad88a0a17717342958d30a1671d6c40e50a3858e1c92850c89919f5425e22488bca11b029c050849515b5422e350886aa10f154c308507d818a00b2624c897189141e644b8030a0eb225c42d507381d2358c837cc09066141961ac80ec856307f4158828c91f7114c47d50638402088282fc5510b6641666e7881ea0ab0624488504d9f623092825c0e9025140d64228953149240d24c7c0250046263c627906f14c14126095903791ee26e281ac3850f2221b2819c9571481405664289729ab30d646ac500f8ace196c2cf48b191621aa2800c5f319b53f1e35d86b7202d3ed606c85eb0b3d3e9605580af11ea1c3a7c0c43709153c6e78d80ab015e22cc3894f218aca167a018c65f10b100be01780310e553c6e05580af0e213c3601d80370b6938be033899c9b8723245dc89d50d52154c5e484370c7e1602695c5651a5514d62f3865b0a692ef62ed8bbc99f3115c64cc739101a16ba5f6c36321390eee32883bb10a92a4e18c8f2094ff277c6e88fb31ae529ee2188dba8a6b159c695443b9436370a20cc36303d2103206fc719045a1cea029c6351b6100260028009165e0d5c59780df17360dd45418b8900a625244a1894b129a33b4622805d19be29044b18e411e2a18d45c4864b16ca2af42b38b011526106458c85f117da166c07780f3088611245038077044a3ea220cc6351712192c5b28abd0ace42dc5aa864f076e2cbc57f8acb1522011420c8bdb120628741ec83db05fe10ea20cc6351712192c5b28abd0ace42dc5aa8bed01b207a46434053965e037c5cd8b8914f62d943258e4114760c341db8b2f21a22c64612821b06ea2a0c02986870a6a3504186833101c6406c57f8acb152216044b8843108321ca4836877d2091014e5488b2f184a08743258e411476350480d8aff1f9e2b2c1db830d0662038c81b8a411176434458c80d906ea2a0c8648d8d03c629fc203805307b217e44b5853716a929fe51a896d1476350417e840112d6413428485530c1d29ee64c8b2f01be2e6c612821b076e0c3453f8b550af20dd45418aff15962a445c4877714f617c45ed8b190d121a543488f0f03d233e432785391c8238bc3744cf9a17641945dc83d919f129ee8698c2504360edc186833101b229fc5aa8b2f15fe2b2c5488b8917da16847208431147629044c588bb00a60bf412f825d0922125428b86dd0a72))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c2bf85db0e161a1c35c86af16023dbc3208553103e325c5128a2301ce31f465789a118e616048b690870c1e21ac43784e9222d15fe2bf8adca42f019c4ec520389b6480a2bfcad11186482457e881f144a33b46578c7d152a027c52d83c100b6356c21b86550afd48562a986411bf1445e15f81bb0a2a445a909c3c3080d482644b9208a423136c314520f8ed22ea2904d20910b1483604e84771b4d482e48381eaa40f02bc05592070e1512be3d987a3054212ba904c65f06f9481e35780c315c948167738f6ea4070a8404e52018b86205a02dc36120e603a402d51fd8572101a13ac35304ea0d328bec66506f90c9e193881aa15705d41d44f1d99da32bc1e4833717fe3c727d2c0ef0c0139b67208ad89c5f062c704ce2f0a75266e4cd853a9be30234045808f0c96190457686b31edd36fe046808b011e1b0c35c8f6f0c762bb26d9cbe3149636626d4c5511d19362e8be84089b0f05d43184c1b8bba3c6a4d7cae50d723e922d6c0ad0152090c1b5827e895f0c5c45c88170ad60272061ce6d01850e0618790aa81870e0421e8af1135e03f4257881f144631cc02e80c315fa20e42d68da910d61ecc6d485a7011e306c391844308ee1d2a60dcc1b15c116b60618afd107210f457889af01fa12bc40f8a2318e602bc0568dbf087a2bc44d780fd095e207c511837d00ba1a4c2d68aed0cb62b847ea91fc81870e0421e8af1135e03f4257881f144631cc5128ced18fa169c04787230e4a10c410d8d8715c2110c23b80c301b216646d940c3811a022c04780c31ede210c34e8d8a9b0f02ac05485511be21612257c0ab015212ba4d7c38115ba10f457880ad015239b470492031b0e2b842a88e6d144a26bc63e9200a407361c5708e6d07022b7421e8af10f664814901881aa40b15445128a2318fa01742d992019b5218d48ffcfd50b01361e73680af015a47fc1be865b15da1a4c9008d87135d47fe736843d15e236a48ff85b7089a48044d787b30e95480e3af8d0f15a948061c08add087a2bc405680a91c13206c40f875f06aa38228ffc43d15e202bc0568ca31492351c57a88411b7d39b621e876315e136a605780ab0d0e1a4c3858aec870310f457880af015602a43b38381096a12dc570844d086215448fe89b112ea31f45168585103e03641aa8da91cd947f62a8843d15e202bc05580a90b5e16d4343869301fa2bb438586350b0231f4512881f095f0d540a68da915a110f62d380af015247f425791ff1456288c5f1805d1cba2b7421e8ae10aa216bc22687790969397602e8c73152a02bc056809f14b6115c6b085b719322024406855d0ab61ecc3df886f0e7a06fc5458e5d0ffd10f639785a70ef210f28ffc5a723fa206a257c5a723fa206c2578a22a3fb1cbc05780a9011e1d5c3ac90fd15b912be60f8c730d262bb4045808d011e1a747b780ab0d0e02bc385865b15c2154432f8afd107218d435286a7152a027c52d881b1cd628942188c7d195e12bc2c18855032213d415f8bc917721f0439f82df1d3947ee0df88d2a3f314ec37350fd896a43f425b51f788821e84296842ea3eb1e148f9c36d105d478641d8c7d1012192c2c080eb23c145fe1a7917f0699445660f805d193216bc2db87bf101a156c2ae91149933307c02e8c988aff10cc2bf833706620af40ff8311178547c64cf8a4c8ac315942eb859a8abf157c2b051ef90b219cc7aac3cb10b5185630a860f037606247aa4bb58aa62ed28f6c76f04821d328f5c65b1e4147a66b688550db633228f3c86d194e461c16b8bb8a3cb298456788caa3c71d343a584670492010a8d0cced195e0d6c6ad83c1101620ec5ff91a12032478615e84f5208544262b391091aa5477e0758ccd06f636ba88dc0d114ed44665688015002e004c4f35105902a0d2c1a781d5023103de25b91050965032e06580f6a19b12ac2a64fc788264332017c02f1f8d437601790dc98db00bc63645ab805e16aa817c02f205d405e01790169a3300bc68c4f6d805e3db2049c02f012502460178090807f00bc01f4095805e0252020c02f00812a660178a98808700bc0214a45805e291233ac02f0ce919ce0178672925b00bc4964bf3805e2fca03bc02f00ed36f605780ab1b793b060d5819f074d3086421869d10d5139e27d84dc872b0b141ca4183805e024401f8043012a3124509818310b2217c6cf8893075a281c506911909ce308436983fb13ce35561b3911a984320543168c21153b06740bb44e7940e4464509895f10861a346ed886e830700bc6248a13013a2054048803f00860254019803d004218d433a8665055a257c54e885b1b42224c50386d1141a210c34685d1003e15645d08a25144628b44d08c731c9a1844307886f20461b8437181bb09ce0f7c0c18bca953b00bc04a86770cca13744af809d0cea18d46248a1306162054048803f008600cc01e8021075a0f2c16289c70f4e212c4fc8a9d140e1b4434683dd0ba2007c2ac8d0b148e25444d08d54953b00bc04a86770cca137404e8675058a1e9c4fc83cb138e215c1d686351892284c40a803f00862a7403785d107f630ec506868713ce03d41ad8e550eae3b0254ec02f12be212c509830b006600f4010801f153a15643448c1d1d260f5c4f28fcb23bb1c544b851db85860a8a766cecd1039438628690e0a3b31a9c1f08870a3af) (ReplayFast.packedGroup 6 0x12bc56c83b102422b8436b809f14b60f747078dbd15c9383e0908ae1095e2b646f88af906b6482457e883f06fa02bc05585d30e161a1c7c54df3831e10222cac8910b2937c644c85949bdb0db47714dbd818617ac664881f15a207945128a23145e32bc63988bb1c82465420384f705722442257c5951cfe02ac1be80af02422b842578af90bd21c2c431808b011e37b436a8bc78ace3802257d20915fa20e4257837d02422b8405780ab178e2b942e98e0f0e161a1c62ccc6710d52f1e2ca920915fa20e4257837d02422b8436b8a95013e0234045808f018617ac37a8ad106ce207c5128a23145a28bc6578c7319be22ec4358e9d23b20c5c352869d07ae0f7c8a688cf1ede26ec49e85670c522f1c6de885509ee195c03090f50326063c62c83009b7b027c52d83ad078a0f0c1d18bc90f56480c57a44af8b2a38d42578dbd15ca37b60908ae11bc315947004dbd8b2a030c73f44af8b2a39fc0908ae10ba612bc57a87b30902023c3da831715e2205c2b58569241930062ac869d1ac12f1e0ba8d52895f04842578ae08aff04845708ae50ba615fa2cad20915fa02bc055837d0e1e16543598b01107204845708f1b0bd22be42f58ad10d0e02b41b38df28b2b04845708f1b0ba62b94045808d011e3dbc2ac80af01560df438786d50bd22be42f38add0d0e165440d8a2300ba2f1a1bec12115c2196c1be4595815e02b42ca49a790de10f60df85b282bf15447354121a4122bf40af8b011072048460085df0bea2b9456e8551134e289465785ad18fa35d421e45ad878a195442a443d934e28bc45d81211802177c572855102be2c049048afd1b7a2be441c8a23024631cc21e811b0dae2a5404f8a5b1bc237b44578bc9119e242c8a6921503d63a7457882d7081a0d9456a876f0b59269e0908c010bea2b746de8af9134e394440d4ded90722a5404f8a2318e6048c46787ad07be2bd474e8d470f822bc26f0c1211b7a2be421e920915fa046c36b809f14b6241c6b981eb06b60f0c40f8a2f057222ec2074d758ca610dc2c04c0182be2c046de8af924122bf441c81210af202bc05580a900d601a40618ae511ea1c2c3438d7510de043c0a383d51df230026bad20915fa057c58088391b7a2be406188f50116023404792071ede190471c4d718862161a21ec15f16020f849048afd1072048405780ad1aea36f457c8d7110de29246518cd5134e2bc421e8ae50bbe378440e87570ffd36f609085f70af20dbc05580a900d2053c0a680c501f135d60908d7515f217dc44c8f1a9b571d948604d758f66057c58083e124122bf441c8121011a022c0478e9d1492291c6518cd5195e35c44d38af1087a2b9447a85df240e3dbc3208d5a887b057c58081210aa210f46b08daa934f048440f881b06ca1d5c4d34d7182be2c04090808d0116023c35386a315ca23d47b785df240d057e448815e99bb1da43a84c0787ae301a661c34d1ebe0d424d7c3ed1985269e2d68ad48aff02bc0558ae511ea1ae4385415f815e02b46ba80af015a20040908f1b0bea2b744d784571ae21d5c2fb8af90aa202bc05580a90f6638fc74587390d0e27b44f98be30e1e31f44ba8a2b0c6a16d4410858301fa0d5406c814482432b4466e911702422c040af857f15a2482457e80af01560234045808f134e1c3c6de8df11ede20f46f5cdeb1ab533769048afd02be04845808a25195e337434380af015637b266eca25195e0484580815f24122bf405780ab19ba37b6387863511020fb47364cdd934232bc0908b0124122bf4046808b011e1acc6f88f6f107a421c8b68151075a3372090c15f24122bf405780ad015620e472f870f0d0e04846f65227a22a261a090c57f015e02ac0af8e5f0e1e1a1c78d8551149235046518cd50b6616bc22681210be62b745e3cd611cb22bc2090c55115a2169c2bc80af01522be42ff881f103604843ab8bc70b09397e2bc815f1e3615fc2d389a70bfe02bc0568e5ea44b084c1d551e38ae6205a0afc15f1c6b226457c415f95a20d9c0af4c1b80062764355415f8afe207c5118c1b0aa2057c0918e7e82bf22440af4c07880e0fb471a415f8afe482457e8ad1103e28bc45d8a2300ba31cc40c8c1b01160234047815f0c823dbc31a85510b4e15e454a809f1602030c90f86f50bfe48948a6921517723a7457882d70f661db420391e3076215d46038ad8a44b2b449048afd103e2894676815f0ca6195404f8a5b17920f0c911c2bd244303a419b521f82021a9c2d950518a364142091c05d18e6048a90ec575180d453654a809f07be0f845dc4c1ba4122bf4427815f95a2482457e815f101620e4580888f15f207161b3914c82bf306c2bf855115a2169c9048afd0af2027c52d889911222be458080c306ce358c2ff8c97144a288c51780dd01ce31f46578c730b022154720843109ea0afc4578bc911fe057c0e292151f262bc290aca95013e46cc5dc83df0f823a720e2c1010d4e461c1f081c4a22f358c57c4c1b95a2482457e8c1b1602223c57c83672429306e9048afd222e2b422bfcad124122bf405780ab011a022c0478ae511ea15fc57c85dd18361c2c44786af1602445c7b7521b949248666a091fea22f1904074911f1187228c8b5457f95a2482457e88c30afe202c8a6457f95a2230c47a8ae524122bf454a80af0156027c046808b14b6)) (q (ReplayFast.packedGroup 6 0x2b964238fe2955b14bc5564ac18ebe2b02570c7151b352b763ea91ec95b3029c8704ad590864362568c03b21c52a5618b90f084130ad410448f585da40f2055c52501550e5610b8394914f083c8ed46dd80d20054009801713c912be45380ae824303348e440af80d2004c00b8015148902b65958243171902a60348cfc813b005480b408f8c96208c5128c7d195e12ba046cb63173a1ccc5b8408b84521caa034c06915ba1de4045835b06b22be436e8ad08117027457e808b1c1a2be2045c12111ea202c185881f144631cc04e8afd01522bb405780ad011a022c04788050ffe22243d98b0110d61a4c346920515c923d6392809d15fa1c8c218881f144a31f46768a950c6a36ec47a4a95843636c252dc8f7135912be42a88090b01027604e8ae10e4a086c2578ad101522bb432586dd15f20d6c6b68d688dbb01a485f8adc895f0f040548aed06b203a419b8c832335048604e8ae08187201c435409d80d2394a036c64b1faa36ea034c06901862bf40548aed00da192c5708443095e3a82036c06d0242291a036c0c315fa027457c8e0b111a2c0405680af0eee1ffc3d980a915da01a4240806d224236647288ad88243027457c8e0b111a2c040618afd013f32bc88f409d818602a405780ad103202743ab8c131136201204ec0ad015e02743ff877b15aa0d9404f8ae501522bb40618afd00da12040348e1b102e38046308ad90886082c570409d813e2b9409080c315fa01b424080691c36206c5128817061628ac5f188f5011a022c04787b30fa238fc3e58af11a621cec57a8eab107626dc36e87eb10ea1c942e886290422033c7b7809d0aa6110c57046dd81862bf404f8ae5103628946578121145e22ec676806d090201a470d80af015a20143bd8ad506ca380436e8ad9180e0f041288a428dbb01b424080691c36030c57e8e0111022b646df8e408243027c57280a90186206c5118c7300da12040348e1b103202bc0568b01113620043d991211c05027e0618afd103202a457680af015a027c580889b100220143d98757191a366204fc0af015a304c40d8a2b14462f8c02e8d270ffe1d8c5788457013e296c090873c813f02a45768c1301862bf440d8a2b17c6288c02e8a2f117602b40578d270ffe1dec56a876315e20d9462280690862115c245809f0922011429b84f105c2095c60391311db238440f181bf0819048605680af0ffe1d8c5788069090202a4576808d0116023c036880d0e2a358457a86870d122ecc3d18f6f0242112a04fc0a915da14dc2788457152a027c71d8cf90e721cfc0e086dd0e2a08bc70787af137a2ee2609c0af015a1d5c3ac8d6a94b718d40618afd015e02b440d8a25145632bc5f18e4115b2304c4008e590f6631ba061c0690862383457c80c31602367c61b863511ea45f40af8ae08187383457c8d4710c602a4034848100da0d6c061877b0ec600245788ad914b639465728e011c37109c2b2844a8187383457c8d471036289467680a915da02bc056808d0116023c39287ff04361ecc6bb8e8f15b23dbc061837d15c9030e7068af906b6351c40d8a2300ba289467680a915da01a424085a70d26030c7768e510bf6164c6d8cdb1065d351e7068af901522bb405780ad0eae1d7c3ac87250ffe2b54578821b04461ecc6a38af506b6210440f8a25144633b46398d7710d62b643498e1b15c9480e18e88169aff078c6bf4e5f8aca205a72ec32f066e0c440764e5b81b60cca70dce5f1c01371e3d58bca9ad30d6c1e08e5a916701141b1826a80d31c8c70d876300d101ae18b83ed069501a63bd806915ca2bc43ab806b14b62c044108a25195e33b4395821b1ad2286c72e8afd1112367c6d088b31b8e220272ecc2515b243c440b83ad095e396e5ff885494b702a45768693104628ac5118be31cb901ae1b28ad480d31ddc3bd8af915aa0d7c3bb87630ef61d5c0348ae101522bb457c8af1104228bc45d8a23144a31f456a8a95013e0234045806b14b6023c3958d69045207e410688170a9e15b47b78e5b0c6e2bd45fc8d5f0b06160438a884715a203ac21b843312de043c452832506a6231c1eb82ff080d01a62d388f500d601a42b2872b0b36168c11485d923f700640165171a43636628a6c6971a59445e2f890f586e220ca83fc4290f413e2e07e919298d315b46344f5f84760d2a78dc01901f112be0548aed011a022c047864b0c7612bc5704e7f8812103c16a83009cef10242078bc905aa39b649f83009cbf15c42b7809c824304846a946fb8fa21bea728c0a915da1a4c02e8c73152a027c52d880b10220c441878d0b10d6048c2d988a505c647ea71ac01b0059389671b886c9c232a5404f88d3000623a44ce9171017d383e15c82bf081d37c627b84f10dd136f615e8d729b231a5c83f4d2b81660cc22cac359233512be2b38f6e86fb0c5c7734121811601a40908019054205da090c08d00d602740ba82a2815710a423c40a982422b842578add0152384457c40a981560df4057812115c212bc56e85e70e16022c04780a91602481c69586d48aff0f5c75340a981560df4057812115c212bc56e85e70e161a1c054808d0116023c2bf86b31ede0d6c2ac8595089a364425b87571ced36460908ae1095e36422cac0af02422b842578add0bce02a471244af895e165458044af9be22be41ad920915fa) (ReplayFast.packedGroup 6 0x33dc5b552758aca15ac2b4801f24ea220443e82f70fae49de1fa8014a4eb1af435f91130029471e35f8ec2853b0a7400a4ac583ba10223f6c5650e262cd42b58569003e2b1411182250cea1fb442c4ef38fce21fa562c5650e262cd439587250b1e21643bd87ed9b3e225c0044713903215942b38b6715c62abc53a8ba1144a288c65789a118e61c4c5b988430fda0eb456283d7072221b4653886f24ea1ecc3518b7110aa13dc32387a316da1eb43de8bca958b20645d08a251342288c63985650e262dcc3f683ad0ace2d9c4218a2b17c632bc2b58569003e2b8c53a8815158a06041e6819d16e20eac42a82a1041e13dc5b68725200e1eb43ab877b16d62f2459087b5151e2b848d8886b045e2b42562c819174228944d08a2318e615943898b730fda0eb42b38b67108632bc2b58569003e20548e383ab24ea05e45628b71039e071c42a86350c762da493b87250e563bcc2c68a6b8fe61c323f6c56516e615ac2b4801f0ace205453587ed0746471e10782951a311fb65b3884307ae21b43d987ed075207440bc4a6b8aca159c5b38b73108615ac2b4801f102a01c453583d710da21bc3d9868721a648dc3f683a903a206648e3820d04464a0c942c3e900294a0e2b2856b102a151438585eb02320dcc1a751c7902a086417991c700291fb6150821316da46c43f64a6b8aca159c5b388430ad615a400f881507460e9410a829b0542083c0cf816503322db400a927f16e229ac5b491c70a5e44e28e3c5451de544e6343852b10d61d543da8b6a9de71c2c2c6872a94d720542a7863b22711c4e2b28ba1144a26842b58569003e159c5b388150a9e471c389928500ee0fb41d183a505360a840a8819f02ca2db46cf8015108e2dc43eb88850d0e1af453586108fdb468c5b5471387da0eb42b291c7174228ac5f18a25195e15ac2b4801f0ace2d9c40a8ef3079a06ac0ce81a316e20eac41e8855041e18ec395872516d21634448887f0fda1c4a779c01f00ee4a0c11282c516da1c94803821907561d5c5b5822b158a1c54779873aa38f15942b58569003e159c40a807300ea3464106820f07da0d4c8e383aaa50b01c414a83a307520fc40bc528385421e8c75187e109b94a063b384aea4ff1cac224858f24fb217c93dc3cd079601da93cc4bb179549de1068352a4eb15945b9856716ce210c2b58569003e20549358b691e9e30a443583d70f660e8c1d58ab1079a2db40bc87b5039e3b6c5b552739112367c938c85b24df0f2c33a526d8756073c1a9526b912e01a2934c56524ce2dac3ab856b0ad2007c106823d16421d7c63d8b46a4cf1d5c2b2856b0ad2007c3ac875b168e2c841118c7aa3fb115c6fa4d5790da329c6ab42bb857e47f215bc2bb056d49960bc807703a20f2c14a83a2a4c71f343e780129883181452e8c40a3df2e1431b8b7a80d301a48f7402f80d200ba86ec06921b931b60348c6c8b5701a42d5502f80d240ba68cc0691a313db60348f6c802b01a400a401380d2004a00bc069002d2b360348acc8ceb01a433a4ed180d23b42339c0690ce5350e0348d42925b01a4496404f80d2013a028c06900a12f4e0348bd280ef01a403b52618aa244d440f525f8eda1f4c2358752a4bb01a404e8013002e005402187529b930dac6e4525b80d2199c3318076a4b30eac92bc19d02f149561b58fd0a4a70d6486f525191223c62487c069002e243a927c0db06613ac603486c70d923ac2925c06924961b343658012a49b22845e4830f15e1492e03486cd0d9600545668a0ca49321fc6c98352a48f2264250524598ce4652921c8dd121138263708a731c11490603483cd07960e4c03b892d09a618ba838c069002e41c26cdc069069e1d446cd874ca47f14a491ec56d0c6631a4314923b833e3f12792c1d91e4948e622a8537092548de034866d0ce201da91ad2330aea15cc50a8839140d48ce9188b9d107a2dfa918c83910862df2917c7a70f420bc4151522d87ea48ae03480150026005c4e3522985de0a8a90ac0691dbe31b2906c52508521372904c01d09ae0a92903c06909a601dc33081670c5948163b9874ca3ef04541a951ed84462ae28f0c01b0231476e3f388849f8b073c7e2412f825e47260d081f2a3471d8c3a6519b85321e8a8bec6bd22631f5c43e510386062002089c113012143c60ea80d6a1cf1fec82dc51d20b5438e1608308a1c317742e450d984961d32844c9b7148e21ca839c2cb074540f669c8f78a04f31cc4b6886f10d6183c17185151aad405e27e84de9fcb18cc314819f02ed3f8e03886849f8b03340bb4fa180d2004c86e4ea196ba3a665c0859516213a3e7838b5b0c822dd272cc1e91926359272ac23f0695394e0748359234539460fa81f7034201340a54e3f834e0f52708c36d0756084c1264e0d85de1e8a6dfc3f31b7d382e3658e038fc221f26dfc7e310fd36c60348015002e004c50a4d9b83aa2f4a259c4310965364e17a809c9ad7045c2e54d4795ea2c2a04ec0690139349e020803f06a52606406898094bf0d84839467f8636297a33dc67b00e619fa67ec02523c131be422908898c300ec88143b9907e0ee2002c863000930de4208fa0951700e45454c138eb23a32264c4c923ed301e18690e6960315a46c94afd95023f9257cc3671ca92bd61ac8e9895e30d5c7e243bb907e0eea576c84b204d))) (q (q (ReplayFast.packedGroup 6 0x540b981d90c5e3aac2699322a6970c741799349853608629a3c3ef07e200529a0d31126814cf61a4877926794d1654188451681383617b8e0ca6870c6410c5341a5ea2e7299ec01d08961c8403984fb267a4cfe0ec81d10c5d4cf600c8015015205dc1778631102a086299dc3f507e600520cdc19b02ed0d261a485671c4d4ce60048b40a66f31cc8d84d9796e62e446cb8b549a470c346914349803a0d242659322a66b334440d5333829605340d080f8a6631c5439d532f97022cec4718b10a65b2d7c38a8b5ca64315b42e443498692026c04c932107ed4cae59a8551166518ae00e80190ada18ac0bb8073089612ac24d85c8a65335845b653218692026400e8019264205dc03993238ef2112a990c6c70c5d0d2618e88b506914c4e22b8ae0a5eb20e44208b94a10342045c9474791221c221a4c777063a007400c83d70eae1de4390877b0ec6112c039807509f613fc75193230e8e1a1c36086b10a5e4bd442f885901f20eb41c8821904560d2419f870726264c84992932724ce2e4a993c35b10454c4e5cd8b891aaa2c6297ac09b263549f65cd8b9d16ca4c345c44747a64600743bc844b09f63a8c27f87630e420c741eb84310eae49f41be862f0e8e0e7c3d987eb043208ac97a870f03ba4c7c9898b9916a62dc45ca8b63171e0d6c22b88410e2a3b549305313a63a29244f78cd526264c9640d8b8ca63f2e6c5ce835b0782332297ac22b25ea4c7c5f1931307f14bd65cd8b9d25ea2d92991c7790d8e1f5c1be8746a643288c5178c73117621bc42083971e922c4a1fcc3f9171d4c7e5158a4b263a2e845cc531da62221b298dc3092633226c40043f997022e345ae83f916d54c5e5ce8b710d262e1a98acb810d262daa989ca8f0e7e2d3c22b8b6ca2171ed488552679082499a987d30f16e54c4641c883b172d4c3e5c4919116c94c363258e6aa6172dbc3498b84a6133234437527da60e132c93e53078c5e0e4c42f47478e420c7400e844b09f613fc3178531073e11ec3a38218a60b0f3403b5303894e4c0627f844aa5ff0d541a752fd9432297c88c52fb80ee134c3d052f983aa073c1d552f7971e19045bb52f59712092411d8b91165e1d6c1af83c1011d48462b99210a5e70d8467541e183c21b8c978c1c102554bbe11792ed8f721cea95dc015257544262b391091d5618c238fc5a301b21c7a975c8010ff60b94160877b06114ba66dd85810aa62d9a973cc6b10414b963ed8884a5c71da464e52e18b92172c23a810d1f4125764ae83e69ef705547bd52df8d9a1b2c04e52cb820e0dca956c31b0632060a8edc1d3062e0eac79282c50549311e36686cb188e21e443a80af236f1b3436591db049646dc18c92c30ea946de1258353236e171c55a51db8636004c12591f6988f21dc36586cd0fa221fc1f980ae90ef311c43b8e90988f006495a8c4707e60fd49564c47a56a0c6c442874923ed21de43b888523b64a6476d92c30ba22b3440a804106a521de1f983f510ee311c95680af012a4b2c96ec3490ea94b6e18c8090a5b3043c2ef85cf1e3221f41fa8bd2a5af23e40ad51cb8fb2472a96ac23f06a54b4e1f983f5002d00b62d08a6300594b4611f83508267168c099859aa59b1bd496652cf8eea119c5d452cd8dde166a965c01708de2b32961c47300854a6608b9298a36f46dc1a991f725324b0c01f51b787ea46da964c36b14de051a963c4751da20fa41f580aea57b4ae495e52c59b261d42961c4730ea94b0637a86f310014afe3758858a57b076429782f72577004c00b8a06a57314bc0ec82f700294ade15b82ff04d5411e0f29046a56b04542b885d0a567246446352b1996245b2957c4db245d4ab623984750026010a623c249002a1f9462341a3834607ca955c0170026005400f52a981660412953c63b1c6133de1d8890319ee258a952c7d90fae4372951c04f09694a8603b84490b3533861b4804510463384094529f86d20114455529d86123b4a94dc5eb246e167a94cc7e50fce3e82566cacd0ade1742383ca6f0296051438385faa40f1ad490352978f9e0c143ff4d039a061b928a2c5511be944f63de91449f0344b47c04c138f6a1c546094e578aa244f440d4df79d9221fc3eb8fa08807090c1a743f98d2620e4325929710aa0fe440f8a23145a31cc7268df71a150fe634983f90806395c68552978c9620e43498a3b146a28fc66a8c731c9a207c68583ff0dc54a563fa82cca527154c31b8c96a51f4a3c31652918ace354c947c62902da134c03b43b3878220e44b28a3b1492455c2048d5b0572479c0c783b299e733cc197528d8bae121a78fc3cb1e3d4a2e4458f18a5131e242f6928786da20ca941c849108e2cda882d1050476010293bc5ed0f06278a93ac3ad075e303c59d52678f6a3a145474cf7995e31023f6c74d1f3a1d42389c35b174228bc45d8a2318e62894657856519ee2dcc3f68b710e262cd42b38b6715c62abc53a884b07620f747208409080e191432382bb1792479a637ca25195e0edc1868c6f1c8133de93388910aca0d6c3f68b710e262cd41d8856716ce2da46208cf717e9499e2b2835b0fda2dc43898b35076215ac2b4801f0ace2d9c93a8b69188228ec66a927716d6499c40e5277a506220443e82f70fca49da941d2690d9e1f942958da6a4d3075c0ec8eda99ef15943ab926724d2) (ReplayFast.packedGroup 6 0x28641b28cca9063209c70682f30ada205c1a4849b0b26496c2e581d5019e3d0401f43498036136c1a4449b8a9a433424d48278eee209c4188443087e304c0ec82f308621d8c57c93990cbe4e6a9ccc63507ae1d5c9cc4af99062304c0ec82f30e421b04357801726a20bbc1748af9125a0b3442b8eba95f3304c357882715f1372e3308076904f20c44138c1290631ddc41882f3271e196c60981d91b964e6e369934b81360fda6e5c83105e64e3c32d866518262be6360935103b24d2a418c2f3271e164c2cc8667088e196c60986170c6a21e4363935115f220c419c881695f321e40ec86870eae1dec75d8a6f220e005400990eb121e372c57c89e6a6132d8c2a88b70a60f024c9834c1385e6304c00d8573261148a65af922916c94e669bd93918a224e247209390873f350466a839ea72f2d8459f8b9316de2e342a88dbb0e2a0c3480a5395861a297a9c9ca3b146a3354639881b10da2e6a9c8cb6302be2dc2914d1b116b9304e91482f3271e1d5c3bd87630eee304a8bccc751b99304e32d8665088e29bc2c985990cce159c1eb843127224c848bc8c1303ea372a9c8c4790132147c9a5522985e64e3c2b392288afb2d2c2be8b80a4530fcc914538f85e64e363bc854ca71700249c4cb33265639aa665cccb1b7548a691492bd102d3d0614b8f4100294e16713937f83aa0744048831b01ad4df68198384a6970fdc44d8ebb85ee3aea984c42506914af618c831b012948a66098eab00260d22609c09903a23aac31948278d8e4b4a1cfc81b16c236ec5b7439d96c62dc40af8b98869318cc0cf81d102ed0bce1eb875706920bcc4138e0d18260e7c221934b257a0e749c08095142a48a450352bd8ace0e7443d87a30736205a1cec567073a354a609c85f07960f341c8807709f61e9a1cfc2f31c1a209c1a483d70eae304c1cf81d927024af43be843f140e285441c9384a57b0e7c0ec82f31c1a304c1a483d70eae43543d0852f257a005c6d8922990721ddc7a1439f85e6209c1cf877921a9304e1f68826873f18bc1cf87a6904f209c9a582f31c1a304c1fb4f4380264e12609c82726960bcc706834918262ab443c887b0d661e8c9a882a305822002609ce0d1aa6304c0bb807124521e8c3e583f6904f0bcc706834908621d5c7a181d9155a005c1c7877d261236c44138858a6130764009801724561a1c1eb883f26124c1e009890f002e286436186b3003e4df48754f4385e60d249088779071d304e2ba8f4300250e3e86a838f0895209e43c83f6871f01d491742f386920bcc9bf885910be0e4c1e583cd071e442403b84fb088a11046c39307008200fc3438879069e209c609537f85e64dfc2b3839d22114e16503868727094dfe3bb937ea70f37ec8d8537f86924dfc1795309941a4c24503538590de32345065383a43a4d8c31453818026149c6c3537f8eae0fb49bf868723c61de4609c37d21aa361c50687631825478e18b91e29b0f15d46c34c13940e286400f89f913d2304c4f2537f87ae48749b18629102a15cc50a8a0700822834010803d006600fc40d834f19aa0d541d9537d8aa24c324c6cb9b16aa2cbc5c88b731632115c4c692f2a2f34dec40d8a251456288c66a8951188a2f8c639917926ba46c499f8b8ea6bb2d3c5948b8b16da4dfc589533fa3622cec18683b7206945e65528b43172e2e745aa8b9116e60c341db871508ae45e439c4c138aa2304a24dc49b2641435627d842508950bce99f834921aa0fdc04d93231d560bcc42f8631033a3a067408176a6332cfc186838685e74cfc86a83f706924c8c17984431d02024a179c77726fa1a1c99f90d507ee0bcc17b809b03360f5c3ab931926ba1d549b793091eb94c6686a937d267e0fdc17482f701361abc9a89318a6ff115c802537da67e43541fb809b1d560d249918628a6f72e6c5c98b5116de2e349bcd1b108ae37ec5705365a0ee298286ad33f06920f5c86a84430ace44240a880c726ca21e436386b31b12205c552830b01a605dc0498a15005600fc4e38a1303320ec419c8387028a254488c89631e9143563bb90d5267e1b1c3598eab10f221641a484310eae4dd440b863101a60fcc969922b1b6243ac7588a1926ef0d6c10553758a9e15cc2ba9373942a2864509930d14194cfe04c8eab267d4dc6552936f1eba20745128cd512a23eb45348aa315ae0ecc5a04fad861a3eb27aecb61167e2e4c5b78b8d061a154438a8f5d23614dbe5b28b43172e2dcc5c88b9b061a4db61ad936b8e2a49829b4c00916853f861868fe098a33144534536796ca2d0c58c8b9b061a071286ac72106920fd49b288150ae615d4020802b007e4d8c1a7862f018e05dc0398199089643542558781028e0dca9b2c8170c5a18a406993639d56109404a535f8ba64d7a9b0c5670c5e031c2cf535f8b96121c7d0811508de010a9aec49b26ad4d6e2cf80c722114cf699e8f78a6b33aac3145357884611da9aac0cd02314d4e5ca87b5171d4d4625484ff01e94ca6639805d10de20244208b4f26522e2a1cec39d102d4d3e3638629268715cc2ba8094953b2a7442f419b833621144208b3c83372d0c4248b96818f031c0cd4aa5954a2d044248b94a64715cc2ba809286930d24991934b002a0bbc054872126854d362df8476a69707640e88d52a67b3edc5f653238692007499e87212696)) (q (ReplayFast.packedGroup 6 0x2cec5938f4316220d945c783b11c82102415d87ab03ca24429efc18f081d4f669ec932510362e4c9eecb5116c22dbc3da87151b514f665128a2318fa31cc43593d70f6a2e3c5b58b5d23222e029ebcb9516da2e0c8c88b5e97d71de406987630ef60a74149814f278a112c03990d5154a1d5c8bc835b103a28ac5118be318e62fac3438e73274721bc9b8d3a326412fae3ab862f02a23f1474d937126423d0c3da871517d54f165a18b9b172e2e745c88b2f16aa0a8c186835f22de28946e653a5813a3e841a853a38f6a3d0a9b0c52b08f1121e35785d326c23aac2928486a63713bc80452c1a6ca4f1293ecb3d151e2cea931c57522692886066803e853b0a4c06987210eae1de43b1877b053a02647558a20a2f32cfc1ee937a9b2f2e6c5cb8b9110361c545158be31b2d0a7604c8eab0de611e411a844b09fe0a7211ac56d04691c1e5a08b390c962cca153c2a324f90a7696d809700ea0a9c03980990fd21bcc552931b0d6a0a74317815102e2071c048870b043203e49b785ff04561c1c1aa937126423d0c5478be31456206c1ee8b3e9e870f7459d4a218ace400a379c1d70de525169858b9a8de7073c31742a3928a2d9214ec6b527b218ba149c29d0ace4634069877b0ef21c843ab8a2105264d448bc889b071d0a4e2b3918d22f21e8c9d49263268a0a4c6a982a30b3e4e8c91583dd1e850a8e37a86f3071d0a4e1518d1905264bfa931c567231a4ea43d192bb140e4e8c17282930b3e4b0468c816b1aa545e63d987cf24c6005491592bb20e2243c4f4912106ca45e2510c29d0ace28821c7d2eb0f450a5e8908b41052e2ce214ec779029e43541c787a10f4e084c3e6829d042e4e949eb8352a7b706b403b53d9838e1c3a8c6c4d923194f5e0eb862ea31713648c553d596721a4c59a433d867a205a9e9d22b1ef24aea9e2c2b31221034e6cf80d2a7870c6c04953af87160e140dd815ca60f3adc2255135902a0d4c04e93d100813cd65ad8b69198a2c3a069c4a901a50a361c5838705b60a32740d19116660edc1dd8a7116662d745848b1f1c82116c1b490df09ee41b2631c83f275d288696d881689531b240a7918481a7053c254856701a61acc31486b3112244d43e5888281a7034c3e584a90ace2efc9d484470ef61d8c0a78757230a3ba4343881706160c6c6318a21142a284c4e3801f007a00cc50689d713ca2e841ad83b11e6a20fc76c8a25144641bc4ef8dd119da01740598fb31dda41b2069c4a9088e159c88480c70b3e15e40a78e810d0e1b0c300811b0ef61d8c3ab88171d36034c0c0830b0632318c5108a1513ca271c00f803d141a275c4fc8ed9076e0d7c83787ad0f5602cc7b94e818ace4ed2254c721029e4c1c3598e81102a15d444293c5095218bc2948d931f420d4a254c17700e6066422584ab09521c2a740d3070d6618a431690d5095612a438581991d014c1e0a784310eae4f0c2a78575260e462498687e327524c8a986c90f002a43ac6d8930d14314c1e2b68575102a153c9839184a7a320549cdc24506a54c1e21887570ef21d8c363868727364c1a9e4cb5d16ae35845a2539b802a2a949cd824506a60d5407e93c917322e3c5b88ed916a54f269e493cf970a2d843259396a7934c9c511805d0b662da459a820b16ad4f1640a8ab926450a8e038816b01260a8a9e1d3c3177e4f143c093c9102d4f360749334a7973dc457553c986320c6c50a8a191426271c50689d706be082a9e3cb690c962d5a9e2d0d5071e4ef400a53c3829e10c43ab8817276a1b1c755863101a60c64983c6c7260e285289aceab27621b1c4414ab5a26a206a522c0af156a2912837d06f10394f06062803ea77f192c5c053a3a77a134c9d487a305264e8a9dec7a105e21e9a9ddd3451ce54ee611c8218a76f2dc45b18cc5162d4e3e3f182930f454b6e18d92daa6ab4e3c11f834b06a60dac9aa53b5910a4ec431453b38d5e121a9d8c5291d554ebe1db838aa75b0d541a853ab8b9a031454c53a9853a1e8a9d3c0910222035a9d2c1cf02e20d4c1098090a5970d4c1a592cb007d4e8e03b82a301e2024a9ccc629273218c29d0cb71171e35845a9539f964e2cec98a8feaa73b2db45c193211a154e6e1a6834b007e09147d0539983a6031a703cc731c0d4e3e00990dd013a0d4a9c2c3dd16814df63da9120a6430f7459e52ff802605da8aac6b10a6143361f4831722a9304e14c87a6829f053c8f18c129eab14c400b4f4196da1a4c5c14c13a71e2f1c0a74aada3621eac3de8afc90f746c498a48318d864c82413c1d51f41126e7aa892c85e71b0c24d414f85e6209c706814f06922ab40ec8016829f0bcc0a78567271918762c990cc829f053c41382f3271a1664706938507ed0a5e6cc8b34829f209c17982970eee053a19cc83f07624df472042978c3221ec3d0414f904e0bcc281863508621d5c4188349029e198432d80770a9a1e0419c854f0aea18743d38297143239ac5064af99c822cfa19cce0d15f1053e17988270692304c2b386670b32164c92d8e0d07ae0fd40fa8f41102e4af418d8339121e48ac875802b029e0ebc6aa9118869315cc1a44c139062209c70682f30c6a10c43ab854d0f02304c40a85750c3a1e843f083f52676364c7d092ab121e4bfc6658a189827383431a843115f30fd440b92bd06320c6c9559071121e) (ReplayFast.packedGroup 6 0x18d421887570e4210fc1668f35073a053451a8de29e6b023c281866100ee186c0a7839e9d03186c92d839f862e43e2153ca9d003a023c30c850308621d5c5d98bc523164ef43d98a6b150e005c64d82a7245e01c416286851c2e216a153c6c90d0e18d414c892d054e0e7441c886b073e292264dc443153b023c06983170c2e205a543c6c10d8a005a535c6b10d6a005a2fdd3c1170504e636386c910fe1f6400b408f8eee04e42128573011e18a2254cb9517062c4c64d93211e91121e535870a811f04e421285730036478c047863120062a721a3cb9327ba2e32154c14d1446206c7da414d98e601749d18b5516e62e441518d60811f023c35986c7027215cc2129003002e1b0c00e935d23c6006c3188a8700e20aa40cc814f0fb22a942188757087e110c3b1877b0bf629bc40b887f0fea0be41158347067605342548487279e2e62243c81b144a28ac63e8caf19da31145f18f35276e356c8468ea11fd6192c38a873d15563a02047c139084a478c9ae8443087e109434384310eae1d8c3bd93c5090e4f9c5a18b9b173a2d945c48b2f07620d9404753e7954a323459f8b9916c22e14325903ca78b2a9434393c522f2323664693a3a74621aa9f2cc5304654f1e9e38b4ea7c30b9c16653d984960be29ebcb4f1af64f1e5af8b8b16da4eee2a88d60a3c7478c09c539f8a4214bc4004e339c6621ac5c98b51171a2dbc9c0ca4926eb1c549b9c9ef18f14d762b99003231a4d269de8016a64b2234764530395ea2862777c31d1ddd44e60d380d6a1bb0c749e350cb8d920c7c0ba915927013a362a88c369a4f4f6415349e78c5218b427d816d00ed1bce0b983aa89ff2ee42ae90ca8957091c00a413981a638043bb813889534d7463f93d682731d8c2ba8815029e349c0698721095212ac2b3930321aa15b42fd926b08f64e7c225807500e620540a793bb0ada159c2fd939f0bfe20541ea8215269245543f5870f02720d4a254c7630e4215d440a814f0ef21bcc2548d2701a6159c86a844b09fe01d4039856d08f6053c1ea939f102a0e9410a862326921c243f5915489531bcc2ba85670a9e10c43ab93730ada159c379877921aa153c06984310eae3a8c3bd84a9054e31ac9a083f927b2251440d8a25144631f463993d70f6a0a746cc8b571fd639aa254c6f30ace1de486a881509511bce069926b0ace15d43bc844b00e603e42a784310eae1bcc506802b143200fc048933501d207d40a389e68de715b42b380d310b215d43bc844b00e603e427f90d50e4220542a7814f0eae3a8c6cf877b0fd629bc9ba86870c46441c1d5829b04264f840a380fd0de6437489c8a23264e4c945a88b6f17362e4c38a87b51d1944e63438c7300ba16cc5b68b73108244e29f0c37306954dd62b6847b102a18bc298817326e94f1e15083aaa7873b9c3694c6b97322e745c78b71172a2d4c40d871518d54eee35886f527754f063258b5ea77f2e645968b8f0f6a4c329ddc01526922ae41738800a73f05cc35a862ea6934d2400a5375802a0a6c1228218a61b0d9473944a98ef2112c27f87470952034c6c3814f0862205c3ab854f26ea4614363862318464c323a3c6b30e8d4e463998b6aa71b1bcc08c5389a78245fa9adc567273244247558099018d034e3bb80d2a2532fb45ae4feba78e2dc25f6d3bf171d187640a863120063a6a12ac88f2251034e06982550cca4e3212ac76304aa034c30e86350eae1de43bd854d0cb63fac5f68b3ea60f2a3c5c94bed970a2cac5cd8b991c8240f452088bb17da1e6a81ed03d1c813fae31a865b1fd6159c40b831906362a62956ca8310a93fae40d8a25195e0c9c5a08b9d16e22cb45c388450d263faa638cb3f17d7390469c9120864f2a0c42a83b1223e2d0a179c32727110a765a58b6917022e0c592871518e109560a780d3053a159c12a9185102e3ac418c93c284ab053c069861d053a111c17985670c6a10c43ab877b04a920c67118b9484ab095440b83190636285212ac81b14562f8c6228a25195e356c403883f16622c6c59d8b3508ae35a412a849085e720c4774852d08f10a7631a84310eae0bcc14e8b990c572d845b78dbb1a8228ec57c429d8c6a4e42069c0d310be1de414e9306890f15b43578628853b159c149d2ad102d095e545873c81a7034c3b1877b0ef20a741498aa5029e10c43ab82570c56121c0048b3f167a2cc458d8b4116722cec5a1835f0f6a3e0c9dd8a2514561a1c6578c4519022c1480486d91ab526365c0937d167118ae3ab862b0d0e1abc0049369167e2cf458d8b3b06be1ed49dd462b889601cc86a856d0c5618bc7e28e9b0ba20d4c23c809b0499095e06987630ef61de414e829308621d5c5f5898d04ae3ed68bc8b9a84af095c552881b144631cc9ce82970f6a4e7a12bcaa516862e745c88b2f16aa2dcc5c48d9708ae206c1d88365144a28ac5178caf188a22ec42a848b09221b7c12b840e98e30d7c22b8c70931b1d5c21887790ec61dec2b3898d22f21d5c21887790ec61dec2b3898d0dae15e43bd87630ef210c43ab860527c2159c2f5935a931b2d0c5cd8b9d165e0edc186835f20de3ed44c64c6b8f6a31ac63c53e1954a206c5128a2b144628bc6578c4517c631cc45d908d26ba4f845708a8f0f6a46c401d82df27c6115443581c31192115c4ea86a8a7c70f7459853e19502)))) (q (q (q (ReplayFast.packedGroup 6 0x2e0211bc6871036288c639886f06be28b466f85670af2181436b865b0b36168c2f580d916220114643909b046d095e40d8a2b14462f8c639805d10d621bc69687b515e62a145a78b6d16523bb422b8ed904ae35821a3c347103628945118c7d195e31cc02e872110d621bc9e38b8f169a2d745b582e30f76154480f8d75037e231432a8486918b36bc42a80eb078e2bf2390cc7300ba21ac3da93c681c34d043bc814d0eae0384462872117362e7440d8a25195e0df46cb822b062e159c8dc859b0b4618040a08133069d1c8646287790ef60df43ab8c6b0e422e345a88b9316de2e143da93811b311c863ab8c6b2682206c5128a23195e31cc3908aef15762a045c5931517024ca443587bd15a30f8446847219036288c02e8c7314562f8c3908af3150a2d3c5b68b291706342c349845723663b646b08eed04af06fc406855d04ad1c863d6881b144631cc5158be3144a32bc3da8ae1151e46c43d5829d0e4221ac16f8ae314ea3c548744aada1f2496a54ecd53074e0b2c92d48c581c2159c0a6865b1912166c1fec5a30bd6392a11bc04506d22e2c55d8aef1036288c6398a2b188a32fc5128caf03ca0ff411b913d138a195c279931a846f4c7443583df08021a944698c53046d0ff642a82bf07fa21b46538aac8fef1ed474543f997f21144545439d843a0c3c11688d482bf135400b413780ea3f8a070c0e10ef21dec3ab813718d6057c57f8a9116ca2e6c5c4839d1035057e0af8c6b26820fe43fb8b93128a1ed471947f787f20d6c9938a2318e618ac39088690f6a4f5a390cd99053918ae7f58f54826f03843bc856d026e18a405585d10b92043c301439d8c963cd209bc0e10ef61d5c31a813715fe2a445b28b9b173a3cd440d41378c6a226c9a0813707ae0e745c68b9917261ed49c98d5a873b0d6c9938a2319aa31cc1ce4137862e3d1c1d283a3033e1a1403a850125d60bc4152821522ed038607087790ef60df409b44878f5a2bf209bc75702be0f5c18b813682bf4d049bd851106b64c9c5128a2b144628bc66a8c7d17c631cc02e88bb073a48a457f8a9115962e445cb8b2f1b2e2d545ce8b7305464c7c2d68715187e08bc6ba8d61036e233c15d8d72826f4d043ab8137090e2a245618af7171a2d845a88b9917264dec5b7855107c20f7c0af84571476413c2d688c4826f1d5c6cb822b026d121e3ab9327144631cc5158be3144a32bc66a835b073a04dc1158487171e2e2c5ae8b6b0f5a1eac2d6855107c20f7c0918afc890f2a3c5b693d710d2349a09bc34b06a60dcc09e8137090d0e7617991b115de2aec54083b3171d0bce5798abf150a0ecc5ca42a985960f52070c65d0cc201dc15686350dae4d043bc877b0eae0aa45468ac715f62d8c5c78b95165a2e645ce8b530e2a1ed49df8365103a28945158a2318d631f45f18c730b4e2b8497780df2362114422a8ad107c222848228dc301c2325a154c7570ef20df431a93411fea38b40afccd502be4c9c5c6845716a1057e4f78cd5264e057c5cd42a785960e9a0afcb8d15c22e4a0a7c573002e05cc319414d8ec6023a069c2a70499023e3bb814d029e4614154808f05e6197c0af80d3087e0e74390892d0c5611645e282c510b518ae3bd863508621d5c9c5819b22f24dba1cec08f02be034c21282f30cd615cc0a686331f8a3e32179c15f01a6108c21282a9029a023c31a87f7247a10c43ab839d05e618aa3fbc15f01a610942b9814d0c66023c154843f084618d42188757153a2ecc3d987f7073a0bcc638cc7117352a76319863508621fdc1ce82f31f691fde0cf8fc50ba1057e0a6814f0eee461439082a9029a023c281877921aa112c2b984230c66067c0b9807702be0f2c42d87f30fd62a7494a415f86fa0aa43bc90d5011e140c0a6844b0ae618cc0cf807718261c8431a84310eae0e743fb87b31fea378c5c6815f16b93fd65b7835b1ea9378e6f189ed17c631f451593271b762d827aacb6f15c629d45ab881d1e6b46845124de39bc6388c5a8815f1689378e5c9815f16bd349e998873f08ae2d3a3fbd3410552023c281814d0ae618cc0cf868500ee05cc2118635029e1d5c3fb8d27002e0a4417c82cd04560eb442a8a3b13de33549938b8d260e2e6a693c54522a91fde3fb83031ea9326e5b88b5318f22e3a646c7150e792a761488f54950f010c01f85ce8553159c1544a6b858a1e9a51bc37b1b750aa62218e0101a505363bb814c8273223409c42a785da4f820a6c2a714d6053c047861b029a24b454e82a9150e30640cd82cf055a197c64d86870c6a1d5c21f8763191a2a245618af7170a2e4c5b08b9b171a2d449d18715146e29347268ff5199a46743714c8d94d61d8c0a68a9d054e053c047861b125a0aa45438c1903361a1c3ab8c8d14d605343bd814f011e186c4968a9d05522a1c60c865f26d130661e58c18855329ac047814d125a326c1538a9d0c36053c1544a6b811e053432f892d153a1b1c364888926a2005c4c9c7d922050aa63438757087e1d8c1cf819b055105360a68993054e1b0c64d86870eae1dec3b1837d27ce4da24c9c08f0a06326c0a6868503560a9c54e861b0c6a1a1c53584310eae1d8c1ce8c0f154a264c9cb4a6ba68210c43ab843f0ec6349a0a6ca9d14d6023c37786ed0a06198403b830310021f5417882a70d664d043578c9b0d0e) (ReplayFast.packedGroup 6 0x39ee1db830d07092a761ee8a9c9c7729a456b8b4116622cec58d8b3519c20d7c40e8a2318e646cc02e8a2b17c6115c63c8e3b1ce61cfc407871703822a2c0598def878241ba36cd3450c0a169c36c8ac715f62e3c5a08b2d16a64ce41ee835f0dae20748c18a23145a2c5c6398cdf008a21b44378ca70f8222c48c392f08db3181436c8aef164e2cec1db830d06be002440e86d7230628945168b11195e33b466f8a5f1c823f3c27b92c08db315b49a286d900121abc8c18e7b1bde1ecc3d084db01564ad42e88117275200fa73dcb03076e0c341b0906f14be03648f58b1e9bdf0d7c40e8a2318e637ba36ccce116360d7c40e8a2318e628ac6228cbf16622b5c5518a69268a39cc43686871cf62ce436c8b0519021c1c74246d98d2e070c1af881d145a39345158c45197e289465780450cb22ee44bc8d5b22c607a46f886d91e2d39ee0e18ad71546169c30286d723062c1402286591162143c22a84928cb308bc32c4ce18f6628ca5fac491092613b429e43e58eae03843bd87790c0a2fd457f8a9117222e6c5a19369173a2e5c597830d076e1b5c1af906f103a28946578ced22de39047fc857b05660f925face7b17ea2a946708b8d17262cfc1ee8009076e4dec8d8856d0d5e291c316895102a24c62670c81b154a18145128a2319aa32bc676895118e633840048e410dae13dc7608f3526fa2ca279ac3b7061a0f747fc835f23623a744378ca7189e0acc5798abf226d33865118c7314562f8c5128cd514d22b5c5988b3b16362cf493e835f0f6a4cfc5708e731c46113428b84510d0e070c59a8a8b0ada0c442e8916f01fa043c05c8ce116093b067608b8a9e030d740944bf58c6a3c045cd8b43173a2cbc720835f17e93c067808e7b971e2e645a08b95165a0f741af8e7b23613c0631a8f01171a2e4c57c8b3f146a0f7499b4f018c6a3a12760c3dd267d3a1628883269c67496c6a94dcb9db2407c5ae42a985522d4a315c4df1b0d14fe7828d5a8a0b1c5439e8c150c5645ec22b82a9968a192c5a54257829a1cac12b877b01c2286c6e582290a0a08a450d83ed063a0aa41d54505863a053429f83a90fe605b440b80770c4e14126e1c6c72261095e070814d0e56095c6e14c1596a6115c5b8425791221dec50d82570452496c18e8f471829095e3bd8a1b04ad38b626a86329b870534395877b01c2286c6e18dcb0452496c7a3853f863a0ea41d1816d07de4d1c03b83090fae14fc4004dcb8ef6286c12b80e09b871dec50d8ad104af0b2c54a40e1829a038412b872b09362a863bd87eb2015126e24d885893af12e43ce43f987d64a121c9c03f069d095e070877b029a1cac50d825717222e5c38a8393044a0834496885910be1fcc3f587f5079a01dc28284cb07f2275a1c9c75701c249ac5cd877b029a1cac9938a2300ba28ac5f1877916aa2e241ad8b2f1722286c11482cb10be216c6e186350cca1fcc3f58a0716ca15cc75f8dcb15420e4a6e5cdcb07f30fac1f492ba872710445488aff0a0e1354298844d08de1cf45b982a315161a546b0425781c249ac3bc875707262e345c98b510f6a21041be930b04ae2dba1c9c77b029a03843958a1b24d61de43ab83f9063a0894106892d10b2217c3f987eb0fea0f3403b85050996275c1eb83931c5a07649e14e2d8c5a15b49938a231bc731cc994931523623d024ebc31d07560be40b9801487f31dec070814d0e56286c93587790eae08a4165885f0c6a19949938a251456288c5168c7d17c631cc7268dc313ae0fe488e86170c362a8400b83e9054d370e18f90aa93af0534070872b24d61de43bd875704520b2c42f885b0c6a19943f987eb264e28945158a23145a31f45f18c731c9a370c1fcc9f913d2279401e802113ae284c50c884115c22a3c8d883e120460fe26e1d327144628ac5f182290596286c6e18dcb1bc6188418b83a89bc70fa40a74dcb84520b2c50d8bd89b871354298844d08de0c5c1d183d726524c545708f409b5f15cc316862902da133c03b4bc582ea487487c83a50c66496c56881ab09fa1a12154c16d055108de87d83aa81c305343bd80e1046e0d1c69392bb02e60fac86e8dae846f038469383470ef6053411b8bc5121e05cc0ec90dd03b236be39582a794360a9c1144bc5846e03843bd814d0eae349c1a38a311789365e98493a0978b2f143d187a70f6618946cb81d9062e0eaa6cbc687002a36c40098839261a275a11bc0e10ef6053411b83471a4e243c395817314362f146cb822907d643726cbc2cb044a0ea418f8a0c921f004c4874c9b8aa2269211bc0e11a4e0d1c3bc877b029a1d5c1be881b0e56286c3d187a70f662a741eb8d97046e05cc40a83aa953b288c6398a2b17c621b474e8807193508de2698a1b1b2e05cc11b862d153a3b043424d979436005411482cb17b1349e3e7912298d738347804ad18cba372a462d07304511c8605585d0890f005c7d091ba868f13643e687a0846f05cc153920681c308dc3bc8b550ef62cbc5cd8b9717222a4457f80e10d0e1d5c1be8b731b2e115c76c881b1446017464c8eed1ac21edc2ae8a8b036606fc98f423786fa038434393410ef21dec3ab8237171a2d445c98b6f0f6a095e7428e22846f05343ab93410d0e0d1c635881b04ae28945118aef15762a045938b4d17162dac6578c7310d621bc171823715a2)) (q (ReplayFast.packedGroup 6 0x1b0c359805f1112367c6d0892d0cd20b2407a881b100228ac5118be300ba372a02fc0e10a221acc3bc86c30d0e1dec0478757053a371440d8a2300ba365c02f838f8f962fec9f8838e9b8b1acc36186c90d8e1a1c51991b914662a946e24dcb8f661f6495580130dba005400b8cf913d1371635986c30d8e1b2440d8a25195e159c1ad8d5b0c6a214c6e283f327f248aa519c7cb14650a7607085110d661de436186c90d8e1a1c3bd808f0eae1fac51991b91cf6017e40d8a25144632bc02e915527ba372c02f829c8a0b2d745f69176853b206c511805d144a32bc8aa93dd1b9600dc9fe8a2b188a48bc51788bb17c64f5c552835b1ab60ec414e878d225214149dd87b90f6e13fc5ad51b9954a2a345638afb171e2d045ca8b2d16a636c45b88b870e2a0b3c22b8365104628945158a23145e2f8c64c88bb0e7a1edc27f4e7b81c2144435987790d861d5c047877b0fd621e45198aa51b8b206c5128caf0ace0d6c6ad863510a644ec2cd8601026605041a6830b0e3d144604780e10a22367c6d0892d05961caa288c0e10a2246120ccc1c703324bfa14ec81b145631149178be3144a32bc5529401053a356c711864b16b9144607085110eae023c2528779103628ac5f18d5307ea0fcc6e1887d2556004c36e8015002e1ecc4fc8e2313d1368e1db922a9aa71f2c88145118ef6023c070875711221fac288881b144a28ac5178ced17c622ec8818d53151a2b1c57d8b8f16822e545b18b2d170e1c5497783f507e636c428383651aee3fe47ef901b043a22a26a9c511011e1fac8818aa501c222443ab881b144a023c1ad8d5307ca1c1a6cac83f1cf514463f580e111220f5c3bc877b011e1d5c2b39103154a031c33386630a222a345638afb171e2d045ca8b2d16a62e1c38a8365104628945158a2f17c622ec97783f507e6368c28388e3162e32045b8845709fe1cf26a9cdc51b29144604780c70eae14448dc40c79aa644ec0e880c6a20738343d188a70e55432e75887d907de440c865831f1559501644493eca8070fd41f98dc3121d42961d8883f12a24292985c849261549263648df7862e37da917caef245e2b6a6fbc3ed1bee49229fbcd9f125a0f2c6d044a58d8612949fb4aad8c362ab2a00cb95150a2d7c8d093e18bf62e52413c3f3239512962b693e1094a370c8c287d9104d4ffe17d9294a7fb2cec59a8b31265635826d1d2ff002e368a9fbc56d0d864f846e191850fb24fdc24353fb87ea36c227fcced061a0d6c1d78fdf136e45d427f53f78d8607540e893f70c654fe6186871ea7ef129439053f59562024a669c15d19a60c029f4c013002e4fa29f9c3ed1c8d4fc69f686c701e94fbe07a8800a7db1f2c43e53eb971e4eec5b1535d89b64d729f4d179142945565a982a922a94f9e43f8dc326754f86361887c943f15cc50f53dd96e23fac9e7ce4116694f1e1f89347002e4f160098a18a78745545a953c1821200fa5fdc4d317f54efe0d981eaa7334e6489d4d9d9b3a46c29cbc81120314e4e1b08b04a71705d404a4f67908a3d9a9c0c9ef151d4dee3348858a6a321141ee83af061a2a72882c56d0ae615d488242198542086299fc0b901d94cde3f5885aa6530fac1d5531f80160c4c0fe93aea63b0e2c1ed815ca6370c741d4530d85de0e92985c30d12dd4c1e25c82810f394c1600b90ea9de3210477852f1925a186460952c1875e3eb420581e702b94abe0a88faca52b0ebc1ad8406a5230c3459c5285814e028c3744f5f86323d7a93ed1e3153148be05380a115c6115c2495213840608ca903d175046547ae04a84dea3c70d1c8ced19d002946ee00e92aea33b1f3c9d451979c822ce28c5cfc50e4145e672089c6a2ef390459d51559c822cc28a5c4d31d4544de269911d835201da878ca190c96284a5e2c31f178a43c4009510395622ebc50650fb863e2f12876c83914760ecc2d4c3df0b5136b60338bc9133a36b2855c7bf08ba1ce26d6cbb90a7636b284dc22b069541ce1f583e9121d41c692d9290a017004c8384e2f8c6a24b42c186e30dc20ab47174fe39fc63c7c9824ff5933214ea7f1c3a5074605b47aa4fb5908a43b27c6c8bb05753d5614c80769be728bc45d8a25195e0f146f988549e8300ec01c873c9e6b24b49474ecd85fe484a2d4c5ad232d107628b85a9083a117a760c3bf08113a160e38c09833207ca550cb3b0f6a2cf2129cc091aed038655082530ef641e407093689c7744845994ce181321ad47564aa184a641e407087790ef6023c3ab8aa1033600245348aa315ae2cfc59d8b1b16622cf459c835b264e1ed438a8a251456288c7398ced17c61a6434b8ae101be4bbc5dc845111421cac188821b12de02e41994aa18e562a8442c885b059624b2083c107007d1b6638b8738894b174425285ca87cb33b4742425381c2094c5ce8b430ef6023c18683b70e562e6c597835f0eae086c766425381c24d141f287790ef6023c3ab86d917322d4459f825300112fd6001899d17e9094e59f830d076e2cac5c6878b07ba2a744a389ef1c762dbc22b8ec119c22cfc18683b715ee2a24436873f148e094c6578951066a2be41dc819309ee410a760c9471d0b2e946124e3b8ada460c58a835d21a20cc45b080d922952a764a98a49070a0cac43646d981c20f941a387790ef6023c3ab93450db238ec40d8ce11539) (ReplayFast.packedGroup 6 0x2c3a254d40f0c960c9c51d8a411a8222ec25487b517d61654582540f973a2d0ca188b88a813356458751dd8176504441985e51bfe2d8c5998b5d16b62c241d881e906b243ac5b2944f07ba36745af50eba82222344174d8f8aba363a860c5030e45429e3da916f148e3a92179ceab0e4502ee1798b41075e0c345b18b710aa22e3c05d9411113247d4196882d165a2c5c2f990d11f7e250c5528b950e2a25ba79dc5f721d5398e6398e629dab0f741d889651492101c79d886c981303a46a08947198a3bfc19b432d8bee4302195c70f181218ba179c0bb0dae504444c832b1eee3d8c8fa882f06aa3efc19682f316762a0455d8aef16ba2e448108b10865b2d5c59a8a7515c62abc5b9902116150bce54182f315ae2a8c9958b4316622cf45828b1b1542115c3ae80450e2a413c5708e8b20a627cc3538ed5065a0f7c5fa42f387620bcc8ee4fbf8e461c9486a90a685e715441d88a831f7e0c346ac8943128e25bc38a8b9726420bca7dfcb19061a0f747df51dd94e22b7c5558b65168a2c2458f83dd0766115c3ae8045128e262c2488eff148543ae1b88836a0430f74a1f4fbf9632298454d8acf162647741d94f779132470a6e5c2c710090cae44c941104aa30d45e789e31b861f642fb83f526764b4c6d1911924564aac0098a19136627e46ac85511286372c36e40bb86562d8c5b88551171e2e1c5638a8d168218141868f77173a4c5c9a293851ef229245238f6b194625c44a8864d011a1c5c38c8fad017640827bbc32b179e22343eb87f4865750441958b5d22522dac7ea940e865743ac7df833928220caa19ccb390e0e2cd45a183270d2628ec65193fc86572a0c30283b1001250941b8811b10663fa41958a7d156e2da49488b891696154419c872526a2086c7bb433997122a0ca048b8322de291a195c64b064e28d46398a83284e2dcc18683dd17d650241958338a84f192ca2883269fd30ec45418b5b16ae2d94a1383dd0ca2193c7f48d0b056a291c4a88d94a8ab43543914fbfa82243ac7df4f7788ae15444a38ca312e20cd49dd85b50e2e1c6407181c11eed3efe4f1888d1f7d514e38a910ca8a328ec6a0806ca89f1c9439190d521eb4ef445387a6a1d743ac87a944d96662ce43838b3516861a4c6ef90bf160943d68759411001250942fc90f4a85728ec51a8c7328120a8c8ee8b96a84b2a0ca249425285651169489444a8572a0c325942b101a512e39184311b8151161d88a7d156e2baca228b88a84b2c3c5858b190c965092a24cb5b16ae2d9458483dd1fba3edc6854dc19b82356aa23c81704221c92981c371217143aea088bcf13c622343ec87d70bf22204916888d11022f3c3eb87d926764b4c1fa90eb2232004c1869302a87f0ec4186943ea88b0f74a1f5055877241541c3542f96762d745c0942f1621510e2b685e1090e07440ea87210c65510681c8371162d50fe1ac80e9122b24541d9543d8aa250ee7bc94399ece291a99ec2cb00ed3fa65388adf00ce267446589411ae623e45b28feb0d263de452788bb149a393452389511492328c1ee8fe9090217e499e8b09049e07a4373840b0a76021c1804fe99fd60aa49e4845710223fa42db54378a3a1feaa1ac2eb0fd150ce2f290f4a85750ac5ce9431963250be1868af4a8574d141868d472855509ea138b32a85b356c451c8a30b2950ae5b893171bbe2c5a6a3cd5b147625c42a88d46a85300249b48b3516662ce458286931bbd509e5b18b6516ae5096349903ca67b2d8c5b28b1f16ae4cf458454238a022012a10d3172741507e08a917ea02b40542c04cf599ea356a829d05318f150762e892b5007d506e5a08b6328332e74a0bcb87162e50569c2903884af095c58b54138ace196c2f4859a90bb217439c54118eee017aa07cdbb114645da99ec693267950362fb8ce8a81708340204d1588ae3452a00c56d2802172aa04d39d0f6a0a5aa03c30b136d50062e480ab24754fee5b987b516d94fe65a787b516a94fde5af87b516c93cfe79f8882a47718a491d863286530ca45b753f1844a1caa9f7c52909bd4f5e16583cea5ff2e0c0f48b12a47f0fcc44251b99aee48aa8aac65f18b543ee08b8fa09e7f196c0634e7b82ce18ba716c1f10e15372e38a930a9b2f14b491f4bfb8e2e1c644508c61212216ba519d25b0e560b0c3d147f591020bdc9fd47e18fc23cfa12bcb631ace2dc202fc0e104ae017c3bc80e117f61b1c3598eb10fb21fd44448d9f1b4224b433482c927dd1fd602f8b8d01c22fec75887d9011e1fd446bd40310fd1fd65cc88790fea1de45a886c316de115c75887d90d662e143438b3f0ef61d5c3028a3317261c546cb822b0e7a27b44f989f513de25444ba8e4d1ac23bb47d988110aba0ec441f8af715862a246e887ad1ae623e444f8289263e235a6cbca3105f12fee02f80e117f630446cb4bfb80be03845fd8dc31b2d2fee02f80e11b2e017c1a38b930a0e2fec0708b99167e2d844488b850ef62cac57b8ac3151246141eb864b1c82290445d8a3518ba28ec4a38d411b2a0c345fc835720323f7c8b48287051225aa6e2c8891b112fee02f80e117f6365e6cb918507ea243a6cbc3f323092fee070808f0132159c8c280c70cce205c95e8e9b1c59017e070805f04af4fdc12b451187e2024414ec57521f5017e3bc80e10eae144434386c70d92))) (q (q (ReplayFast.packedGroup 6 0x408458a8347061a0ab457891bb165611fca278a9d8bea152c79b4a7b9ae6231c44f891901c60cc419a83570441274644887cb11061fec3d091030a96435248fd403110106e605d81b91731204e1ed8fac837302ec59f83af107e2d845b78551061a25c41e78b8d03722e6c1ee8a9d1eb906e61d7883f0aa20c344b78a351c8213dc31a85ad1286356458a89b71362244c5f1881312ae1b5c5618af7151218144318a7b16a2115c9dd85b5038203f460d875d13a2021c28d8741045606e415e83b914860f5c9d641b9979222bc033891f11fe282c0dc87af18c60a2411949d18d5627444ec8bc900060f641dc4c1b936e26c422b85b50382244c5f18c3f20a61cf41708c1a94f7152c2fa8746879f02ec5c683cf0e2a2e4ca088a7b289d4d16075864d0b054bbe0758582879f02ec5c28b6f16c2154459f8f6501762cfc53d94111732513c1e74bfb901a2fea704c0251c1123463de88d099ef0dd467b417d803205f2964c01925911f9e1f987e6a53f1d7c94f52658dae00128edc1d923b548563bc9214a3ef0c6c8fb4f6d9b123db227fc03909fd299628d8a649b5b3dc46d64e099ee23822813c843204d16a641c85a89f97211c7e54a9d908a2a725e2c1751789479e05291e6a03b0d6480e4981807626020bed26502f9413e22e904e9ffb21147fe52d98cbe509a964c31b283d46de2b2935e8fcf1f9c8db51db812e476a8efc64d23bd467e3ae919e8b3316649ad52638ae6498a91ec71525dd30a64218c28a45b4b240a44db98c6e36e2914c6c3247948263f193f4873b1c641ce4c63861a318a8d5c5d327650d261a492109a4720fc691511b8d724b621c0c35f070140be125902ea0d314ac9a64f87813648227b9c8632689170e2e1911a89cf10942734f65861a192c41f910d1c8133261ed81e319913d3605180a5081d34ce34a8cfd83c61b8a1e7c0bb1a660d5c5958cfd0446089c496885f1d6e0f3c0ce8ead268618b2699c0bb16c22dbc2a88b93171a1c549858943075e290c10d8cfda8221c9253dc0bb282233f453d94051a6629a456b8b3b167e2ccc59c8b3526562d0c5d0869306b628945118c7d19da31cc02e85af1daa3d34405830f0622342c1f08c609e9b1c94391821b08620cbc0298dba9dab0f7c3e088709a6702ec67e8a7b280a504430293e3199b2a245618b8d16c22e145b78b9b128a154418683af108a0f747bc8a49148e2934651897112a2393439987170e324c6466681b920d23d9253dccfd017629ec59d8b3f16722cd459e8ba1144631cc7368d33168539b63498ef09a672224608887d183a1f649164a7b99fa34cc736835b103e28945118ced18e635dc53d884507ba3de443d939c94f7086c05d941114f63b545b94a7b903e289463e8f4d0336367c396863514f53d369b78ed591120cf2736c0bb171a2dbc5c98551061a212438a89b7148e39b49be8b9a9cdb02ec4449403183934ce67e80bb28222d845d08a2318e634cc5b283dd245134ce444921499fb02eca08860519fa39b43c591ab10c64d1444d8f731a662e145c3835b1e9a335476a4d3390c64d141ee8f8717322dc46998ba09f0f218c3258327207a28ec7c389449ee72d845b18b5b26d60ec41ee8d549cdb02ec67e8f731cd933f656b8b3f16662d0459c870726560d6c64b8ba1144a32bc6ad8cfd1ad146ae3c591ab023602ec302936b26da2e145c38a7d156e2bac5c08b6925220d6c87783b11e9a49845128717195e33b46ad85ad1aee0cc432982bd01c641b444e536da8224db49f1c35b103e4dde5128ced1d114db6a088b6f17321544325883f28954dae5b08b6314e22b7c5ad835b076220fc5d0830d144a32bc67689511ab60eec19783310c9e0af44578d7311fe2384499931f01da477605a828c9ee72a9408d80bb1ee647745c28b8116d22e0c948936ca49f44346ad51dd954a0c348ee835b04162e3c5b8936b172947761868b8d16de2e645c9855128a645927b9cb6116c62d745388adf16b62d5c5af835b17420ec41868a250f561eb46578ced22de0eec198855d1ee546ae05d91dd26ee39b43e5924f16c22d8c5ad8b09076246ac6aa5377967e2ccc9c98707265637e45824e6d954a39b4927d24f170a2e1c94881c5161d493e9f193769cdb2d845b18a7115be2aac5ad8b5716122d7c996835b1ac60ec46aa81e9061a289451787ab0f5a0f646578ced136e22ec1dd924f0ab6103c5e4906d1cd94f8e18693e2a6ef2c549bb8b16a7c72bd41d78a5f173143ae9f18b4b20722c1a7fec3dd22423ff47d64393902a15d42b987252816088c1c940bba1d602eca08889310b218d432f9427094247d47b19428a863224c19e54278cd224b442d941785924dee4028f3d01e943ae05d888728220cf2543c3312616250a19ed37b18d902ee05d9411150e1774419856d067a172a81dc75d16592a1e54390eb2822513ca0b888d2075505ea088a87289e43ac1aa80bb105a1794a1391dd285e2d04a0b8b62a85f4774a1784a916662d6c5848b5f07620f740f48d9ca84f21f44408dc30fb2510a543c0bb0ada50442f085cb0b921194543503ba0762d045b18b87173a4ce49c29440950f205c39280cf04222a1a81dd0eb017640ec1b6940fa3ba00142548b32a3bb503c5b250eb8176504441985e51bfe4774875944f281e12a4a0b8b40895350bc2548b39288a) (ReplayFast.packedGroup 6 0x27bc651894716b638445b286931fd22d8c41c83c115562b7c53883750c0a36645238a4d149e32bc4ff8e4d1176447c78a864f13ee2c7c1ab8db50eba2d1485f8b0903d2437c50e8f490dce383c17e825907c236b45fd850b0e8136d64f78ca30d262b7c5388cf926be2d1417f90bf143a2c224fbcfe916c638445b28d99148e32bc88f864f0c6a20e478a877726d627dc3d68b5f26ba3e9c3928223143127de12789ef19461a4c56f8a7110322f2446589f714121d843d7845719ae36d42db536b9c222d944f78ca30d2633e45a2836d217e4414700535f9196019c49d8a09132e1ebc38a926715c242ac87b845b09853846992888d1b86384471086c911014b460f186e69b6b03f46da50379ca640dc80f4db584560c5c6da5159910e126a69cd11f1a72366283cd079063e05d48ac520982e6437404b86c90a22451626d814ea0f31f8c14f920909b61ea2708c3ef278d3826449849a9b830c7c79290f91c7e035a69fc317069a38441a94ccd90d61ecc5584a0d812e05cc316863309fa3d1c09b8685075206a45e2898109be0074152498189b60a8404849058be6344246bc83f108a2e72036cc7d00d90ce62858e08837300c40dc83390d662cfc5b08b6f0aa22e3434388d70e2e1c6483c8b9b07ba0ebc1868ac315ee2a245cc903d1ef213dc32a8a49148e251c4a883b914f5235ea1d8b9a867300c45c683390e2a2e4c59f81b90c0a333436386c91d621f8c9d488d6867300c45c28b6116de154459f8f650372181466683391731235e7d3938f2376283241bc36b25a10ce675887d91112235a018c1b90d0e0ce435a86b10d6624144038031167648ac38a8b331a7e3702018c031101e201c35986b10d6a1b5c3438605130220dc5408aef0dba2e445c782cf1e8640f443786530caa291c4a883b91b2a232c49d8208906f181434386d70d6626044038715106e37066e08777289e4c845b68b4f10de43264c193ba9b832e5c3bb944e906f1ac435a85f311321e0c41b854b1a7e20143928015058e09dc114490583720ce43598687120a2d745b58b3b287a2e42482c1b906721acc35886b50d0e370459a932b24562d0c599860500620b3c56b8a6915462d047b98d3f1662115c9dd9145209e26c4651830f062231f45248d7510de3bc41f080031772265c45084c7086624126e0c3390062370282ac89510b137060dc83390d661a1c18686d70c0a26046e08ae316e629d45578b71108a40f41ee83af0ca619547bc8a49148e251c4b889510aae15542bd83b9070a0cd446381fd114940466ac8b189b831544186936b076e20fc4b9896f136e25d44a18a4727763704a1d8d591ebb42fc58c4d3f91321e0c2a58d3e9def0bac4024dc19ef22d524c0c30d15be29c45b28b63075e211481e83dd1ef213dc523895120a90ce60dc83391fd237045b58b5d0d0e2e3c5c08981167537067ae87151b822cf47f48777289a513a6e0cf5d0e2a203c40688071fd23704004878520223bdca27942b172a45945c15011a84a50626e0cb3316ae2d6c5b2800928920f7477b8d151689260640688070c96356c6e090c9147600a46a08ca3130216ba7aed35f0d921b1c7f4888d0e2a203c9b78f5d0fb24b6417490109ebb22340098017002a3d744fc536fa69a4c1488c8af51b614d7e36486c7265a388470692d8867306e419c8b6b16ba154459d868726be50ec5c8536d948e3de29afc6c90d8e1b749a6c3f325b1388600980171c414b6644687d910fd3bde2fc804d0f122b2436981d7039a3bda4f4c013002e00544f44f5b9eb626aa710c01514310ce60dc83391c423fa45a04e2183724d3419c86871c4200243c2935f26d6224c41a92d910b14dae5b8943d17394d7ea0c800926b7224c8fa4e2183724d3419c86c70d9222343bb8fe9105e0dbc710501d911a47d2710c30d170e2c5c6d883af203a1f647105351859220029a6c3391fd22d8a829d1f500113fa63bb94309deb1e0c2fc89e29a8f393477a4c05802a0c6499d939a867321346028c1b289a0ce260dc6c70d922234889922a980b1a1c186883f180a306c6a3855112e23d945248f791711351e4268feb207a2dca60dc83f061a1a1c3028b6515be2d5c5ad8a71207a3de41ee863509ee19445248a4712e225442a7855d1a460ee40a88d730c6223e4293815d035e1b4a602cc050d8e1b2460d888d1eba20fc186884d1fd215447f58d4716d13fa61d8883f061a25bc7b289432811306e44687cb183621fa7aecf69071d306e3e58dbf27ce4b4c9e24c05907e0c344268687183650ac9ee80090eee50941b88f5d180a3b8a7aec84d001218147f48ee298371a1c446877713c61ddc41f830d109a306c6028feb16d23d8c6a34c05876220fc186855112de3d946fa894308ae35646024c1b8eee20bc1aa883f061a2d5c79b8f63155629c45ad8adf07622c240f491f51b1a306c58f86510c9e437c8364f378ab6116c6fa4c1b96b60ec44a58ced1c9a258c373840f0a660bec40249d19faa33121e7c2cb0e5906e61e79079037111fe5239120837302ec0dc8b9901762e3438a8b930e321c5c05d8b3f107e0f3c5b78b610aa22e345618af7151250444e88b9b209e4d446a0894708fe306c07586550b05306e1d7830d14f6194c5f58bf9207a1f04353896a88ff02ec59f9411079e27445cd9351128e2d8457b8a891586)) (q (ReplayFast.packedGroup 6 0x1d2c3ea8d93054a05cc7a383a6a58b3b7c03b4a45802e005481b46f3853a45148e78017002a010c9628a44848f1d3412382130de649729c3c36d1e954de63a88d930e954dae29485250e9534a63a6852d0ea102ee00f8d290d6602ec1f68254a4934fe45a6412182420d3279dc8990f0a3cea694c01f00621abc9244031803e00c466dc5f31132336a195c31f1a5100c640c832b00614d1e44c87fca4c70b9c3fe4e2590723892885c30905820b241d14fbf913247d26d7cad11b5d12a61838f3c86571ddc00f8899281a47d47df832b0d0e1ac435a84a907d238042e192628953388488592ba8657007c44c940d0eee49ac25493470a8a1fec294832b15a2428c4025347803e49ac2548777113247d47df940d268e0f5c1f483f9002e004c4fc92bb0dba27a4805875d26f24aaa9a3c29d1c020464931510b802e004c00a92ab13d21b7480589f90aa2115c3ae910aa61b0bac97ac2e50f454a3e568928ea593304c568527da30e10228a2d14502e60a7486e8090a28b025c04c914499c30dc477144a982e6025c18b83eb1a7e0eac87c829d074a042c568938d1302338403983d4803f007c25486c324930df405d523581d20cd2904d3f716b92bce5428abf15e62f2a81bc043007e17427f4c44b0e453666087836f1b323f425fdc3f7274909fe182823f04fd14162828b8e8953007c5fd80bb0d8a1ddc7f49209246a4ce425490bf281d12a65fd9339003e29bc25485e5206d48d6a19941b095312a4a178359161148263bb856d289e4dbc7d385e1087e49f28acd30d075144e640287fb05d60c22894c64b1146447a882c0e9025943ae59c8b5b161e0ebc6ac503ba1d62cc281bc10f06de405e96493329ee30a941d34ee58c66405c3164e55862e0fa472a4ecba70e2b8274cc72310be110493d4dfd9e5224b2647c10f191d31ae1658c6a9b3302a41a74d39807e01041a74bfb86fa007a5f2c4d9268618c25d9ce11142528362a88be48e8341e400a934724111446364851081871cac0a68724803f20640dc80c3003e4c944468dc31c224aaa00fc0c316ae2da45b5881903722dcc7f48feb16e2447c51d8d410b2a2c2c00f87b327f61ddc9b78f27176642fc225401f96e22d5c5b48feb223e28ec6a08595161628d46398839155e2b8c53a886b10da1a1c34c869707ae0f7c14e8bb9217e2fe45a38e010a9e15cc2c0801f086607e44504261a6863802061c81903721d04061826122b22e3c89483c1141a2e2c8bd8a3b1a823a643bb89e3264a22344178dc3027a050c36e86c907e23b92506d079141a0fc43f086dc941b41e48c492090db909865c08551172209847f48b8f225220e46ad8a3518e6048c68582e3072d09865c88b811fd22e3c8948d38818720640dc80c30f663fa41308a0d17124c944468bcf1b861b249824a0d8f661ddc3da8b83068e1c9469387a10f464c14161817313024bec2ba831f141a3c940eb913897e3370c6d84261903206e406187b304c2300c36386c9264a284e04e8fa11d9527de3438c0284c31d0440c81b901863fa413089f717e24eb451d49f78f7e1f041cbc6930c96154488f8ddf147628fc6a08ca31c9a2fe478687331a663dc47094261903206e40618fe90f662e749a983471a4e1e843d189f71b61030e1308a4914761d04061881903720e5c9f18b88872f2bac55b8a7d103206e41cb91d910d621b48d9868707ae0f7c5dc83171fd22e1c14e911f0b5a18d427b8bc9055a1eb46d78b831426205c751862721b925f687c82a48187030c40c81b907da22346e192491101030e5fd874104c2292451d8819037225f47f48bf11b3240ec0614bf1973a0f04325831722f621545cb8817246a3a8c26c862707f243724bec74104c220640dc8fe9149228ec4be8bf113f72e744fd8b1897e31a4c6cc886b10e24bd458b83d7068e349c81b8db101fa4eca4bed3e71b3225f24fdc64b15ea202c6ad40c38d26030c6d4497da17e2d4a36cc45b0db10e4e218849084c34f14882874107262fc44fd874112fa1d742a8936b1fd215446518f0d1a82333c1ab894711e2023498b8b1704ae4edc07f8fc701d207a43248439025a25dc130889f061e37f25f8c75707822fc459283570eba2d2c85f939aa7cf42fc5aa4393a20a20641c981b892fb25f44fdcfe9170d25f62a8936b10323fa46518d410aa24c5c12b93b71ac23f1c3248761087225f44fd43938eae0db41c953c5a20a1d0440c81b922b24f145f893e3a64a22346e18e1126094f16992888d1b8636c436487f5179d2fc66a0919108622fc2882cbfb13de1d048828b250eee3fa41ab8b8707824e6c85f8fbf1696388c5c1539b98122c3a882c741278a154488293ad26d73fa4651936aa20b1d046a093c5220a3fa46a0939b276d4f169e293c78eee22347b153c5903206e48ac8741278a2c3c5c3877726bd4f168ac88f1275a2c5c992888d1ca6370c07e8db107da4ece0b98d3ea75b35048c8939b88624dbe3bb872297f71dfc40c81b917f60dc41c9c3931c014dae85f942097f720645fd81b8a6bf0f041ac8c08a20b192c2ca8d39163138463648db587e222023a0c81903721d045ae4bfb9c020db4882474196b63fa45b18e1116ca20e434987411476292488f8d990c6a4fdc9ae8ccd1f4e43c23a0ce110e821ecc9fb83471a4e1e843d18e2113ef26042ba8e008e83) (ReplayFast.packedGroup 6 0x18d41c780c710c618149c19401154a17646598b8f151a2bec5c38b5316822c5c3ac83af061a0d6c97981e91bce41bc5168a2f01ca393445d86e91fbe143429c92170d594ad61f692b4a76b0fb444053b3a51e19949c180c70c6a13fe5528cb3154a2e3c5468afb170e2dc45a98b9516821c543ac8ba108ae28945158a2f17c622ec711873d0f7213fa9c1d28f24b60fb41c792b5862e300c87c87d90fae05cc509528f8272279c53f8567071e18a4755851d2762371455280c700be18b40a893b507ae1ffc17d835b103e28945178caf12a222ec9cd8d5b10a6101a4f3c0c70272017c1c78a7f0ace4e0c17989e694ff031c09c805f0e4526be03b885f05961c921c7c6b30d8e0e3c33180f524b604e406386c900be26bc53f890e935f031c09c805f0d661b1c1c7866301ea496c15686351b8a26bc53fc7d9251d26be35986c90d8e1b0c343882b0dba4aac00989e9002a4c146d8875908ae27e40108033007a20ec40d8a23145a335464c8e4d14fe1edc3dc8d33119d0e3e35986c90d8e031c09c856700be0e3c48787232212110c22492b4871f031c09c805f135e371436186b30ace1c8c2cc9109088611242cf860102361acc36486c70d861a1c9d986dd2556004c4f480151f4248ac982838f1b62066476c84570eb227e4019803d028a0ec440d83551446332402e8c991ac21edc3dc855d1c254ece35986c7256b03d43ec87ff060601dc0b594470125361e5528b8f151a2bec5c38b7116a62e545a084570eb21c544f2cba1144a28ac5118a2f17c6326445d873d09ff1edc27f49af8d921b1c2b389af12fe361c221920313c94a3e18187fe935f1acc36181390ace44ec2cd8601026605044d74df1876e2e3a602c3f3106d0bce1128724818f031c17983470d864b943ed8e0d177f0fd40574a33970e238c5a042f3818e1b0c2b387d10ec63ba46258c05048d057e361809b08ea4ad40af40c785e61f6c0638a33068e4d5c9d940c785e64a3c6f892e506921f6c2b38bbf018e11dc9d9c14d0e950bce2b388170ec637c494782f30c5218cc3338e9b0e46110c96d42f3a6d60bca602c09918094eb644283f3048649742928752a74b0d6c8374df18ec61c8c2218df0a7373eb45a053598d8e1b24057528f8ec64a3a969cd8f14fd3e967d2859aa51f159c8f5c7231d17110c9018e8b102d3da618387fe9d170c7c0204e7588ce12b26f8c6c70d924a3a379c8170eca480c18f86f29b8709043a94c1b83ce1022602c88503a23b9431984290e952ece4468e6094ef1f445e749e58126284a09cc5670272389c3b28fa70de7346c020415f9fca057c37991ea8273223409c49698e2a3e9c4f2490386b20d5c581482b8d8e1b2400b44a58be233821c7c013002e00aa0d0c1f5034206942cf4139827230d43599277071d04e66e184a51efa04e2252c4a51fcd04e693b8d89105629dc8fa8bb31206220443f81390d0e1b2460d87b30dba004c00a9119260a36c44f492ab20160ec41b189f9004200cc01e81e908ae1d7438a8c991d1636344a1855d0ab61944327906c92072a941eb83f525a64cec36e801322324c146d892ab2456402c1b189f9004200cc01e890303d20ec438a896512d20c344a389711c9a494c787855b1be241b253bc5670cb6504c35993589057444417b88810d8620ac2f88a7701de20b42b388171ed2159c23e808f0b3618647c88e75012529de4168567029a1682415c567012e0bdc6c98fa711021b0c53b8c0506a2024c2218723105600b2683c6c71a0d38de3b58e36a68f4e349b58632a51f11dc9bc52698e4a1c8c7b8c22900ea112a6cdc24306da366c76e4ead912a20b212ac0bb029e49a404c86c907e205cc70892e504aa221c288831d1d5a0e92288c17307e21b2404b80990a2215cc3168ead026e3dc2934c14f01761dac44693251b8638de3e8925c9c131f94238874a8c573d147a3862a9b83025c048831f12f9352e6a58014865720e471b886a829f053c05d876b271a0cac6a5926900291f7e4d885ae865702ec0a7876b271a382414e832b0f923ebc8cd92fb02da1f7c6e08baf00811f7e12387df24b90cae05d814f23b61dac9c68247251e0104009826106554a3e3b5938d0036005c94787d521c24d1a9c6c52b0a5e1d2a9c5c625085d4a3e36992c326f137060eb81d91b8125f64be83aa8fbf1f7c14f87a90656136c02150e185d60b9c3a6426185da0bc43a6414f81761d9413080bb271a053a6d7c47521c10986130814f829e02ec3b588991b5e4a3c00e8d4b002a05cc772856d105a17cc23b8da4a51f02ec3b5829d1c0136be44c876b0f923ebc8cd928f1b5e15b441685f308ed053e05d876b27164e340a74ead9e8e3ab47a2c0731e894e2e05d876b053a053c3e9936b0e9618cc238938a829f053c05d876b07d6091a9c6cfbd1a511bce29485251b4d0a5614a83a8853b15cc2ba8040848f4de40548bd30e99053e05d876b048e15b46259203029d091e704829d01761dac123809901361f4c69484af0e9611c404a831d047a1dac8858ed28d0b1f543fe42479c1202ec3b5814f063a352c12380150f9205cc87c83a507aa01cc0d58eac829f382414e80bb0ed61bcc020857327364e34214814f0c661f540b6874d0d0a0b9c28087fe808301040218750a73718a4316817326f210a4021538d9c1204dc05d876b0ea2)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x10fc9c583aa93cf116c22e8311061e318444f8d3303c6266432491f8909329c456f8aab16b62d7c9968b5d16c60f041ad8ba1107628945118a2f19aa1eb43d58ced00ba22ec6e888af119635cc4708941109225bc2d78311061e279622d889e909320442ae8d8f065e0cc410e80ed03d239fa27fcb810eb22d2a154c6c314fe031c167868713ce06e442489e51b0e2a9427f8af905524f845f6864b0aa2115c38a92911be9279653f805f0fb222243fe82e9239521265388adf16b62d5c5af932d16ba2ccc5a288490eb2115c4f249e794fe1b0c34380c707de279c3dc8aef17262e145b78b8d16a22e641e093bb0c963c148bd4aef818e1ee434386c314fe0fbc4f38aef15f32b8c57c8d1695df2e8406387b90d0e1b0c53f83ef13ce017c5128a2300ba2bbc3a34af996d629d45a38feb16e21d648d04aef8d861a1c2a8806d27411ee61f787b91b3d279e5b08b57265a2d745a287591db2115c5d080fd14562f8c4f3873c94ff1f643b190d88947128c3ff462b8036031c1f78175063e472c315915894db3fec5e4912d0dc1279e1158ea693c31dd46e14949a6ae1c8a3dcc92d0c363062311c8150c46308c991474797022d6c5a593bb16d11d0669293e88e4f2f241ec90908d5b0b1c3ff459d860e0b322ccc23b06a50dde1bb86328afb0a9454a450d8fb248fa13ec04d04f90be612282f889e70fcc122831906a5031e73280c689df0dac026827e88fb2ce46c08b0482ef01dc0cc817687fb1e0439343bb87e64b521c7c1a710bd0dde29284291dc90ac603984cf012205da155c4f309da1b8209ccb9526162d02069c04f096103361588724818f034c06680c70f96454a063c2ab018e04e402f80cd0f960d1c7e987250f460ac63ff88a7060a286a155c0cd01a64fca0fdcd310e4506663328bc082631c5c79b411f85024eba069c139019a1b1c35987cb018e017c0698eb1219637145cc81990d861b24343805f171a07ec5a88b6f08ae2e1423e811f026107ee5a8875d16560c147e987fe823f10c459f830d07622d4402f81fb1292259c4f08a3d15f2047c24586e7131241341ff90a483f73114245853325ea1ffa098ca1f0261047e29986df0ffe4a5c17d8b2b06ae103a069ca7f0862033436386b30f96031c09c805f0332371436186c90d0e15e4069935d03f6047c15593052456004c4f480152556368c41f803d004200cc3ac84571db22e841ad830d20de02cc5128a2b144628b45178cd5195e33b4622805d1c9a22ec6e893e91aee122c7768fb3057a1b7c8368e7685571e2c30282cf055629b456d8b4716962cc45d0835b075e0c3441f8a25144633546648dd1195e33b44a8805d278635dc198864f057a420c46588af127623fc158815d18c50aae3e586050eb2206c5158c45245e28bc45d8a2d1c9a28946768caf059e0aac7d9837714ea2abc59a83bb1aee0d6c15e8fdf17922ee429b845509150dde3ac881b145e22ec511805d145631145128caf08ae358424588090a66356c3ff88530dbe0bec1ad840e8557206c5158c45245e28946768caf14fa2da459c91970afa35dc1ad84ef05660af4488411f95f62b1c5c38b5316e236c45a0875908ae3b641678ba106b60ebc186906f145633240598c450916124429b811f1c2507ee3028a8115762bbc5a68b6b17022e3c59d8df10dba2e8441f8a25144628b466a8dd123c633b44a8805d1c9a024c6bb8eed1f6602c415e8d7311f24c7c44f40d38d661b2436386c30d0e41e441580d28333496c331861901ea1e9416087fe8263478c04985671f4a44ea069d0790e824c1400989e90dba4aac6d889b3007a0084019875908ae2e841ad83c1144a28ac5118cd519da2f8c02e832f1ac22024406873d057a07ec96940cd871e031c2b380cd0cb618a405591ab01a6159c1c780cd0cb618a46448891026215147558f3f0fb206641fe870c82632244644865b0e8e1c3c2f58e8481a7159c09c838f019a196c644862902e60c5c60183ed0a524ec46c9834b26aa0d4c1b981310bd61672066c0d3027214345c98dc5173220ec5c28b51071e031c4f39401167e17641d88b15019a18d492d82ad03d22cfc1d88af715862a2457c830d06b228fc5208cf51c9a22ec07286e911c63f7c29b853906ed033609c80c72802176458a85670c5218b405581510ba2073c06692a51dd20f5c98c8c911e91034e09c850d13ce2cfc0638dc500be2dbc5c98b9910762e3438a8b8516a22bdc5618a89071e159c30283d1061a034c31a925b15f2493c90b82ad147628d451f8a410ab615740a889ef18ba393445d86331a660bcc2cc875d16560c1c113872d059a3aac04d82aa8b33115c38a8c790e7a1ecc3dc87b71516221404488c907ae250447f83012581034e09c850d13ce2cfc1868dc507a22e641d880c700be2dbc5c9883b171a1c545c28b5115ee2a241c785670af218a43168151242e193c32887230b3213ec2218eab2762167c04c851d0c02046c35681771d3601dc00c80b1055a1ffc46382c7060e237c59580d301da0d5c965833107ae250c62e93188d5b04e40638567071e18b402f87230c5205ac3565217967e0c341d8883b170a2bdc5618a8915f2493c51a8a3f0ab6157462e8e4d18c64c646998287051222848488bb90a6e1b824f3c38f13ce4ad492d46ad9c4e4d8a286d28f0cca4ecc2d3925b055a) (ReplayFast.packedGroup 6 0x2f763ed8ee0977f026c18446c383f61f4c3614a5b94b604b257cc6b90e112bbe87c8e3f07492a962eb8dec94db21044218b78852b0c7414a4a558bae159485d8bdc818b34c4946402d8aca168401680c500362f749b085cc948b043c9994a27888e17b42d280d90e52281e10d833693f3251c6a0835916ca35640748811061a0cdc5a1821b029e2dfc7cf8b890be61df47568b9d0c8241042c349e7990e0bfc0728bc893cb114422a8bba88bf104c22f49aba3de2d824b4ce8f16fa2e1c31b8b62923f0c3c3d7871d136d24561e0891491671dcc41744b3889a12ca2cbc7731b3511de24c844b08ee165c7904849a6d6137a230c1d70d9d003600189850aa2407c2d78e13001a1182415c4451f251f862338a268da7111425b46cf8d9e031c36947db8aa615445b3441985fa0f6420c474186c20c4472d47278a4614bc38840b7816e06445e146c98ad215ac50346b386120b9417483a286ef1434391809b05d60ddc3fd450d8e463cf44028377894e3f4a1a4c55316fd0d161e08c41064e07460638b3682730d641e086411355031e0e881390d66031c53b80ba83a307441a281390d664fb2154ca550ff9074609c86b303a20d1448f4285861a35620e8c34503a2341c28641d1868a0ddc09c86b3050a15b478c81d103710a161a28377050a0aa42884285869221343648aa5068a031c1bb81390d661c9c154922b1c42005c04e8fa1002a4aac1428969102a0d3c1aa830d24c11c9e1a281390d663a42364c34502721acc9da450d8272017c28646238f561eb44634511802e004c00a89f886930ddc1a2834905522fc2286c5450fae1fea265c21b116511be1d7901b14f50dde09c86b3068a0fcc4404349a2aa04e21a2c89102710cf6218914285531b247614139818e04e405d82a914ed0ac62148476850b004c7728fe500260ac426f417192ea16d20afc1731dc904e609c856d055205c419e82851b2e3ba40af834518d1057e1548d970ada1f840af94110a1a031c234852508de147c314923b257a04dc2a687ff0e5a0c2413b826d069d057e04c856d08ea057c2659228850b0df409c41fb8ec61d2a0b8c1390ada143415481b902e20fd472341718552143409c856d037207441429411022e31a42e581fb08ca126477292db0e5a05c4a058352850b0aa409c850d0ada06e441581d18ada07540e8837718d106e60098a448273031c09c8285069206e479c8139050a0aa4063834903721434288434982721f84154850d0272031c31182851c8e0d2499d83f51b62004c87887408c4704e4154940484a7094c40f4511a5ca1f6c5df428582721434154828507da46248a28a12850b04e428682a907da0c5c8c48f1f1fc6284c49684d302e618ba09cc33d0a1a0aa40638139050a06e460183170fae243c288817307e20eac1078e111f362212142c2a9067a20ac1eb80c702722dbc5c28b611732192c286862313ba34cc5c9883b0aa22bdc5618a891ab628ec51a8d4118ba4d145fc8727167e0fd46ca890f050e0a241428507207d20ae3e888848e4f0aa4363c7d11805188e5cc8b931076031c5b0864b17bd04e6063833d10562a9439381391fd632ca09ccba10c46154441586c7067a031c09c472797420cf406386230d8e2dc4415855102711b1e311833d1056031c28682a90e4e1d8c3e8888507ae0fd492e8e09109218d432587070d8e2c941d88365103e28bc45d840725020bec769874a90932a946594727867a20ac552850d05521f443b1888507ae0fd46d8835b103e28944a891a304924d0c9a3815127351b1e44283f50d8e4eb49a74623867a20ac55280c70c0a29c456f8aab16b62d5c5b18b5f166621245ae932d1966193c328835b0762207c31187ad0e4e47a2424c0c716c62ccc28682a90fa222141fa8e210ec6212431a91a326d609249a748499c8228ec66a881f06ca343c58f482b818e0cf428682a918060fb418b88810fd61f5c509851102e60eac1078724867b20ac444805f06790b0e16182a48f7311743dc482b85523a4a413c03b006e463c55747b98d22430a363c23d1a511436154850c8a0b1c94113807685531b2436382a9002a20ac00980430a0a031c05d86c38eca4de2315c7cb0ff5141615486c70d92141436e8eb1002a20ac009803d004200cc98286c32556031c7108687142648ac18691df17420d6c1d78a25144628b45178cc914be31f4676805d1c9a22ec198901f2186038c22e8e1302060f64473916914d9141615487d126b10fbe01b8e1285530aa483c87e30d921b1c9d4938f23763e9c04942a9818e1f6415480bb25b222343b58ebc85531b0c34380c714fe017c15483ef037214145b488271fd64f746f38a3b1616335440f836509de2c82311c3b1144a288c66a895100ba37443d687ab1ae6188c4db85af062a0c4c4f2462391f220442ae8d8f05124eba282c0c7104e29fc36183ef03721a1c4248551174204e65128a23195e141409c8b83167a45945ca4139954a1c5409c86230c96356a311d30b16710fbe15484810d8629fc06382cf0d0e1ee41f78b93170a2e345b08b990e2a20ec3258b8d16de2bdc5618a891ab628ec51f8ca3065239344f390c287df031c3dc86c307de2db47f58b71107632ca1f7cba114fe1ee406386871092288c02e90c3203e03f422682a90d8e0fbc311831709e618ac1a9809305da)) (q (ReplayFast.packedGroup 6 0x87421889b70b021c5c31f846e890f01bc48783fb20161d6c40d8a2519da2e948dc4183830636c4509806f121e2e8451280c71ede3e842438921255615643a78645002e004c00a89c7076201bc48783fb20160d944a88ced195e031c7b7883d007a008401991b9136636f47e7821d22de26dc49987171ef60a323a7c01700260054037890f174228946579178890f01bc4878ba1144a32bc0638017002a004c529917883070fec805806f121e1d6c1b288231446017400b8015002639944f48183018e3dbc3978fa1013a284c1a989c722fe1d3c4458879260a47049558713090d1d3e1fd900b00de243c3ad83651046288c7b685110e2a0dcc710930a87f7005400b80130086027466e86dd1b86316c3a792bb002e005400989b300de243c40f8a2f11762894676916912a2031c7b7824f00661cbc1fd85591426271c8dc884b075e3eb44db8331016a22721fdcc5b00de243c40f8a2f1176005400b8013158a28646e1874f2576010c7d092ab0e26248461d848707f64c14343911903d2379c69786351b3e285262dc06f06b6243a562c74f2576005400b8013018e3dbc5628641142a18dc982863518b52b163a792bb018e3dbc2a9806f121e370c00b8015002600ac7d08a13138e0d6c4d983af14be325c40f911901b228bc1b588bb158a05126e1c74f2576031c7b7806f121e005c00a80131b8a36c45d08a25195e370c50c8641142645e26e1c06f121e37146d8874f2576370c95580c7002a005c00980431f42248438983fb260a294c0dc91190d0e379a6e2c74f2576284c03783d70e9e4aec4878fa1002e005404e8013138e0d441a9836b13660ebc6e24dc38e9e4aec00a80170026370c50989c69b871d3c95d8017002a004c4d9806f121e370c50a83d71f4202741d7835106a60dac6e2c18325f9370e3a792bb018e3dbc2ac83d7049e01bc4878017002a004c0198fa1013a20f45d08a2519da370c4e383b106a20d541b591b91366446415e89b721be384444e86dc9b871d3c50992ba9b7b20f401e80211ab626cc1e086470c8a36f4197474f802e00540098fa1013a219c3a749c5938a13dc6b992230cad34e62ac869d0c2a16bc20d84c48e9f005c00a80130066008401e806f121e382466a874f1b6221a61ad83b290cf0f5c1ee8ea7138d1d3e7048a2318e6219c9828017002a004c69c874f0f6621a269cc3dd1b851d3e4339305112e005c7048a2f1176288c639806f121e218c3a786dd236214441ad8dc5112e197c07088610ffa0eb48d44869802e005400991211b851d3e7048a2318e6005400b8013008602743a7876f0a221d4c3d98ea490cf01bc4878ba11cb6004c00a80171086257c71f8867144631cc037886310d24f4c51788bb145a39343d98043013a0c5c3aa80e11a720d541b5911903d210348d786e69cb7288c63988631cb621a671f8a2318e621944348db29cb73e8404e93d30afe21ba71fcda31c6e292466a8e089c6f218c7d0809d27a615fc4384da3802e005400986870d261a346d14e21802a005c00980431f4215642a992ab07f62862668d2f301d23342709c54b0f0e12d2708c015002e004c021809d19b91d3e3b7874e9c1301bc5d0890e9be321b47db91569b13469c34e8fba97f71dac7d7406f80de2fec6a3c8990bd233ea5fdc013002a005c0378e0925564c143678bfb186a031c71b888d1bee26cc93b85111ede1b7494189e90e2a156434491fc97f7384488c930503d2004c00a801700de38249558fa1013a0d6495d8bfb06da384c3498df1142a060c6c483531ede0f5c4218d0b10b2351c5264e098bae38226f8c8391be1384e5fd836d260a4aec708911903d201bc7d0809d06b2005c00a8013112620a46d88e0910724aac6f8c005138e0c5c1a983d71a163edc697406f9c22446400b80150026286403792bb1be2224c44c8db122524c126f8c015002e004c50c806f17f60db46f892ab0942005400b877724d137c600a8017002628640378e112232010c36192bb002a005c0098a190dba02ec7b7869d1c2615440748015002e004c021802b141a115c4f48df11cb24c12709c0bb1ede005400b8013143218d432091989be317cc6f8406f9c2244641ac8017002a004c063888d1bee26cc7b789c7180e0ebc50a806f1eb64aaa708c36f17f622346864bfb802e00540098d39062e2fea704c565153137c63c190fe9bab03cc0f881469b8b35243d04dc3a4d6271a2adc55b0e3626da6d9c017002a004c4378d0b18521a1c6d1d2ab12be15b481b4cd98bb633626cdc5eb20cd365e5b2864b1739341e3fe8d070ff5042608681091a9600fa342d0e10d09361e2e381d726f1053e5aa85790dae2c1c81d814f1692154c31b868d1cb11c46408836106610106907847304861da469491c523ee010418c8edb23da43ea0f9c7090e2206960d281f294d706ac3958503084a29ac03b491f95ce031c57f4191995e31f441e855322da160415f819109ea35cc0338a0b064a247c6ea89b6923f31f42c084f517f2247c44f4d819f9a2932692cdb318f1345e2f4900e9a0f03d403a830899931a3481e4c91973a1a345be4c6984aa2dfa611d20d0f41295e3c7860e801b41842d390c32322209c52b800c98332af45ce4bf196d22dc431d8b66853b15cc14e8bed84921fb25efcb690aa22d6a151c2a3018e2f765ee87db16ad) (ReplayFast.packedGroup 6 0x30b24c0c2a1263515d61a38d2723361e843d1801325f626042ba921d1e6a06a45e243e38f820f8c4364a53a41a1e9238bc71718712866448917c87fb15ac2b48091088e0ff250bcc71173128562398a138b921adc4f4c5cd1b0e17224e3d237254126ce0e4870a92bf4e349bc490f8d1a2d6a3aad2c30eaa025405446038aea15cc04844b18ba2172c2368602812b076475740938ab212c2048c091012a024c00949018f921ffc27c87a0916f059c318489d84861dbc86b48798bee30c2433cb650c822dfa432cb610c822dea430c7d50fa6004a41ac70f0e1a152c2ff402f805e1742411c69d16f91fde2e985c88e7711ac554473797320cac5cd46dd95f2248435c8671022e4602312c8910d72220a2bfc5f5009a384a0d2c1a50e1114463b688b6898f46544c191a689631a7465d9194893707bc385448791424114209858487f725b451a41f7809a2ba40878dc9039a39420dcd1c50082090c9078bd303aa0d3c23992da8333496c9cc417790d60b8c43741438f022e7a05bc0130d7a380a057c69d1b51027634e87f680df140c6364043959e2b4c57b883515b500f62ee8eac80670fd4009402b82fe07dc0d6402186f6160a00bc7ed08561d4200ac68d1ef1004e01592bb002a005c009804300421b743e881fa805701bc4878015002e004c7d0809d006636c441c8ba1144631cc01587b3007900ce01086dd002a005c0098043013a02bc037890f07f6402c1b28033144631cc7d08017002a0274009802b224238dc42189c71b46257c98280c30452197c5e040af8f661d5201ec021015e1b72019c06f103e243a015d12110da15fc4e34021802e00540098fa1013a060c95d8867002e004c00a806f121e0fec80583650eb6060c95d8823144631cc3978fa12362144401588391086211450a895f138e0c5c01092ab0ada45fc0dc8a990d0e21c43d992f10f42134c312837324f60ea40a1814105324f6a010c02b100e01bc48783fb20160d943ad81832576208c511805d14562f8c00b80150026169c0198a1900424eec4328c788043005400b80130b4e00cc50c83fb201601bc487875b03064aec015880706ca208c5158be3215621144e383171086257c41c8a151012288c63991b10a2228b47268a2518fa00f40108fa1013a27a405b93050d9e1a4c1a9924110be18d471780e18556160205bc72f030601bc0098015002e4aec015884312be038442289c7107228541fd865f112e152c43083cb227100ce00b8013002a060c95d802b108a271c421895f10722854037890f07f6402c1b2875b1046288c63991b10a22159c0cc849b1e6a225c367402b802e004c00a806f121e0fec80583650eb6060c95d8823144631cc3978043005621bc4368ca71b664c1405b84b1255646544af80e100661cd422b926113d2121c50c40338e5e060c0378013002a005c48783fb20160d943ad92bb1046288c639886f10da329c6d980b709624aac8ca895f01c21f0401e80330d4e2ee49828043005600840bb89e90a96121c87e8a190bea498472b91190e321c5c07f88a082ef060c95d806f121e0fec80583650eb6208c5118c7310da1f046538017002a004c019803d10de36cc05b84b125561a9c464890b236214448ca895f119e4c143438a2b188a335401580211f420fdc88c84c71432322432d85670bd618a46ea84d3076605dc50a44c786ca208c51788bb145631145128c7d22563e040f58d7305fe1032258d30503064aec3e08687002e004c00a806f121e0fec80583650eb6208c5158c45144a010c01e80331f42173c0dc85db0bbe153c2b689e9223226dc7b780450e6a1a8c5fa40b780de243c0c192bb002e004c00a83fb20160d943ad8823144631cc6d9930510da1f044378687194e28ac6228043007a00cc7d080b70e6e12c495585cf0372176c2ef856d13d244647b786a307ed12c600a801700261cec50c806f121e0fec80583650eb6060c95d8823144631cc43680b70e6e20444078db3260a1f043d98ca710de46c45158c450e5e010c01e802b004200cc8ca86a71cae257c5dc88c9017a03844ca88eb1516040c1fb89e90a9612c43fd8431112e332c4808db10ca6131a39dc06f121e0fec80583650eb6060c95d8823144631cc43680b70e6e204400b8013002a36cc98287c110de1a1c653805d145631143978043007a00ac01991b72556465435385b512be232405e80e111d6040c24389e907ef01145fa40b7901e01bc48781832576005c009801507f6402c1b2875b1046288c6398db3260a21bc3438a2b17c61cbc021802b0e7a02dc50c91b72556465422b895f13d2038424340b780de243c40783fb20161d6c1b281832576208c5158be30e7a005c0098015144631cc653886f007a008401980b72556116c353873a816f01bc487880f07f6402c3ad836503064aec4118a2b17c61cf4408830b002e004c00a8a2318e636cc982886f0d0e28bc45d8cbf144a32bc63e8043007a00840198fa1013a173c0dc83530bb6177c2b683f713d244649358f6f08a2011494f8db122d645b495b81ff1aea02da3a7cd2d0f7e145c39f473b901e0c3c18888a51516234c3e0873a890f179c87f41839426060a237c847142d060e00a8017002601bc48783fb20161d6c0c18a19103628946768c7d018e3dbc2a9803d004200cc4e3884b06ca46e424389b31f9e))) (q (q (ReplayFast.packedGroup 6 0x32c2918b7b16c22cfc5c28b15075e0c3479a45239206031c89a881f0e2a2894511896f18fa4a449858ec281972d7c5c18b1320722cf2015c815024e0d341fa8571018e0fb41a78d8709e64b7c99d856f2816159403985231cf2065423485cf0bc6032c0158c110cf5148e40a8127069e361c27992df069a4cec1f68c1107a1082e6ff8a44834b11bc3ad8de8824f361c2b88815018e045c09383ed00d6084c92c8214824f049c2b2810f0a9e082c9c98b05166603a464b85651666031c59b810f0b86045c2de8d870c8218dc5a08b39034a4cec945420b822e15c408785c304164a94442420b9b0e15941eb933b0a4628641ad8b09161e082c6088b168a473f8429141a5911606948974523818e0d6c6088a192191049e2de8565021e34442e1811701fa15bc2b888150a9e2c545b08523024e2cfa291c0c707da28e4291412786b203a40638b7b075e0c3460383311732252c6428cdf1f3e160c0938b850c6a0774445870c9a2334445225135971a2d745889275272a2cea896c1dd0e1533f631b8cfc9cd7154c31f84371cd52ec60268bb0a2332df45c3868916e143fe18f8816a1f727e451d50f1a4d2109c39150cd970e07a458b4dbf82ca437205bcdbf07ea02da865c88f0fc7220443f87e30d7943265b18b5916662c2467b8b5aa1774bdc5ae50a59b2e2e227d3cfa71c4e0242849c64b1ac905ae0b5809091af235c5418b40a123088c9dc50798ace136c221819897df15445f7881ea07f437495c8bd6a077154409150378ca60f0451788bb144a33b466a90ed119e383c48389c503d539d62a88e699cd2207a18fc31d063d281e42f872d075a281a62bc43f1ce906562ed8c56831b06340ca86e2a02f043c1b78a6f202d403e34e90c92329402e22b809d8ab21c5404e4fe5821e2952797c5f1106539be609925a978718443078185082a2f0a6ccc5f11b5534ee3d98e6e9a3f0dbc7304bd39a3e0cba3aac3b307823cba33fc36f021e19fc40a8d3b1b0d19fe1b785e515d22eac3aa867f1fc91d562f28bab08ea2ba40ec8d9917a60c6418d87549fcb4b0c2e38eda848f07641234fe388da36946c38d049f472e047d18b889cb7079c3734d059cb634127e6c5f318613ede1b691509f5f090c3a94fa588e61d2a7d0c1a727ad3dbe7b780c7094e4d027b7c4a71df13d6e1f880129df32a5c77c8b949e7f49c442c4a6d94da2e5c4238b7e9de70a845ea4c2d8eee278a522c14f1b0e20541b78a45191e29ba522c5e50aca15c41b78a4491873a3c4618d5a829f33ec77985651b0e15b440a854f094e48cc4b4814f161e2d6c5ba8b871ab603a446149fb9a8245aa0a7c4a712d248cc0a78b0916ca243c7148b62829f129c4b48727029e2c5c6488e588e4f2c6479f89fa829f053c34691291619053e253814f03f225a49198c2d0e4e3e7c5fc8581268a23646ad8777193a1c9454d8433146a28fc481821b114a25b4726909511fa184437181e302b51c9e25389692466268c6a0896d14761844782885502a20eb41d4820f1f51148e1d592570745069639385230349165e40a859699f7226467d4f3f947635046b24f378c82425267dc5dd19f53cd67cf8c831ab13bce6c38ef3111a4cec78cc6cb22613c1652e8d5a9df3211c5be4edf9dbe2e0a779c5710ade3bcc36686cb0b8644d2779c88d11013ba60b283aa9dcb4cec23a8da69dbf3b7c5af414f829e2d12770c68d1de13b7e5898f9f16f13b0e59b8b331f3e2c1275ec4bf24f13ace478812a9d630c344b9490f921e2d62757c9e717713a9e7cf8b0a9cef026404b87e8998f331c73b911300653a6e1868b1a9d270f7459b4e9196522c749898b2081af035c0484e77a3961af460e489390fe076443e4111861a2d0a01fc111007d14069418b3d10962de21a4c34916c9129e4498777094e20bc42c885b03560b2403b85030a023b1413b913880df01bc42c44a78eee224c402882d10b2216c37e942303564dec03b84a705963b12286c2f524c50dde28683770e49396e2f0877108da424c29789e89ca31de476f4e3f907a32bc4d088550c220eb40a883a69c6f1c644db82050e7925561c689550c2536066c08f789c17382c6df8eb3002537162ee8dc49c5f2ac46c34e21a3e21842709c1d90d9d0dde1bb8e11858e0c22704cd871c01380e50587b08d7f125c98046bd8d7a1afa6eac5f720b9372629786ce9b8b223c4164dc38ee650ca35fc6bf002525564cf8954863f0c7c048417182e225ca5edc01d0fd92af62f48c2e8d9347d444c935b0af21e141b6883317b60d643928b89173a4a245aa82230d92370c328864f1579370e10d90951b852af63648b8903d22e741e08aff15962a4455e8dc5129633b4726896322923d2420782d51c022d0c7ef88cf1c1e35ca6e2c21b0ace30946e1ce01168536f6150872317aa139c7514db3a406205c391831f088602424a4cd2912921d423a2c01d0032502c3a24db18f9a1f3c0094da99b0e205a0e5c1cb03920d4a6d1c5590aa62dc47f38b6297ab2f543d14d878ae215bc0484d0987824882665c3e922c132ee04c934a992743341d24c8993063002638c5531cb1316e07481e91926162261cc31d0aee205a616cb751cb22c325e2cd0911023bcc5e0c6cd002503c60788090974b484490e809095f33be45774ac58aa645ac2c08d7501ce03748b94a998ae6) (ReplayFast.packedGroup 6 0x35aa170c73d05c21ce2864c3e124f9362e6c588549783175c5e04d3f8bae20cc5e0c36f00590de60e98d3e831b1a2431d8a25144628b4657805d1c9a215415f818c83671b2c5e0418d934215642d9818d0dc64a144db8611036602f46b9837925ad405e3d68ef1236243a45704f138c8e3c4a7d7c5f106fd3b764488eaf9d921af443e49e1831e321a251cda71f4a0454251476f8ede3eba251c753049600ba201c81f18ea3082174c86101521d4a13fc5590c7614fc2d741698486497c0b4876d1dba100c0ea801310c20ba413f84a313c1384e36286c1002537ae3fe8f3d0fd1064632081909b5f00240064ba986d62ea25d6cbad1b0d0426239847502112ea60878ba9080611cc07c49a78d4e269a6d5c6bd110536666cc81cf0031366651081cf003536462e984750b91338e1838ce29aff1b8437184f11afd35be69687bf22bd32c63b4805e9757206c65885ac92bf177c5d547078d460f844374539878245b21a2c0e9118507461b681b883330f5c020403d8a4e384a006c03d160a00346d58dea807b00346f58c3103a100362538f73168237ac3b58199166600f43978ad7068a046c2fb85e516722cd49958d1f0a72223451d8a35147e486c5a18d411946393468581230d260f7c0064539894e3dcc5a0803d1ab50d166f58345007a2c140cc8b330bba2cd46b389ad129a129c5a0847da0560e821a2cb0503a32ce42538f7316820664599803d2859066601e8deb14d22b5c5518707160a0d640cc8b1b094e2d041e0861d167207a41a28a3b147e29044788e4d117611f47a482fd03a217b437486e3166214e44f38ad883a3066458d8707160a0d646f5861d1672129c5a083c1007a0d1452088bb08fa0bf47a48a3f1c9a28ec47881e90eca29a456b8aa313c62d0c1f08e67166235bc6c885391d5d06662538deb0e0e2c1401e8b4103322ce40f48345147e39347db85d70dc62cd4349868903a106666f585e91f6d032e0ea80ca807b00f459981991bd618762f48c30833300f45998deb1672129c5a0863b166e18d42b38e270ed6205c07c861d00e206642128bf28c3b159c30e84252276166c2f88e348333159c80181990c52108c4af4ce7841a08a2383cd991bd500f62bc803d0dae129c3834c2f8d324b4214ec7710ada341201ecdeb0eca2ce46f59017053a2cd42ee803d02fe29145a08641166e1abc6738daf1bd6045408b8d4a853b30bc2fb90170a0243c458283591bd629a456b8aa30c8219543298b37018e2d0c14e935f147629241d98ec3219216a44658d730d4a2824435913d0f5d432615687ad167a46ec7d350179f9a37ae6f590bf219202ec59b8b33094e2d043208deb202e154c58291511cb22ce28a8ccdb1bd544be91e9066a1e3129c5a045bd8bca16f26f5d0c901762cdc59984a70eee2d047b9864121e22ce464f832d166a37ac58250f19662432459986d701762cdc2538b410c823dcc3bb8b3b1ab6230c51d80e919462c148e0836f1a6a2cd2864cd47219143ae2219032a1933e645988b39225e2c6c59d84a716820f0487885f10bae2c1459a81e9219243ac0e850f1894e2d041e08777225e2c6c1ab8b3b1f322cc43ae8b3914d22b5c55189e310662d0c1b78b05008a07a48a881f921d62cd40168a55086203f409588ef11e623c46768c450766494c91c919f07c20f7c5dd50eb83d22cec1ab875d14d22b5c55184570d26445487589db12c21944327914908120f848785151966244bc58d804516761d745348ad715461c8c218844322862cd422b8693244e12428a1c11514a944be3bf8ded225e44d668d80f8a25f1c8c2c68816a1e30d646978e0f07be2f2a875c6e3013e2772864c63b1bc93ace7598a3a9bcb1a246f291c0a0cf115c2ac8989136216d4621810117e927ee07489faa0ab1dfc392503381f2205a401c7871005222e3bc87fa8fc7222c66345019ee61f8c0cdc19b0a013dce5a088d7018e29723f1cf730fc62d0a7b9cf731ea2197c4229055167e0d6c32f80c310be086c1d68bfea0371a5c34581d183a22d0a28dc51b05ae233a77ec4391dfa14ea80bc783202e2ce492385f3166a278c34e8b42a02f1a343448b43166a22342504cd98d76043466c4fe18ca63cd627a8e749daf16b43d58d730b5244f44364e798f8239e2761c3e11dad39e61ef886c9bff1a648c386e2832331f40c8916a8337031c0cd4de986d6178c0fb4dc18622038c19947e3911602de05b87e29a231af44404d09a0663652665c03f02c6035a647c5eb0b3e05bc0774bc38bbe2ba2532c4830b01296e08c88169473296c2c14a15804a2f0a33dd01b14c916f633f90168ae303e4965456b823243c2017cd87005d06662b381988a474a4487543e3908a0f8a1d0c3591a110a762b6829c86370c64647420b829237020facd87275505fe2b78a148063031c018417987420c7a0bac317199505be2b4906682d34b3c07c41198ad2046207cc31901f102460b4809082c7058c048414982de024208ac115012103be0778090824f05d404840c98192024206ac0d50121033e0678090823315ac04840f986360242068c0d1012102c605880908037006c0bc4019803205e2065c019023100ae6c38815024e0d3c109834d267600ac5ea83f50ae2031c1f6817f07ae08ec12485650a9e082c07c8a1903ea032c0a281490bc629ba065c0c70a02)) (q (ReplayFast.packedGroup 6 0x35044a3930f246a370c58c4c7f805a2cbc1af8b9a829b0534063866516ca197c21886351bfa00b45978b9b06be39d49b4837d16e531de0639341018e2e7412a8b9b1b2e32ca192c3251d3d31a67929144983318d42d24bfb8d1e33f25d3c30b174d27e69198c1910aa2e7245bc6030356069c45b84db01ad27d68e691db2769261e08783531db6092c00985df1b0e35aa4b3ce41168525363d59016925f0b2c0d380768da748cc12a88d6888b1df439284450e45151e2a386d28d873cac5ab456b914e026c27344459436111421f91f08273180c40b402d894e2e74016813907823e648528c7f1ab628ec4fc8f5c899705d41f58012805b2cbc5aa8c691632011409c8b89005a0d742658b65054603a40f48a39094e4292265c4cb17f6129c5ce8b971ede2cbc6348b1906ba2d540228139171200b45b98aff15222b2c494892f197e32bc66f8e4d12ce07a41e0829d1e2a45246978a1d0f561eb408082d51795132e5fd8777094e2e745cb8f6f165e31a458c835d16aa011409c8b89005a2dcc57f8a91159615ac52089f51322132c5c88fff1292401c21884430456083410d90990452098c15682c71da61b0c78a81af05fa371a265c777172e01145b9875d08ae388c24984910f6614cc21887ff1d8a0bec265456b894e2e745978c6916320d745aa804502722e240168b7315fe2b2c47b894d117607a41e0856b1a5e287416a898717221d74004909f18ed261e1ae81e91a5e0f0450e82d5008a3ffc804843104be42646128c768ad7261c60f894d17f61ddc2538b9d165e31a458c835d005a43ec7ff8949200e083410d856b184a3a2c00650fb917623dc2538b9d172e2cbc5aa8c691632011409c8b89005a2dcc57f8acb17221d74711923d00121edc63b4bfb97f63f962538b9c97f72fec4c48ced1fc940263b2917312912fee5978b5518d22c64022802d16e62fec7d4936f143610c4248875d23422e427f2cb2f18d22c641ae8fa926de086c50d8443089230940068bc723e13e4e87187a297f7113422b8bfb172131de1e0829d1e92040463b4ead844a01da63fcfe5150531a64e88b65005a2d5409c8b89094e2e748528a630ed60f0463f8a3b255a45b46344c7f805a04e46a08fd5261d298e2538b9d16ca2dcc57f8a9115962e4405d8b7f238206444d849d18eee46ba479ce011b5d00b65378139005a17944798b650aca19fc53148f3805a15e42de456198fe402223ec00d11ae0edc67a402d805a2c6409c8b2f06c62e240f48b6516aa011423e88ef220911f62538b9d16ca31f42ca402d965e2d5458c804502722e2457f8a911596175c2b2802d0b9a4a3407e81170d0e07a41b1829d11de23cc4788ced188a277c2538b9d0d863ecc3718b910c6a19442b08eb9086203648cf83c1066e494c835429d83d20d8c095402d805a108c07c8e5e805b15940168473206500b62eb802c8273351c8508b65053a2d5436b8b2f0bba17dc5b98b1908fa2e4405d8b7f094e2e7432084570eba011457f8acb1ace268c63e8139183e419c40782e088fb17dc58c85dd16ca129c5ce876b13a226b44a6847c93a327445b948b98232380244ace01062e22e408c82a123e22f548f745f39c4e450a14ec77d23860a7444a8b9d1f3202ec5b2923316fe190485f8b19078243ec6ad429d8be61dc47568b9d078242fc58c8f931f321c944fc843116ca086c51d83a122da252c5bf8c85053a33145b951f18f461e9c29484dca3df3d148e551ed8782478e32091dd8d3a0caa8e5c3a307d60fa400951078136025c36a4fe584aa48ca531cfe5190238ac5319106a377040407f8bba8957361c3a5874d08ea12aa814d0290029260e7618983243d46e61f081df1a5d46be1b78f2ea35b11347855049a092469a8d5c1150b9946a62ee85d7235244c474751a99d1e074400f51a18f921e8a605cc0b22b218b431885270025302e0b98c0aa3330f1c15e90f2a31f1ecc8e25189902a166a6f8c35705fa0f7c3de8df0a1171c1c467913d211546065e38254a2fb392c577517981da002c8ee48b5916a0952871c26121c61ffa8b9c22b1f62099a045c075011545863428d069eb71af47ad51318012095400650cb8c8e231a059c0b321413a6e43e91110d79224e44991110025223e9ab8728816702cc1f983f500261af44479130816745cc0594d0d96462c7c6038b02958b2d245a28c07160d244e86c8daa82e3190456240b3801a432c2fb85e9111e031c25380b3172a2de45af8b130eee20bc1aa8c06816702cc48985e90bee458400680c716ee129c18681709227223c65c4171971e2d7409c8b108167129c006916121963dbc43185dd0bd20a8c2f985f7018e1b5c38a8d0d1d360d54186930b075e250c4c38331225e02cc3ae817116a502ce397922f0166244c5a9512f961a03a45ac4913816605c65a28139160d02ce38a891317c648f44b98975187e3c344db84571ac244bc0b8869f01660fba74dc777111e20ba686c4a722c217dc2f4888f018e34341b68b2d1d362c8c58f8139160545862ee85e90bee223c0638b6716ae2c2c8b08777105e0d548b98c07001945ce44793251a2145862ee888f16e24afc440515f8ee6343a684cd091c8145563eb8f5b9eb62202897c04513da44ba8a9c5590d3e04042d951518f6646b2788c3e11e2144ee31a870aa1e30c3c1104d6b8d76) (ReplayFast.packedGroup 6 0x107a47cc11f0403224405b412f825e32bc41f83b710aa13dc08f889104122544676830d06b635dc4db8c4f06620acc8cc8201118e410c8b7871b0f2a0e141c583d7016a229455d87d10ec6244a0e4c83f0e3a1eb44b3412f995e20fc1db885509ee047c36b80c70bce08244a88ced061a04bc432835b1aee313c19882b3057a15ec48888c715561242097ccaf107e0edc42a8635023e22442bc88f90d72174c490870d039204bc79048f9823e1b5c06385e711f232bc41f83b710aa13dc104895119da0c341ad8d77189e0acc15e8911118e1564557849091f32dec2ac8b6e883f107c5bd456395862a245dd441f96de2e342ac916e823f031c2f3820919da32bc41f83b7109a0c3442a84f70c6a25a460b841f14f22dd478a811f0c461eb446f89191ae60d6c61283310436401c5bb916f07cb03642bc854f0e3e02e421884470b3e03b45a4811b1ac6180451585a7188a158c007919f0441047e657883f018e107c5ba8f150bce0edc42a8c17109a25a45bc89f106b629e4657883f076e215427b820912a233b41868c2506620f9415e80b90892110c6b991f111f2047a4f8c0c7195e20fc1db8855083e2dd478a8a790bce305c27b820919da0c344db835b2332410a20fc0c70bce32bc41f83b710aa305c426896906b60edc1ba8caf188229f455b883f10aa191c2bc84f704122544676830d184a0cc410d82bd1196231c49d88df092226dc48d820107ca1c9421884470eae2d2c40e8a2b188a259c8bc828d008a107c7bd496792a22b943ca89668923182c2af81fd18c5107e20f849092cf3dec1c5491b857a4acc83145e79236031c01885e7210a33b41db884d061a259c2f88b19018e1b24016496796ca42942fb9010925b4e34123491b8bce00c465783b7109a246c5bf89f922da17a45b2491b8bce32bc41f83b7109a02cc42a89690be221741f287230efe240a42ec4430b1a40ca30ccced18bd179e3bb8ced10660d548264031995e447c4a883dd1a46062427b830d0772082467683b7109a00c46278c250662232c10d8a090f5e401c2f385790af602ec85390ba8bcf32bc186895107ba0ee488f84f70412348c0c48ced0062313c4658a090f5e30946ca8795123607f4110824f00ce2734142ccaf223e25441ee8d23031213dc41f830d000a26dc36b860b0cad00c6657911f06aa0d5c1428031163e240c2f889f0806332bc88f828506b20d544a883dd1a46062427b8d95061a0ee4104883f076e21343c286191e7634d49818f2f12d2179c0184619a3ca2a6c5848a611bda28246b9907b0f5e0a2481a87951b1e25c2142c35906aa32bc426857922ca0a1430c8fbf161d186679d8969017642fc0dc85e7a41e47147ff84231f390a161ab89030bce2c92104cced195e20fc1db830d014602941048adf050a2bdc42e83dd223e102c31a896118e6186406c8331066a0d5c10d905515a5217657f891f016642d457546199d722b8c685919515d6345c573461788ae1ed442e428586b6082456f8ced184a0f9410d8431088e1c943ab881d145631148464209995e3904676864b0c822bac573820915ee0a140748acf0bcf17dc85042858af202ec1db830d06620d541428dd5159d0a161db828484131904573864b15d60edc1868a5f159e08242a8918315c508262f38ad3061a0edc320881915ce33b463e820901c60cd410d8cb11f1e1cb2104c83f061a26dc03d807900aa254430b88fd126e05741048c628c2f20fc18689b700ae33b448c90631aed179e320891f00f601e402a895119da20fc1db830d06be0f741988d951a46038c2bd815d136e23fc61382088b270d741db830d06620364612821b21a2437c854824f107e41b455585930bce20846ec875718f62a9a2f3cab7007628ac6228491154e111c2f38c191ab5164e1ba86d7001231040638ab289231d7c2484417882e40b2217c64719690d1e6c39030829b38d42d040c38c6a031c0a68b9d125a030c01691f51bda1bfc391859317e5030e063814d068e030c7419341085d030e063814d17362e740618635018e207c5128caf12cd10be0638b9b029a2e740618e95103d0d1e1a3814d018e2e6c49680c30c6a2e246e180c7173a207c5128caf12ce32bc63e80c716ca2e7418b842f10aa0eb4634442f901247fa1a3c14d018e2e6c5ce80c30c6a33f440f8a2518fa31dc4048a8326220c5c693834725760fac0b9914521ba1a1c30b86191d02384c2308b6516e64c3c64b8bef08620364226842f01ad31de06380c3029a2e745cd8cfd1712207c5128caf0c6a21541d68dc71d8a0c5c634cc771a4e0d1c95d83eb18d13b164b38b9c9b8f031c5cd8b2f1d8a031c0a68b9d018618d46e34ec58eb61d7c5aa8e67172133f60638b2f029a2e7431a8cfd11ae031c6598b9a99fb05340638e8326822e6c5ce80c30c6a33f46e3875b17213a0e18b8ad118260a6431084d90997132c1d54dc79d062e6a67ec0c7173605345ce863519fa4d046594cfd95a23ce48e78c13002618641f59144925b1d8c67e414d818e197c496814d27e2180c6e38cfd0ed23a7e70093689d17049c1d44cfd818e017c67e802c9bfb1d6c5974dc7829a1c8a6e1cf2924b533f63bf805e8187031c63f86350186089c4968ad124b62e745f9835b17352fce0638b650186089c111821b01762fcc12a8431001a04441db89671476)))) (q (q (q (ReplayFast.packedGroup 6 0x2bdc1b280a48717135c00940a580f201ec02b807d00aa01640528afd046a2bdc3ad838b145632fc6229025043601e403d805700fa015402c80a515fa08d457b875b0772374c84643b98ef21c921c5c23515ee01e403d805700fa015402c80a521662bf211ac235094e2bea1afc11714a906862b285f1190238ac0e681a084c70f047a6423587820d5c7a68963195e25944a3892b109a01e403d805700fa015402c80a515fa3ea410d9025065e1d744058adb1ab6084631a877719b6289c05d8968814b401c1ab80a50616086c1088afb078233cc7a64211849e0294108822905961d8c391881500de368444b80090273380456b40a5846a2bdc3b284a715f60d5c05288790c3a327c5678adf15c60f0460489651e99029611a8af706ae0e2c10d835f02720ee43b28adb014a0284131822b0ea211342538afb0eca02840538723078210c47a68965131612321dccaeb15fe129c57d8929195e00c456b88b515ce18ec88f435f894e2bec05280a10146029c43180b30fa22ecc48f8aeb1c8a0d5431d822b092a1ba211ac13915b61d7c1c5821b092104e61af83b9071611ac3b3875115521ecc43087d5041a1f4457f805700fa016403d805500f22bcc420823515c608ac57b821b0af61a7409c8ae68af70294050886b149224ac1b28262846b028c0538117046a361c0178347187612c45738aeb15be1a1c31b8d0288d71d9c7e684a71cce22b45758afb15be11ac7f18ae2892b38641314491903628ac65f836520490d7e2368ae308ce1d9c1c5824f06be2bdc7e684a715d62bec7338adf08d61d34391820d0d7e1ab4114446b8c9615443d987d122e22bfa1afce670772119c235838b1ca2137c2368ae3089a1d9c1278adf092a2bec39184310d7e0d7c2bd8077058e0b2c4028da1112e2bfc2488bee8af711b4571846b089a01c41148d4b041a1bec57f8bef1cea1a1c34e86351cf62b9a24ac46d15c61544226838b04360294050835f1f0628ac5118cbf18e6017413185b5045603f48d186fb0f662bfc6c18e9c89231a4c575441f95d62bfc9e592850d2646a4571438b87161c921dcc24f07161c9450d91a0858b0b14339438b8eca1d9c56d875707162bdc05080a7104228ac65f8c45204a3f0c24a438b8eca0d9457b434990da21ac0e1828505662ee45738c2115c50ace5598c21155d0a1635286a116cd082608380d683931d6440d40ad89b64b249ae402d815a22648fa802c815b07240569287005907263bf802c815b00b405685f10d922c62056c02d1fca21348528b65015a2e243bf836d039234d40dc80bb06921c9a0e4cb551712298c0ddd20f238a165c05cd0330852108c3a140ad971221342f685e10bf22d9485282a30e4d001e2f3812f01722e6c00380090dae33b41db830d18fe0cc40568b2f043a3fe45658027041232bc41f885509ee064c4579043139607241dc86570e3629ea003c12f0bce02e45cd824f03760a141ad8006850b06ec127812f017202b4013820912a232bc41f83b7061a0dd45c48c4110aa0af427b88af11fe107c1c5800b03fa4c720ddc12f0172179c5cd8ced195e20fc1db82b310a902e62488285195e20fc1db885519da49941ad8005017206ea248c285195e20fc1db885519da093c24882b386b60aca248c3dd083f02b44a88d9503fa0e2a142ccaf0bce20fc1db885509ee02b415e8027041225441868ac307ba365469181fd0312232c4578d731412272c20f89b71fee0e2c1278284883f0af43ca87ae877302b40138caf107e0edc42a84f7057a08246b9812f061a07244db80091fee23e21c5c0ad195e0af441f83b710aa13dc10480271c390a363ae87150c2d06ee1598007907e0c3410480ad004e32bc1db885509ee246c4db854f057a232c49d86d712a233b4198857b122206ec30580071556107c14640b9815a32bc15e883f076e215427b802704122544676830d07ba0d7c69183310566410c4f8857b017106ee0568caf057a20fc1db885509ee009c1048491219505a62a2852f0ff502e63058910815b33b418683b7066a0094521820912a232bc41f885509ee064c05c83b9115e410c47f88e1015a0d844db8795070a0e2c0dd80b512260572056c12f0bce2e6c5618209195e20fc1db885509ee33b41868335004a064c1dc90431ae602e4521835512a20f741ab8d951a46429c5958289016a2e34056877b113e05a40dc84110fd927c64a8883f061a26dc1ee87951b290ee66768d77061a25441dc812f0bce0f745cd40b999da0c341db8335195e20fc42a81931486179c104895106ea153c2bd80b913e20ab43d682b507720e2c0dd860b02ba23f446f80ed06c22e4c5b08b7b20f23e9a4f8c0b90af6064c27b8025115e238483249679b621e8a489d16d01d923e636b8910892332bc41f83b710aa191c27b820912a20c34248891b136d07261048caf107e0edc42a86470392188a2c9d16d1555107e65785790f5a0edc41f88550c6a13dc36b820919da0c346278c2506620acc38f891101b2188c2188ae50b3e24642f581c9000e00d454d85930441072627b820912a220fc1db830d039212444db412f823e224406385e7061a04bc47c8b93083e0d644b38b150fa2244a20fccaf107e0edc42a80c70bce04bc43288f9172618d408f8ced061a3094198821b01b2401c790841e92cf224474d4913a236) (ReplayFast.packedGroup 6 0x2a8c0d9801318222b1c67b83b1156e15140f985d3103e4ac455542699c162afa0fbc87d10fe38340d941878922061c5538759014e00e401a803b103628ac6228be309261cfc29987b322b5061e02f8aaf030e043c2f181f7230606541ad8ab304d2210c54f8bb1063607bc6c3801317860e4c343837c83ef017c557818703ee361c18d849189222a7a18dc36b063507de0c3805f155e178c2488a9f06d607da248c36504d10e4e3ab875b09de2a7a1bec0a71ce61ecc1b4c54b1115061e54d8187153e0da4134c75b014e00e401a803b104228ac65f8c4517c609a439f82fb0f661ff44008779154e14cc249418795360d8401a80370076358c5158a2d188a337c09480e90ef62aac7328aa70e461d641c941398baa433a053c0a7158604e456580c7156622444448ab7158e18ec1ad883d1ab628ec66a8186827304e455b8897014e2b0c1ad805f155e2b1c1e08187144a32bc0038aa306fa380455985650b25061e053908e8273218c05386d71586017c09c8aab0e26061c3bd8211a26a205a0c3c0091c022a8a09cc863014e1b5c01d803915860d6c02f8aaf006e207c5128a2b145a33b45f18cdf19ae394c55f8a9b02722a7c004875b15461cfc70087b31c5d04e63bd836b06361c946c3821b1c0235dc55140a7814e223456540a7814e129c563883910c6017c557803900761ddc64f8009001a04e466b8abf0e463ea450d87a30f4e1f3421284e70ada43fa09cc05f155e1ddc64f8ab7153e0d5c56383c10e5e27b46578ced1ab618d48d4864b04222aac5228d3f02de480c8a140a780be2abc0538acb154a2aac2538ac70efe50cc54d9129156e17746f640a780be2abc3bf94331536129c5638035006e031c6e28ab3156e20f431d81e91ab60d64759405f830e2b2c02f888d02722acc2ac80370076017c20f85b9137223dc0c38acb01662adc053803523ea2a7c3ae8aa71dea0a7454d405f9586124456380a70eb22a9c09c8ab300be12545cf8aaa892b20f42d388270c8214fa248c0a70eb22a9c0c38acb11124852247cc7b044e19d20c3c1391566156401b803b0d3a16e44ba8a2d030e12365d08ac2830f04e45598559006e00ec34e85b9136a2f8c2468ab7094e2b1c01c8cd7136226846578a51030d123601d81391566156401b869d0b72328c52485a7056600ec01c81391566156401b869d0b7226d45f18cd7157e017c3d9816591324dbc3fd854509ce1e82053c1391566156402f8039006a00dc528803b014e2b0c0b28ac7083e16e44d889b5195e26846228be30e7a1cfc38a87b30e4610c40c38ab711321fec299854b091e2a9a0c3c043107a18ec42a860f0c220afc27581872085107e34e8689005a02cc55b4165814e129c56140a782722acc2ac80a6827304e45618165156e031c565803b006e1a4c2db837192ea28b45d0416582722b0c01b803b02ca2a9c29a8aab0aa2098e1ad913e82cb00e401b803b0eb2206c5158a2317c6017439e880d134904e602f872f02722af405d41398e5e02ec0638acb156e1a4c09c8ca314923de45e3800c8273031c5658ab70d2600dc01d85b680bf017c3bb8ac280bf1cbc40c805f156615643ab80a79af63c32052c501014729744258b7c81432684843408f85420a640a4816509a201da03ec099239501ee2538b7a80f3208c5b84059a1ce1e8202bc7a11202483202ac1b325c1008e0218023006a2f2a021c49515ee098c0528ae7017604e4021853515b5010e0528ae7092a2bdc13180bb0272504c2188d1701b217a4021841f15c601e403d805700fa015402c8afd0142028c0538457091a264447b812d06aa023c4194139892a2bdc13180a515ce02ec37d8afb123e20e42b3841f15c62bac39383dd0271029602186fb15f6107c571807900f6015c03e805500b2098c57e849515ee029456980a3014e0dc457584910c761b944ef8de51a822b6c9448f9f15bd0dc624a8af7014a3efc5694043892a2bdc0528ad3159e0dc40218aeb0bee3b8a021c41f15c6125457b8263159e1d0c05d8ae700862bfc34e8adf0df62bec320807900f6015c03e805500b22bf40528ad30146029c6dc8de513be2b6c6a08ca30f1217e402691910966430a021cacf0e862b7c37d8afb092a2bdc13180bb15ce1904052807900f6015c03e805500b22bf420f8ae3014602cc5758de5111a010a3a1c49515ee02942528ad2883f125457b80a515a60db424a8af7014a2b4c20f877f1951107e20f8aeb04c6125457b8adf01762b9c31b928513ba129c6578afb107a356a20fc49515ee029456985dd1dc5098e0528ad3092a2bdc1b688b31132125457b80a515a63edc3a18ae304c61bec57d883910c62bac20f872713ba0f5c018938715ad1d0e0528ad3092a2bdc3a18aeb0bba3eda3a1c6fb014a2b4c24a8af71f6e2bec131849515ee17942eb8acf22522b7a393c0a3014e12446808d0a8df712542538af684c70294569849515ee1dcc57f826315f6221c8f9426395fe125457b80b315d6247c41e863b17660d548ae82628d933ef46c346ad91223b7476487d71eb5185e00389228c17024403b45b58c8236ea2bdcbe124f512561ad881f145e22ec7a683af15ae098c57d926b15d60d6c40f8a2d145e393445d92851e9a098c31a83ad10be2bea248c6890d26247a095ccef025511ae420886e846b41fc07c40a5846a)) (q (ReplayFast.packedGroup 6 0x51a1f9c44d03f500ce1f980328dbb174c36e49919f421caa4b5cc4b10c2253686c8012928b03e41a7493180ce380a494ca9115021ed4542415f9252057c2b384db1cde400a494c15f003a05cc490c097062e0fac4be48b782e6025c87c83a512fa22dc1ea415f82e6057c719831f06a30fac87c415f82be0c7c2b381d903ae2ab4490900282bf159c18f809902be0764556900309be01cc0b983ab0416084c2b381732212166c2d181d703b247ec0a08350924305cc1d290f909a6437445b8076923f043c602924a9237180c0938630922b091c43741138226035a489c7ad0f56099a488cb8516de251434480c716f524069e085ca91ff124420f48f996ee35845a448f7877e306a476c48d04cd158e1fa82668087010c2b141918086410a01ac03500860642470c035008646ea469c0431299234601a8043229d233e01a80431afd232e01a8043211523260218035206d231e02180351d79146e02180350a3522d601a804314291d5602180350ea922ce021803520cd22c601a80431dad121e01a8486915f010c01a906a915300d402189e482e300d4021817090d3010c01a8868914b010c01a8d389143010c4f3489f806a010c48a488b808627121fbc03500860fda311c0430c450fbe02183ee910f00d46c74011806a0042419c03500864082413c035008643b2411c0351b591f9e0218035116116a601a80430b511e26021803517e91dd602180351aad1dce01a80431ef50ece021803507651d1601a804322791d0e01a8043204d1cfe02180352499185601a80430c29157e01a855e8e4f010c01a91148df700d48f3467b806a2b62315c04318c1187602190e88bab00d482245b1806a3fda2c9c0431ff514fe02180350cf514d601a804311511406021891089a300d4021896a896700d44504495808600d47e54491806a2292246c035113d11f601a80431771107e01a804311a50fd60218035119d000e01a804300050e4e01a80431191022601a804301110df602188ae868f010c46540678086019a1a0c043118d0ace0218bc884cf010c6b94247806a3daa0e8c043151506e6021803511a1061e22b8a0c82c71d7463c412b8bce11fa069c7d90c49032e4008ebb0611029e2fa80d281470d3c065834a810348dc790405f8f0e12b202acb3f166a2fbc599403b81463dca01cc6b70d76004a01bc0f102c606b201ac03b15860d6c01b803500762b0c389854f00a900d601d8ac306b600e455780351596031c559855900762b0c02ad0591e1900e601a8acb00762b0c01c8ab700aa2a6c1b3812a80ab017c55d80370bb232043f38054807300d4565805f157600dc35c89211b224a6408b923f002500d60408a9f00be2aec01d8ac306ca029c553902b00762b0c01c80350ebe24c46e640a7806e017c7338aba8103017c55d91c50f661da40408a9b175200dc01d8ac306b6207c0538a228103020401d8ac31446358a040c0810b4e017c55d91c50f6600dc053cc7322420acc5e38aa2810300ec561836700be2aec12187691a5200dc5578713037201041a082470b96174c0958ab6806f00ec5618aab01022a6c1b3881f145a337c01b4081814e020454f8aab00be2aec511805d104e04a63b48ba8814f00ec246408180762b0c0408c65030e00ec56180a70ebe2a9c3ab8aab00be2aec02e8129104d061e01d8ac3014e1d5c3af8aa70102093c555805f15762a6c027812b1ac62adc511854b00ba209c23685db096904a62368fd7068e1d143a840a780762b0c1b2803b1586029c40e4037806a00dc82540a7806a00e45158cbf04ce086c02f90071575020601d8365158501fe2368775175a2ef201dc07f014e2abc02f8abb006a00dc01d861d156e020456580c7111a2ecc5598faf06aa156420f8a9b0b6226e447b8f968103029c557807f00be2aec30e8ab7094e2b1c01b803b0d2620e42db89b1195e129c56385e7001a0f0418b8855116a18ec559407f82522a6c55580a7155e017c55d808100fe347c253888d11322b1c5658397156d04a61ac80a7155e2aac2a88035006e03a409488ed00ba3c32053c187014e226455b40a7814e061c414805f157619fc54d81d1153e1d947f18a45006a00dc14e88ef195e312c253888d13d22b1c56584731072356c2f380f90c76003445a8ab2830f017c55d867f15361d9401b837f1fce17745558ab71ca623bc63e8595094e2b1a053c05f15761d9465480a71566095455180c720ba177455b8d3515362aac074830d03a22a7c253835d158e192c23e40a780be2aec82e85dd156e1d9469a8a9b19522aac01a80371f3e26b447b80e902520d740e88a9e80bf017c5578187014e0df42508aa70eba47d454f437d80be2abc0c380a7007200ec1be873f0f661ddc7d48c9f0ffa20bc416827706ed0df64f98cdf06fa2aac0c380a700be2abc01a80371fda47d454d8a9f01d23c021bec187014e017c7bf8aae84d3444c0d9418795860d6c1be8a9b1586017c55781871596029c1c9881f145631145f183f5153e1d6c7a0871504d10fd6053805f155e00d401d836b0ef600ac6f48aa70eb23d0424987150a6618ac55f439386fa2a6c561805f155e061c56580a722350df6561836702560df455b412b806a00dc0f4812a86fb017c5578ac3030e2b2c9288ac3014e061c56583670236031c559805f155e0f5c1fa83ed07e6) (ReplayFast.packedGroup 6 0x1f4453b8a7b07f90a76022829c8b7f22342df87d70fb206cc3fa45bf911a3c6444942e9911a1dac3e8837f105a2f3c78c86cd0b7e0ba2416c88d19710fc604b83f112f91fc621287228d3724d423e405182be01444468f4e8d1f06746cc459781c603ac4764051a302003402880c7001101463c28051003e02e62cb8243240a02e43a8405182be031c0169181001a0f742b38051001a031c016868720662a6426d81510f421ecc7fe40518f0a445c9448051018e00b4464869b0d1e4c5234dc36d0f0a35443f8915e8d1f46c4291c007148d106628e8f6882f305d4009415f8d0e1ddc0bc88c9186a3d3c20c800d04aa20b42f6815e883305e44648687186a414a0bcd1f50a4605e4063856711e505e63bb86871e9e4ed41e0800d007a148c41691f51efa240c47d883b1032179c186898f11de05e45b4869f0d3610645218bd3128618243238c5d070e0f6443e4419905a17b45a588fb1efa2c3c0228b6912c600f47a78903105e443c1eb8033067e101c3eb82fd04be468c45989d282f317b420c868f0d16276483d8b4707b201140bc45238eee47d441d868713ea3d3c01e8e8f276a356c51d8d41128e3d8c29184191d4e2d5a4fac0c72261276620c8cf71615274e5c0841916d523ee5928419164123265c18b6d08331a4c344802d018e00f21c1c045083205e61c18a6082bf057c2b39071240636c414c8baf02f21e94745905b26a123167b08f511685052e9e0814a8b23285406c85910e56217c10d83ad10bb329440e417d8cee19d4332927b02fa0a52231c36b020e0d3a1c1c8e9083d0de61b58f3280cf019c5bf803d16f60d9440f83e114f233541d94067807a2dec1b2881f144a32bc42692330b5a1b5c5bf8a2f1176288c6398a2b188a2d9c53c83790d521f9c4ec89d305fa39e41ef890d07062ddc766886d081a019c3d981eb1fae2d24278875f08c50de601e8b7b06ca207c426923316fe288c6398a7902ee098e40f8a25195e16b44648cb28343207c5118c731d86289465785ad0aa2048c66a8cb310d20f7c4644135826a152c2fa804d0f0e2a742778bb103e207bc009852d1ed2151c03b413599b62dec07e810f16ce2f7409a8b230f0e2a742268262826b336c5bd8b5916ce2f7407e854b0bea0d9440f905f227e1de45128687089a31f425684b5086204d489d8580818b3abc919407b911a0dd41bc885c80db42fc2f28ded14de06842de403d807a01b4446802c80db1ddc062807b218e01b203dc777235e0312036c03d10c601ec9198b7d018a1ddc44c8b7500da2d9c6858a47195e25a46ad406d87ae3a4c1b791af062e34d45ac834d16ce03f4399806d1361031601e889901891296159867a818b1ddc25280c511471c8c22185f78eee399c1cbc9f92065031625280c516190d7e50d88c4818b2ddc5ba81e900f62df41e0839716460d8c4318009001a22545bc8d9d07c21c543da92331be21ddc53c8e650e462d2422484430eba34945b3914306be0bcc06280770a0e060443e44a580f62c345ba8b7d22522d621cbc4a516b21dfc03d8b7d10c648cc4518ce1286617dc5b38bdd16ea25a47a78d5b146a31cc0918177072d228e2528b5900f62df401e8b0d225222645ba44a58efe01ec5be886324661294586836d1bda32a42f48b6716ea0f047dc83d71d263d7c45c437783d238c203dc81900f500f640c803d00f62df2142c21f04cd00f601e802d107247d45918a790eee20bc7b18355161a0f041bb8b7519b6351c64f8b4916b22f745b38045130620cc0068285147635044788947198a35d482390df074210cc4574285807a00b45b38bdd16b220e45918a79223e16b427b88a31be2244c30c828507e9228e53c81911f520ab461c82288c3320e46f889130e8a23ec1fa43778eee20b436b8376825f1cfc23e403d81662dd401e8f6f025e129c3bb8b7d1a422c3442e83b10c322d9c7f38b5912d2228c42a4619894e2df4097885d01662dd46908b0d03d21ddc417835513c600f45bc881914f247d4591830d15ea18645ac88ef12c627747548c871fbe10648a480e510fb0fd4489485d801a4c948aa887c825f04bc73083550eca4e34496837f01663d8c586887f178a37245b384611db627d4391800d0862217418683af22022d62097c687025e00341bcc3ed10fe14bc9a68df703ae0de2097d1f5164602cc5ba881914f2129c3bb89e316fa3d8c48183b1025e2c341868af511de258c4ee81e916b23f7c20c8a1d1fde1b9c75488a10a6e11f201ec0b31c1630d43e5887f007a1e82545cef31b0d2a0e3bd94370f4129ee04d80970d9d299e9f2841e94c726844d84a6183d20d8c14e92a9025928262a587fa86333e143fd40a38632028a368c3ab05da25f22d2c0f9022a45fa262c3e915250ff64468bcf1a0e14843fd413f9412131207bc4471a2642dc3be80f70b4a0ff409f40c58da203122f9c5f308862f022f9c5650be62f02463c3d9118d295633b867510ae505a247c781091d29462b28a66852727e41494a45993a0462513c443063d28562d285a10cea4fc408c4a0d970a1a1c3468db716f528264ca847c93f304642b280178492005a4f9c4731f2127c689c937b177e03d24e2c9c5023127964f28b4a93cf2d1c3ae8b6a827f04fc02749e58eba2e024e5c22718f5271611e8bda868703e41a180d69373428c3ff49a5a782))) (q (q (ReplayFast.packedGroup 6 0x1ddc3ff400b9072061c46e911f147e393451d8947078213a4005830f066237740764509a29a1eec5c544e9a23e28d44b6883910de0f840bb83c1030e107c645855f0c22111427444a1a2fa167c25085a089d333d4188815a8943140c340819f1819127e6f6800882cb05943d2432d9a8e0cb20efc1df07c2367223ac8391476292488f82b10877191c489432d824202ec5ae8fbf0eee048458f8b59016600b441c86d7065a2c2464f8cdb16ae2f743618b451306413c60084570eba01144da8975149a311476a878885631c1c56a83f482574dac15841218eee04ac64f812082570484196812b007a10ec4268579024202cc369802d0c82154c29c8a3b146a35046518c730e0e3594320855316162c1c0418453234e2fe41ef83ee825710ec2bc8121016600b405d82550eca003423a849f129209243919269084622b43d9812a893f04842bc8c33017511d67df81208877336c0904345861a20cc1ac8029220229d2090c43b068a347c090443b911a127a090c345093e0484623849f068a21dc090433f9dca11d46c392dd0ba1048619f864b093e0d1425080c7007a45b41d681211e0a0db421d8a94894315e424f83450eca128424085fd13c5128624f833f0c9628fc7268051018e00f441e8553146a25b430786e10a1228ec6a08581082a13a477e43458bd20d144148825093e12842f980c7007a154c19f864b0242486451d4121818e45b478283ad062e0fb40908c0e868b127c25085f30af217a42fe848100a2031c01e883d067e192c2fb836d068a356c41e85530c9615e451d8a351a8225b446c85830b023a8476f860f0c2202d427484150e2a004418789708bef12842f985790bd217f43be882e8be74f1c24f45e9893e01ec250849f111a003402880c7007a0cfc80e89e319d2240c3c185e880570db40158e008943127c063803d067e40744468777094220bc7f6835500f600342bc8d0d158a154c3258f051476350446c85811aea10cc84a8bf9268a22ba2f4c30d107a154c32585790a720f0472c88c3147628d45e98b03160e038c6a0896d043e08746ba88b50b01127e19f864b005a17a401e868d207a154c42685790da6127a2f4c33f005a192c2bc80bb04aa0034004918f17d5127e88f83c1146a0cac639896d02ee1c1c30786110a2a11f464588c3088b02d40c2815a87fb05741bfcc8b08f90d160638444867f17a42bc833f10620d1219fc33f0af202ec1a2c5e9217e2c3c2bc83fd00790cfe2f48345171222341bf833f093e144219fc88d0fa22ecc62a833f10fd0d162f9803d0af22f7c0288b6921de0d142fb45f38af2014406382550bce00b22f4d0ef14fa15e433f8b0f17ee17cc016887d04aa17a243ec579118600f22f9c579018e17ca33fd3c7023615e4016867f0bca37b42de467f8af22da40288bdf0bee09542f3c00d0bce4db22fbc3c121de29f42bc803d1d1e230c04180350656038c1f083df136241441f791a68be70d1401e45e9906600321fed0ef06890cee253801e830f1c1c0bb847c81ef03dc0f5416589b2004a0a7c50f07ea3fd207bc393121501e60ec80a8803f01e40a781650bd241743b2801f01ee27e44a4833b102d059607b801f16e201e43b2814f07fa2e7443c816507ae4e149c39181129200f4124872324d210c42118187276d05960a7807910f2226407b801f07fa1b4c3b28b9d23ea2524124872324d210c421193b7115a398c4d14079829e351c1fe8b9d00f24e1407b801f171e2dc45a98b630176403c01e4079803e0ff42f68b9d00f205922f6cbc70175059618b85ed14922e3c1fe8b9d1de22e540a785f30da602ec43587b30eee05922f9cd47029d17b65c7801f16e203dc5a98ca31c7a35820a7c5ed029e0ff400f8b17262e2e748c0800d270a3de452788bb146517b62f6877711460ff401e8b9d003e2dc45c3814f162e40a45a085590bda03dc98b8b8f2742328c5248e6d112a2e522f6c3fd003e053c58b9317170e2dc45b18ddf0bda25a20a7c01f16e203dc1fe8777173a46bc5b1814f01721c8c004894908622d04124825524d200f44b484231b76061e45689a30f6631cc610414f87fa1b4c00f930916c62dc407b8b53170e4c5c5ce8b8f01764fac68a904f007a25a44d88ca307ba0f841ef81871342277c23e8611191629cc8a0401f81ee007c2f9814f162e1ddc64f8b870bee17b42eb91bd12d517b61fe8b9d0bda2d8a2fbc3fd0eee327c2f98b17170e00f4648887d01ee007c2f9814f0eee312c2eb89e908e617da2f9c67f003f1ddc8638b170eee327c07b8893003e17cc65448938eee327c5c383fd173a00f44498565205236cc5a048938eee327c5c383fd192200f443ecb6312d231c207bc3fd01ee1df464f8b87217e2c5c7cc8b6326de10c441889691922316a418c77d0ada341400f40f78efa2e7c07b836d07fa42fc58b8b7116c6336c5c393171bbe00244b48255168103de1fe80f7217e2c5c5b88b9d145224145b18b87262e377c4b485ed84aa505400640f78efa3ddc1fe9317170e42fc58b8b710efa2e7c05d8b631bbe18d44b485ed01ed0ff641883fd217e2c5c0598b87018e00f444692770942368c4b48b6322323962418c77d07f916fe106824c87fb4074596877701662d4c2df8b71018e00f42ac91190d9a2e3c9d0875d136a2f8c9a683fd0f661f2c41846cd8166) (ReplayFast.packedGroup 6 0x3b0c02e884d220e231c43a8b0d0bd614642838013039a074c0eb8aef2459146620f88e907e602fa251c03d16f61d7c14f8b7f0d0e10ec062825f00be2d9c40f8a2318e621ac0bb8ec31456311443a86d7008a14641f98788887700f45bd835b16fa0a7c5bf868710fa288c6398f7911b10a7e44886bd10ea4442125c7fd0df21ffa02fc25f007a2dec35c8b7f0d0e017c59b8c671ef1017e14f8039118e0c5c02f803d16f64b541a98b230496230a02fc29f0eae1adc01c88c710ea00f45bd85c70b8223cc251829b16ee04543ac875b16922c8c2a5843f00bd0a7e46e8b7d04be00f45bd86b916fe48c435b8039118e1a1c40e8e73119228941f08e93195e447c31a88ef0b8223cc14f829b16f204543a2816f087523ce18b91cb0d1f1a3c1d548ef8d722dfc46e803d04be231c01c868711923a4c18b86b710ea4b541a9834d06e608ac12582ed048a177c5bb91cb1b0e17349338f4514a62de246ec18511b349ac59b48c791460fa446348c9807a2dec9188e86918f0f5c34386bd1d6a2dfc9359231129e22d243ac87516fe1f6435e487590ea228e0c28b3690eb00f45bd87b30d0e21d4918825f18b121d603488751146225c91948a390ea2dfc3d9868710d62924414ccd511691aa62ae89b68cb301d403985eb246e1c2c27c89c71d460462305cf5523e117be08c80730892168c71a8e4b01920e92266c2f703b214bc00943fd8a2a205a047c29f0532023c00984cd1f0e182a16ec04508ae0fdc3e0865910d90b465248cd510f9097e01e835b16f506f61d183ab079a36620c2c3af061a0dd401e8b7b06b620a45bf88c51d2606c48908f79194e02d42048407230e146c16b88db0726275445a8a250bde33b44a886a9066214fc7d681e703d233fa05ac3af061a25944b1894712a20cc41c28fad05ba06f405a818507f906c61d7830d06b629245238a4f128e33544a888bb1aee0cc440e83851f5a10248b4840704be062c16881b1016a334a414c37511461a1c41448c38eb62dda45ac03d17422dea451c03d16f60d6c40f8a25000e22b45be45ef966e28940038b7d0bde1a1c45688a2916724f418048a3807a2dec1ad8b37061a0ebc5128ced066228bc45d8a2318e625445bf88c51d261a9c20384091f5a062c37d80b520ad20a601e8b7b06b6207c2f7cb37144a288c0038c7316fa3de45bf8b37111200f45bd8a79222622b466381b316ea2d9c4148cb910fe2ddc3e58b7903361c54186835b075e2e849308a25145a28bc4518b5919da26dc72688bb08ae11746bb83310a9e2d2406c8a7311662c342f790ce916707a44718d7d1fde0f64411482980660f5c01e8b7b11122cdc1ad83af174228bc45d840705f620a2456cc1d182200ca451ca2519da00f45bd8d7704360d6c18683af066228bc45d8fdf144601745158be312a22d9c45190830b5e16dc5ee88ad10fe0f5c0198f49070a141c14383ee915b00f45bd87b30fa22ddc64c839b0eae31ec5a448a38dae00f45bd88890f4b2df45d0811f144907161f683170fae372423081d30f49016e01e8b7b161a358c5128c7d0af2086c0e283c11692016c3bc9040818b031452e48938e32124243ec03d103e2dea43bc65306b63cd2433c81f144620e40918fe10ac5086618e821890cb2d8c6598b6090a321848d1483183ae26ca412c08912b91f1e02e9051183e022450787c70eb2115c39e896f040a299c6ec893907ed0e6e3ac8e22831b28944d088470c763f240c642179cbe22143d1839b0aca1e8c3d09103042e02ac22180cf0ba114565138ba689d3210c6ad8bb707822f4c84a833710220c3c308860f0656061428a84e8892b209459f80c716f60eb45c286350cea0ab416488311972443c5c68bfd17261c544149113183a004c92581af16de1564186884b15123ac44b8899f092a2bb4463860e906319d4164803310534e7c6084825a4de367a3d2d1db244a0d4a2c4cf191d92004c0d98db48aab00cc440433390aa16b415f84f503210c8e19186450c8229c4159432394f22d6432982b283ff101c0da840e818b21349198a9711221f2c06241c596b203a401e8b7b06c233b463e83330b060c8c2c2843303fe203c0e243239016214419841ff96b2195463e909319da00f45bd836114f226dc0ff832306221234445433399da29e45ac803d16f603a41b088110aaa155c78783330b1210dc77f88af0ef62c8a2c4cc7d19da00f45bd8b5901d216142c488530e211e0e21d83f5059e28bc45d8a2318e6289465785a709ee1eb43208a790caa0df4485812110ca273c429883b1e0e21344b486351162219c35588910d7a417c3be840905ab0b54207477d83ba4efc08d8834887710ec320865514f2244a21dca7108762d622fbc5db0bed1b4e8d087c921c519fe76682ff07860f7c07b840e8bfb0f149ef45f788da1db46d2817f1b0e46aa2f9c32d067517b62d180d9140d17a625d863f0c1d16866f4855f8636361a284ca2d1c9a288c6398dfe882f31f4406932d0b02160c20b84370b2e1c7438c8b8a86ef20e4437886b26e20cb47d183770c7617b401e4377907221ac1968fa31ef20ddc284803c86ef0cb41bb89d101750dde41c886b1f460f042af87b506ee2c422afc83910d63e8c1e092ff1c611426016911f148222ec51f8e4d107221ac3d983c1024224a4284800b03ce1b94207853305f6)) (q (ReplayFast.packedGroup 6 0x2dec5128caf1e2a188c48c88df1ab6193c3d682b3122618d451788bb14562f8c51183c10e2a0c8c1ad821b06920c3c1888221091a48f486d8b4908a21ce464687b704a207fc23e434986460f0401e8b7b06b6011c4b783e520dd0c8e426803d16f6011c4b48cb285bb0b7434b847c85bb28945118caf18e606e443542d5818a2dda0dec1bd02310b4604787a080bf29e401e8b7b008e2dd40de87130aca017c5be8ef904be0b54168881f144601742a7801d1cca23e43b18bec85a31a4434a82d085ab00f45bd805f16fa097c40f8a25195e06f477c8d5a85a3207c51788bb0ca2193c36d8e0f04ce0fd442982d523d1017e01e8b7b008e1c4c2a781bd16f2017c5bf90d31bae011c5ba8c7300ba39b423585b316ee0f5c07e8eda80bf061459b881524fe083c10683ed00bd05f633c817c837b228c15081bd07d6259a131d1850e4906f600e8185166e2ac477790dd033a182c03a84490e461fac79f83d4836f067400c41a1800e28920a1c1d307e103160628687188e2d9c01e8b7b03422cdc18b825f103e288c02e814301fa38f42d94143818a1a1c6238b67028606dc0d08b3707da0c5c76d8a5a836f00f40238b7d16f6097c40f8a2d1c9a288c02e8a25195e31f45ba8a7916b225a47f8859510ee407c75f8d691a66040c15e88e504cd068601e8b7b008e1e940a1c143111232e20a1c3ed114503763e891a2818b1b1c451406791521ce202fc1bd06a5016e0df81c3203d011e01e8b7b008e15e402f84a304be031402d8b7f11221ab405b8b3716f20ec40338b670fb622d45128a2b144628bc6578be300ba22ec3d685ad1c820c8c49f80dd1cfe10241eb83db11061e0c3e88b770e2a1d6c61f40dd8946031401e804700ce22d45128caf0b5a15e402d8b7f0d5a2cdc7208891016e2de412f8b670f5a0c8c4848635144601743ed805f0dae1df48ea901f036e1e0a033c4a300b62dfc3568b370762224412f803d16f6017c88d8b0d1ac628945178caf1176390431a806707ae00cc204854523a5019e02d8b7f1122017c440405b8946031412f803d0dae2dec06e8b790342169c0a1881d1456288c5f18c7300b62d242fb8b770e2a39e48d88ef11ade0f843f3405b80b62c8c01e8b7b0946097c0a1881d144a32bc1688317144631cc5158be3188a06842d380dd16f2218c062804700ce141c653850f0f760f5c739851715c2124c5bb8045130e2c3202dc03d16f6128c12f8143103a28940238ced0342017c09a8b0d00b60e820a1c1a104be00f45bd814316ee17dc5a4881f0ebe28945918caf0082483c96382d0834303745bc84a3018a011c53c8b67116a28945118caf18e640ec76187ad1161050e25180c504be00f402386d716f629e43ad8b23028606845b34143894600f4023805f16f604d45868d63144a016c67683a0826b157c5e140dd81ba20a451d40dd8a322ddc3c584a3018a097c01e80470af21b5c5bd8a790b5a03741e0911f0ca6064415e81430eb22d2409a912f1959050e15c83c1103a28945158a23145e33b45f18c731176466473c81ff1ade098a06ec03d16f6128c12f851916ee2c8c3ad881d05a20c5c0628a2318e639e451788bb14562f8c6228cbf008e16b436b8a790b820f5c1f0838b0f6636c443580df0bfa169c2a88fe120761b640a183490cfe25e425982dd0872037499a45fd96ce1f9c08b8be90e9d0e2e18b85190f422ac4891824d06a617f45b38115022e0e2a2fec03d16f6128c12f80c5008e1b5c53c81a08b8300f45bd84a304be14645bb875b103a335453c886885a328bc45d8a2318e6128c06280470b5a097c2bc8b371d260ec416845198f921d8c44e81fb0da6152461144a391ba2df21c0c54b0bb607ca168c409080e215415d83230df5011e02f825f008e2dfc0c28b3711224ed2023c863008e23149359232853f38043b489f8808f0b445ac803d16f60e045918185166e49ac5be829f1692017c36b8a7909462c34640836b16ce22d47618a2b19aa31141d983d707be3d2c5bb87592366115c1fa80470f11128e1c08b23007a2dec0c28b3724d62df41e0829f16921b5c53c881f196628945158a2f094613dc6768c4511760f7c1f081e51116140432b83f50f5a383c15e89c90a1e2de419b897b113a04945bb85118eb23c5a0f2c3c100c207948da8f0f1cfe0c3c49f891704410e0601e8b7b053e2d243af86d714f2061440e8b37144a28ac5178cd524d632bc65f88bb16fa447c1d984f707be0f841c085010cae087c70782ff139a2b0448681ea87030f0401e8b7b0ebe207451788bb14562f8c5128ced14f217f40c98def066e0e044078311043609448038b7711521cf2251ca2f1f1a37cc27b850088771e044e5429f9cca2d620e8c54b112214420e6c0ef06e5050e12f803d16f62d9c53c87db0b5a219a02fc1cd053e2dfc02f9107118e21d434388b5144631cc7bc8b37062e050c127910b0ef2092a0a1cb23039a10ec062825f007a2dec14f8b7f00be2d9c36b8a790342050c5ac41cd8876031412f803d16f60a7c5bf805f16ce1a1c53c8b49103e28945158a2319da2f8c639805d1d8605dc77683c1039a2ddc47c875908ae34b4406855d0e7a07448ba8a66839b2d2443a81cd0946471459141cd853e2dfc343803d16f610ec062825f00be2d9c40f8a2318e629e436b81a116b23de459b831702ee) (ReplayFast.packedGroup 6 0x1c540168b0f169629f44218ded12062c941e08df113ca077c23a894713de494c06f8066817300b401e868d0c761ddc02b802b1086002c05c836d1952356c1e08a351c6231cc6f183ff06ed02e6015802d007a1a3431d800b0eee46bc42189031c720dda02bc32d0057002c3b28e6713f21bca005c25506ea129c03d802d0202002c00f812116ba1b0c538803d065a25a405c8b5a80170954005802b0f92466c3b590d90e960c2402b410199f6129c00f807b005a00ac0908b1f14e2095401e8969121e0d5c88f8a3518e625b47d584e88017002c03dc3ed105a01ea005c02b094e007c12a800b02021774618832c820300b400f8121007a25a4487802d0242040416a920907820caa080c12116b620f42de8e291611002e1ba8255007a00ac253801f17ba00b409086c30016054c5ab8b5f04aa00f4253801f0c8e00ac0908b1f14e22264800940d168a2c24022835d0202412426381b50c31040612a803d003e191c0158121163e29c4080861882a704845ab802d16be2c7c538883d11324004a068b4516120d8c6f8911f147628d46518c7312da048c77685b309d20874470400b803e048401686c317ba2d7c58f8a71007a25a45ad883d223e0f041ab8a35065631cc4b687bb0016184430784e9030e054c2608343843a12ca19cc0d106a50c8e5c0939116b900ae253802a85bb2b540c340b9907a0f046ad832b1c6228d43df81e718e6002c1ff886e8057007c0908255007a20f41b6831710320f047df896916b6215451d8ca30172012c1f6802b069a3e2c5ab40b9803e04847df8255121e218c00f812107821dfc12a803d107a0db44b48b5b065638c405c87b303d2482458487232172100216ac7711fc5097e0f183e1081109460128027066d06160068b3e809700b45cd4047898212ec476403d809606f4536803d16f6061459b82510542011c5be88b5144a33b41ad880b04be0eb493d832f1ca20f9410d87250e56140c86a8e1710b1097e02581bd14da061459b82510532011c5be88b5144a31f4404885b10be18d433a8b5908b2160450d84310ef61c8a128c04716fa012c0de8a6d116a2894676803d16f60d6c40587a70f4614a4273872b0e46086c19783ad266d06f60c28b37008e2df40de804707b62df2082c2b31335011e025884f009621349198a5d064627dc191803d16f6011c5ba825f0096207c512810505ba2d241e0880b19da0cc45168e4d144601745158be3109a48cc52e88391f6629cc12882d518050c8e025884d24661f2c54b42dd809621349198a5d07da012c082884d24662a5c16e8b670366391a16ec04b152e00f45bd804716ea097c40f8a2509020f045ff82bd101633b41988a2d1c9a288c02e884d2466202472386870dc216bc2788338820b012c54b912314b902fe1ad8cb3103e19443278a2319aa1eb463983b305663c441ef82dc8097061459b804b16fa0e24191408b8f4639943d0905b25d5021631583110d51017e39380be809700f45bd804716ea021445a8a2318e63c4402f8b771cf2453420f8c5308fa26541fa88bf145a337c5158be3144a27fc1ad8185166e218c0458f4f020a21b41eb831706862de438a8405161a07a4206800f151e1d645a4804b1cca44bc096400f8466080c00784c2881b093c3ad837321362a3a202c03d16f6043c92a8353164608ac3ad8a8e86870c5c40b856f1b0e2a2c5588dbd1d461fac6a44105808e021404588631e9e017c5bb8185166e1ecc3da8b790f460a84704408b80be2ddc45a8a2318e6061459b808510de21ac77883d70f662de418b8ccd0f461e8404783a524f613ec793877b0115017e45a8a2318e6061459b808510c6011c1a183d7062e04147a7886b0f664714700805f0aee0d7c8034401a1aa1e82082c343030a2cdc18b83d7020a2c340878edb1b510a161ef8f110dc6408c20083f5050a0992082c5a7010a0d0c1ef803d16f6011c5ba88b5144631cc7888a2d1c9a337c5128ced06b629e40f48cf108fa107c47484051ca60fc475f8104880b061459b838916b10ff61df8d8524a604121f8ce530b2604141de92528687011c5ba8085116a288c6398f11145e22ec5168cdf030a2cdc685886f10da329c5b386870f6605245868389008e2dd401e8b7b14f20fc45ac4149821e05046c38edb258e369a0a0c10f062e2ba42e88473258e3f441a98edb02820d0c0a4902e87e30d6c47b811b03d2394c7a4840d01fa0ef416b84b10a6a07e46c3438980be3802157c3dd0df6101464582b3055e0e2202dc1e300b6102202fc05f02310f9603a8675023211241a4c85f075a1c7a042c08516fa2dfc1a4878b07b7011c0c28b37111216241f693b5038a21fa1c5c85f0f460a6433a434996f202145be8185166e2dfc0dec7cb111227aa042c08503790b5601e8b7b0eb21cbc240835b14f21a1c0d98b6711f23bb422b880d1022157439e832f22ea0af4476425185aa2dfa0dec32316f206f41e0803d16f6061459b835b116a289467683fc818b0c442484085916a2dfc0628b77064600f45bd80850eb239945a44085808e2dd401e8b7b144a32bc6ad864f14f23c543d683471282188c46f891312b20c8c1e08b7f018a2ddc51788bb145a393466f8a2b17c633b42bc835b030a09441978337062203b40f48f491cfe48f41f38085038606fc14e882284a329e40238b75007a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d8c0749292820b031c1f6809b11e60a441ea800b018627ac06383ed013623cc176806b06aa0a4407e8c030d0e2e6403981a70356138408e8107021e04f40b78104823b002c07e86871732031c58b85c3023a2e1c53d8de7022a171c7c88968823b002c3438b990dea1ae42d5810596e2417c5b140c380da0fb418b80c3020a04748a3897c823b031c6cc8071033a3b3c54a410587da0c5c1a987d71b25030e03683ed062e031c06180ff874606dc1d540c380da0bc405dc7d7002501b61f680c70132025c03681d711e6300c3fa81011f350296005837280db0fb418b835300da300c8ed81d3244901b6005831707da0d341aa835304562e645ca87b300da082c11d8edb165a2e3c3ad92e7266101b63e88317003a050c1f6834d06a6025c126918506d609bc036872d08462b3201dc03b1df2031c9a0403b814a48cc3e5803a816f0b443d140b3869a0d4c126827504e61ffa01dc0a5007648cc60180a50f461e8429384e70e561c8c3bd8a1a815b000c50840a5818e235c05280ad024e0a843d180a5018e235c0568127063e05cc0b680b31d46189c8a5918d00ee004c6358ab8814b02b406388d7063e02dc05d83a50752260414c86031816036c06180a481b7180c0ec81d50c6644dc06b40c3818e235c18f80bb1302180c0618c0a8177031c46b80b71562031c46b831f01762e945f28175002607640eb88b6817702ec061c839018502ee05b80c711ae0c7c0ba80bb0c06036c06b8aef07220fac0b240db818e235c05b80bb02ea00fc00980a517c902ee5eb90dd09b20fe205bc0c711ae0c7c05b84d90f3e132a05bc0c711ae02dc3198ea30c0502de06388d7063e304c81f891b15a2496c2668f47074902ce31087a1018e235c05b81270c4205cc9a480c711ae02dc093862102da14b405940b78c42031c75188d6814b02b406388d7014a049c3108bd6814b031c46b8ab10016031c46b80ad063e18d45cc8603016e136431986870d622e1c6f38b17041203bc05240b7818e05e446b40ad818e235c05b80bb003a031c46b8a99015a07640eb8317116d02b654c80c711ae2ebc0568dc88177136c05d8a99277a384a05dc0c711ae02de0b9816d0ae6136c60993bd00ee132400940b3943e140c6098076814b002c5b18b9901b2202464b800b06b62e62036c00b17322c5c1b38b71151a031c0de855900da2e1c8669119103e379c5118a2d145e18f431c805d1c9a22ec8a985b31d8e46fc37380ff089a02945c78d6108b6041429d8d7d13320fd4246871904620a0c18788d4814b1f443b7406d8016031c0de886317322c5c1b386d70d5a2244052806d016e2e3c5ca80b30f0e152c06d80bb10061f5c0c140db9122471a05dc0bb0c4a469401940bb962e0d9c05b8b95018e3be40de8863141202ce5b885590e2a2d4c60a8759104228ac5118be300ba0e6c17091530f8d01b63e88e9a80a3002c5c28b1517320d6467b4031968232cc0c2402d9362358200fcee70079003642283dd1f71002e006802d00162ecc253801f01b6031c0de863b06de0ba408e400d805a002c446876b24ee3f9c80e82c28017002c0068031001206ec016c4a7017601b40598031005a007c6f685d700a2002c2f340b38062054c036c0bb24ee223403685d7016501b644680bb24ee278c3c2806d0167036c7be80b28177129c00f80db0062002c0068819017625a401e8cc9009630b4253801f01b600c405d89690016003440c803d1992012c090811d111a17848fa806c8243002c00684a7003e001c4d880bb024230b42f285f917ba3d5c9e441b5818e06f208ec0310242002c0068e41147e393406d8b0903d2014437140db806206d4005800d094e007c0908b5b01b6002493b82e900d9036e01884a7003e04845ad805104aa29240f09277036a047408d80db05871dac36641e18016078400642558062129c00f800b001a04740da8b2506c6251c62f41e19ef200b20dac1b50062129c00f8121154a2d6a0dac031001600342538785003e01441b6882f111a00b40afc5231ef10476253811c82a7002c6d7411d80622c3c00f812116b617c4005800d023a223424f411d806204847be8b5a81b700c40598b6917022d2c22b80c7037a1564018800b001a129c446801f02be001c3ef40b3818e06f4018800b001a02cc4e98b1103d2129c00f863b1b1902ce0598b0b03d2031c018800b001a129c446801f17e2057c6c640b38016003406381bd10961a240598457094e09fc00f40b38d12002c006884b160e129c1d781e9254e007a036c00b094e007c09080b316ba175c616802d1e8600c4005800d00da4cbc00389628167129c00f80b3001600342eb8c2d00620022059c1210b4e00c4005800d16b62c7c05d8b451e0e1d747208a3b147e2904478898b1c9a22ec2de8b0906c6011491c81e1070500c67df833b0242351c2f9803110f22c22018c33b0242351c005800d163e02cc016803112c6336c5a283dd07620d5c20382fd0812291c4d8830d0be629c441f91b918662d5c6538755113e107c10e80db023a113c2484101841e0b0a05cc69b051501ee4f38b2080174604005406792fa3664038819d0af9015e0d583d4801701ec005402b84261a3c10a400b86762134005889500ae00b4015803d00161ddc8d78f9901723e8c5c18b4b1702019c2eb805116d2322477840679702) (ReplayFast.packedGroup 6 0x2c0838b8517322d84325802b009600ec06386870d1a00f406d87b31b62285c8a2811d87ae0f0471240db801600ec0158b8517322d8408380c700961a3401e8687023a28ec51a8d4118ba036c0058b99167e0ec4015804b07ba2e14346803d0ada1a1c01d8009263216540a88b150c662a6418d889d022a168439040db95622e9408f80db026e015c54c831f0749036e5d2811f026e015c54c831f01b5047e5d7812681b732f48ac8a9901b6004a08ec00b170a00ac025868d007a1a1c5cc8b610c9639042ba8184818f002c5b0864b0056012c3c5903d030a0474788886b10de05dc1eb8317023e0224082847d1276283c3e180c700ca0a3c1e0800b0c962a2442a8e31147628d451f81e91a82393458a82ab24aa1604595839d0ba9031e005903d030a0c5c43783d702ee3c440638a8904ce0f0c42a8e31147628fc0f483ff1256393458a86e1021e49540a7835316561d741158284823f387c811411d80162d8432580c715121e2c5238a4d195e393442a86e1078613c40c8410780162e145cc8b610056012c01d8b6f12220f0407f41059e2205dc1fa40ff8aa2192c42a8e31147628d40f481e31a82328c63981230b0616cc84180cd82ee0fba063c3c50187079c718408f88b6023c36c40c18166248a05dcb81171e18ec8bb40b3995e031c0de83c11882047c59c406b8016031c5cc8b3f182e01ac1fd8e40811f0b843e2406d8f0e01342fa90fc80cf068440e402b840200ac1f6802b17a21f2c55887a1011e019c391872b0ef60a9a033c02b0f961e8406384e70a4e300a015c7cb0f422f44063802b0ef21c942b5872280571f2c3d08bd120b603343ab87cb0f4201b4033905b005612e45e892eb111202cc01d80c7037a206c5128a23195e268402e80bb0c1e15649e78b708177031c0de8bf10ab24e8431d8b811ac22d2a059c281018e06f488c881b144a32bc4a880b30c7618246318b388167465c7208f5880db1f2c036888507da1f2c03688851c1a1e845e888a70e4a1cac8038779042e4352036c7cb0f422f4406381b30d964c34273806d0ef21c8a036d05b0ffe1dec518402b80161f2c3d080c7170a00ac58a806d03ee22240f4803b1732305c05980bb0ffe1dec59583630782362c8998e308177002c3e581f711122e6401d8bd105ca06cc44283d707820d646c540b3818e13e428e87f3018101b63e587a1018e01b427c851d20b613743bc87f080db002c54487cb0f4212e4063878b00da00ec5cc806b0166305c4df899f1cca350451f80ff16c100ae0058a890f961e8425c8bd1018e1e2c0158e6513562d8405d80c300da00ec5cc806b137e267c6a08a3f01ff0ccc97440c38f961e840158779018e030a05dc779018e02ec061c4f90a3a03063f884dc8177178c3ff82e505820c2402684b5096e11a4273402b8f961e8482d806d005602ce0058b510972031c0de8b6f122215640338b8d1ac2298c035406d97a21f2c44492ea80d7002c06381bd16de1564488803b1732305c307406783f61d8c095402b80161f2c06381bd16a22e14705888900762e6460b802b110a300c6408b3f16c20ec442a8553147635042c084311aa500ae0058e0b11122e6401d886315121a1c0d9891f059e2cac1e088551c620d5c0158a3b03ce078c4b189dd128e3ecc370853707ea0e4c133895b1f9e0f9c766402b8016031c01d8caf000e06143568c1710a9006e1f6831700560d4c00d8215152a303c1768101102e1cac21380d480370c5c1f6802b06a6006c10982ed073225f200dc31707da0eac01583530036031c033806d016601ac0d9801d1db6083407f91850e5a026436485d10b96126423c40b380560c5c2798da880db1ab418b83ed06a601b403582f514f6300a036c31707da0eac1a980c7041a03fc0e9826280d709343e881fb0ec6300c29591db24b9019e005819d0d5a05441d6831707da0d341a980c700760eec121827506d608ec137872d07aa10c4033806b023210ec30084a080d7031c0de88631d1e0a8c42a8a3b146a35044b685811eae1842033c1b31b0e172c60185d109321f5c698402b87da0c5c063802b0d1e0e8a015c0c7062e0fb4015806705e2300c356920114f5019e4be82a500e23662015c3ed062e031c033829b0055019e97c80fe80570a04356801b00ce300c0158117017500ae00d806718060c5c06383ed005601ac1aa81f901fa00ec036881f144a288c65789ff00ba03045f880b281831ecc07e80c7037a3d4c8c98b830166181c3ce87150fa22e02059c855075a303c3eb81cf002501b600580c7037a2a245c98b6f182e24445c285591ea626c465189a10c22183c3d68793136e3744060804680cf002c18b80c707da00ac035835501fa06f401d86870366019c5b78c171ab628ec6518f5280cf031c0de803b103e288c02e8f5317e232ca00dc00b07da0c5c06381bd173201b40618c03003603fc14d82130d7a06cc1a98b8716e203f41b8919280370fb418b806706a61b4418b83ed00ce0d4c03680c701660bb41d1819d0036035470040b3862e0fb403380c3180601b4009852b0a4207ec059406787da0c5c0638067001603f40618c030d0e01b45cc83ed062e031c04d88f305da0a440358355020a324c5108d9900e6067c270810716e2478482f813d02de2d8a083c00b1732031c0de86b90b8e043c5c38f91162e)) (q (ReplayFast.packedGroup 6 0x38040c24321824e0eaa132c4d1086a012c066830b101606840b285f10a760ab415c82bd056a099419089a318e617a443743219022160421888bd1022160c06d91b1149e22ec19082ba84cb012c408880f0616202c0b283d707be0f847e89255021e0d540db83530456339c1878311200e036c13a841b1346249c2c0833d04c9106e6398c1f13fa453466b879d0836010a2f8c8110616068427884f50b0231f44ee86e10bd31a3400f45e7850249ec1d1453b8a76058602588110342060c186831102c224c45248d41268914ee02581a103060f741ef83e106220c3c408880f10161ec44988a05268a24cc246874507ea268c14584bd13fa1e72268c43500960334408880b034205940c1884d0f5a1eac325853b06ea0c3c1888405147628d451f8d4118e639349a28f1102c2408c1ef84d08a77054c02582170f663fcc13a4435834210d4285c84d1022203c7b284ff8036061221ac0cd020b09a40a140cd823613fc0a1825502562044185880b03420c340c28105133228140e2804b06f61ec406684351492293c6a08ca3117616bc285853b090629942c286df0642383a21ac12b1e22342c435817707ae1ecc13a814f238a1d8c803848107f20d7a066c311061a06140e2804b019a0954095880b034236e43708c2f0c6a217c93d84351946292443582751c021d8c22c8e5107f110d6188830f1022060c2d785b30206239c2598eed08b604f441580da819b04ac408880b13be276c6518c730246269c066437b89e213dc27a8a3723ad0416186818504aa04ac0d091df06220c3c0a18811101605940c1848d06f60ef415c81050096071644488ad038a27aa082c10512c210d41f081e3081510d647281030e8a3eec399410598e6048c082437b86220c3c12a812b0342060c2f381b5009624c427884f7086a0dec8eb45e79022202c31b80470c1e26fc6a08ca31f8e160227fc2550256202c0d0884d061a06141e080ff0036012a066c811101604ac12a80cd0b65133e0cf81510c6a068400d84ff0096425c13a84ce8bc710ec72585a30886480c09345d78f3a12e416145c792da295a267c81110161a34710886a832f133c40b41619082060c8d88ea51e22329c43785c70bc6036c3de85970d1a099c64585930bae03ac1df8161032e258a2f1c8411d4a1ef42f145e5899201da2f1cf11194e11f21bfc097020201f2011c3e107be3964011868d0d2e0dfc0b0402381d20d640f483e107be39646b28a390d2e26b401183bf119917860d085dd8d1a154c61b45d79082060c4368ca70b8e1ecc3de859704ce165476045c790823c443a2886c8283113c0a085c38b7a1f5486c45c1850e0a2402145bd898e124c00940218aa618dc0108ddc82f7074c0bd45ab887638022cbc1e703c6158a2cac357238a06da139c85b04e6367a2c4c84713421624260860e8b1326844db908706261dca19fc0330fca311c19f40a3814615f6068834e8aef2dc40a18bef16c515d62268da68ae707a41f74269911209a445642d38e2a0b4c97645718e2a1edc615456f8e461cac3c08a1a831b15643d5818c8adb154c886916c815302a4428456b861a2a1a2b4c1f1094e1c2a2b3c4a310b1157e01c813484ff1a2413f4521a2361b7228ec19b273914663e68a82816f2ac405b4373908e0dca282c6050da913fe302868089e7181434144ef8c0a19f200cc605003113b6302857689c7181427144e18c0a138226ec60509b905ee302817a807b18c401e44e98c5a00f2093c127007905ae0b5803c89ab135401e44e78cc600f226dc66700791366335803c82cf059c01e44d38c3600f20b6c16d007905ce0b9803c899f187c01e44cd8cca00f2265c4cf00791326334803c898f1b1401e44bb8d6a00f225bc6b1007912c6357803c894f198401e44a38cbe00f2250c65d0079127e32d803c892b136401e44938d8200f223bc4db0079118e269803c88b3180c01e444f8ada00f221dc567007910e6426803b1e291036426803b10a91016426803b1ab5100642188a487f70944445427f907a09fa05fc83b017d0d161d78344830f210c0c343f9803a2fb21f3c84111950f960cd93a2806300ec01843db8c76332216ec84305b90ac642182b084c700ec13143c386b246e21ccc42308ed0e4601d939a87131dec282437789da3bf21b9c5530bd10096012859686e303e4231436f81f2332a053c0a70959000600088e086db210c3834027804e22ba014c8431b110046014801086cf00e48db435d8aca271219dc31723950cce3b38c56865b1f4c39d43298ece1f8218ec5691b350c6e3c384ee8273159409c417d863a05f2177c4ff03410ba61ad804a85ab108c35f4079a4aa01e414242d19c0a4e8a161c62900790b06317803c854f18cc01e42a1821e0c6c6c38bc312be00e411f8837050a0bbc17b80f908521ea2142c10f05070dac1a7400b8016103213ac00b2101073600581cc84e7002c24a42638016219212ac00b122108c60058a0c8087002c02140558016015210bc00b142d085600588348403002c39b41f7801641ca0f0c00b065107560059318839f002c9b341bd801615c20ddc00b0f3506de0058b2a8343002c5c2418380162a220b2c00b1725054e005889a8287002c5cc413d80162d4209bc00b0c0104ae0058b6e8243002c2ff411f80162d82083c00b1629036e0058b8c818f) (ReplayFast.packedGroup 6 0x32720bec3c11c4a0f5c5ec415d8ef620146f587fd05ee0bc41d3816d1a9e0e2205cc44f0e2a210405c877b193a04b434385bd1de20c1452389ff0266057426c84c910ae01dc11382910b39057642f803d24f612e43f884f90f3a0c7c3ff828105ee0eaa099c4d31d32049a096c77b193a04b40b681270fe21c8c1c48503058504b63bd84e9054e136426487f109be4fbc20c807680c7061400c800d01860394127816501b61c5413a8863023e21040d0818322420f745248a47149e3dd44b88951117604b442683af0aae0e141c38287056a0a242d88491127a281447e83010f62102c03181e302b904b60a1864b042d03960b280db0bc2047a061c0db001a047c0b28019034200140c280a30bba011a05cc85910b6132493d40a382560954746402385b602e2006c1650032008c00680a301b609d40d080e5149a39345238951149227bc38a8107028606ec0618185062e399409e812d10be49ec224817d025610d422b81630a9e335c0db813304560a0a0bec5651f1104b60be88b88187050c42083dd018619d41d78005070a123c11382810b3a1dec52a40c387ba050c42081a10306217c1d68387070a399414382b5027a030c27885371262062446740c39cb6360427b89308147008c0a18e670ec61c8c2218292801b06840f4802302860594420801903060d640068185025a383c0518f4907ae030c18b81611492291c06d8275128e27fc38a80cd1af224c2066c4e50bce404a051c023028600340c28165014606840f4884103060efc1f684f1019a13342a7868d1a0609d43b191ea825b00340c2896118e6030e0d0816502c2030c06d400d82ca008c0a18359034207a442080191fba0f741d7800d12c625846ce812b12a231cc06d8565070a425c3b187910e46312c438844309be08c2051c01900460d6427b81a103d2050c0c183bf014624c415e8cf31c1d028e1ac8635034207a408d8165108206040c4863d0876217c051927b0892425c2d180db1c9638d483e91fb019236741eb83ab12fa0bb496a81bc814706147ee83dd12c625440ea4023803206840b281830f5a1eac011863510a618ec328834111be2464051843b025a036487585a2825b0d640d0833119da258c84e841a814710ec2bc81651082068408380a301b61c540728a49148e251c4b88007030a4cfc19a833104360d5c18b8ba3044207e407781270411028e0838e6510c621340a990970ec6401c391937b08860b1c4f8807704da03cc52887ec804705943d587ad0af200640d0818300460f042028a3b146a251c63980a3036e1dec07280db212e401c1c487230436088c0c08443066a02c4857834081cb06ec77840a3880a28d4639884106ae2f4c0dd821b1de2401c06d402382ca1eac3d6884100320684010c1e903060f041ac8e311b1633d434c869707be03942b140198046028c0db80210096068400c810703d22044407880b02ca060c004830f0622061406681970c6a0afc06d83ed025a1a1c34690d30bc613a21f6c3ad0782217c0a142bf81460084004818502c2008a096c3630f6a3bc46ce81df1492291c52783df11e2251c4ff88bb1c1e103c09680e50682099c248893307ea0a2c25e879c825b04b412e8336832f05940d0880b1022006408381e90042012c01180a3001206140668311061e06dc0c18197057e058406d83ed077f0ef41df893087db0d8c0f48d9d03be0f7c1f689db12c21b8c707867b137a1ec21f6cc73183e053c3ae88a915c10afe1b181e903060f046f884051b1628ec51a8a4107c223c463988bb0a1e053c20788a108f9065e0048185020e06840f4804b0342058413a8d0321a638020b0ce6709a1033627284f109ee13ac3d5814324f6217c266868d0dca42f430740238032041c05181b706c600840d081e902ca047c00480e9019a008c27884f709ea2962066c2bd057e347470740238096068489483111022060c498864d00460582051c0210096006408381a101460334894811e820b16a48d840cd814614ec010884d049e012c0d08019020e07a4408830b02ca0f04187831106b232841118227019a0f5403b909701b636741eb83a50bde133c0cb40cd82321eac3d681a1020e07a40c1818112260d1c2468941082239fc078809112ca035c65180fd022a04ac12a85b28147008400c8143014614ec025877b0e4a041c1ac877b034205941118227023219d442f927b0892425c2f680db128631cc061cee10b55028e0a180210096068400c810703d220440c1811f061a0d6407481851942086c11380a310be0eb493d833709ca252c6768c8512c64d147078930814718d472c868d00d713642f24047889e3802010c021034217c408f850b020900860da8019020e068412a8047023e03a401040478342202c0838255008e0c2c29d8817023249fc00e820d044602940514047836a07a40a1863b1c620ec427f4019901606840b28183019a047c2f481b50be2095400c814300361eb431d818500d60c5418983b10186011a00cc30b0a7606d41f68817023249fc0be820d041e217c1a983ab079a042c00c45f18aca0c3420d45e9819a047c18585f11cbe17a22f8c0cd1cca047a2f4c12b02360684066811f009606ec4088165027a10d406d84d10a770c340c244d18ec627e470044359c8639b2132cd8715d1033618581a1019a099431b801e8837))) (q (q (ReplayFast.packedGroup 6 0x2004402886105ea036c38a815106160d4c1a5810f0ef60292104cebb009605940a1823101b609d47788217148e38fc17892ea815f034c00680af041229fc35e4209801a034c3438209025618d4025805104830594423811f0482050a104c635041102be00680d30dda1bbc3438635015e08260da84a3039a091402540af82ca036c38a811f025600b4025850504ea39dc3fd8757015e1de409e402d82ca1c5408f85510d0e00340c187e300361af40a181850fb21eb43d583690b1200b409e40d3801a034c104804a829b01d403884f281a705340698051028600ec095811f0c6a00340b28241039a447c0b2803b0286090412286a50d4e218c2a88a3b146a35041308185042e1e34985426183060c5c0fb90f902e6004c167824787ea0ed448942458286218c81e8185062e07dc87c817300260a44181833b075a08043d993d904e909062a88180833f05dc1f340698d3a01a20c0c69d078201a688f91dd0b8e28d2028c11f0256154431a800d02ca060c42687e3112e128c33980690096211c15681850d3a0f741d7830d00a205441b987951386255c1c24151908e25c44df86110c1e05443c7908907ae0f741cf818481a7053400680d30302067c3b185f7117a350c2a6419f8026045c33988970fc61fa41b4819f10021bf46b581d58b9e10ac23c419f8592216a0c0c00d0fc6012c44b8069030a0f7433982ad023e128c2a98165108e213431a8097059e0c0c11880db04ea1c540c086fd0bb6177ca1c8805027a041c43987570ef61a8435181b70006282c3d884f109ea15842c041818fc6025c11880db059e012c33984a3112e18d40c08bc3021e20546c3819f0b9e4fc416a8eba8303225c034818507ba0ab408f8553109a060c0f9854b027a50e443986a10d46000c50587b109d613d480a8581062a0c4c4d488a90842010a069c14d023e18d40068165028607540e68181002608c416780d301b6012c13a8217062e07dc0cf810f020e060c4fd847483c74244052419f86a6091417a82e71b0e172c37f86fd100106060068635022e060410480db028605940258275042e0c5c0fb835304560f048bd8a3b13de4cc466b8757089a1b242e84181822e06bc0a6800d028618d40b2818303c606040f6819f1226076c1eb81f7067e061402583b10e8a38920f1c76303aa073486084f283ab18d436b807500e235342798bc3020e075408b8d6b0ba21bfc37e85db03c61d8c23988050a9a0b1c39641e3836a012c73b827525d6200410b82c9062e01f20eac1b50096050c2d3811f02ca004c167823101b609d438a8217062e07dc14883a3075a0b2c1958e2522f60f8451d80e906b21f9c6a0894713de0cc440885170e720cf42c3414d8c6a003424f866f0ce219b473281e3190235342e981d51ad60534118c76312d5053623c8d310299034e01980d283c739940b281e30256050c423820900961a74435809f813e291a104c8910aa9078e3d981e504ea012c01981e283cb22f49ab81fa83c7224444141d58cda19c43378d4d0fed073625084a700ed057625a852d21f905560b8813c826310a485840518aa624c4321815500a2254c4df838d0f2e184a028c5531eea25c438e87950f261dcc4aa4021886222f200cc0f9039a4e22006c1650042036c38a800d009606d44238019034202e406e81430c7601440958559249d0146006804b017203740a181650f561eb400c8021036a068406e81430c7605944238183003606147208a3b147e29044a38e4d117604c4127877b1a36327407c8115077606cc640810700a207a41ac81e507b2363425286e8826306840a1863b030a390451d88f1076206dc1ab8bd30436436c5d1813d01f203940838051014a351414e40e59c2a4d8464040dd911209ca05cc1650042036c38a800d009606d442380190172050c13481a1023e18dc2a980db025609540f090150262277c6fa8db908ae11741bb40b9803200340258021036a047c0b280db0e2a211c1e0856c804300340258763200e03743e8872303f6028c28f8020814726e43ff826d19cd00fe01f83528043125c7e9400d80421d8c0b28019001a028c0db815d030a02e408f80e50a9e154c0a090fe832f0a9c27484fd109105f618f80131a96098419041418b86350a072c763036e02e40d080e50d0e1a346a1844f21fd03960db80b9023e21040d0817d1346250c0728a49148e25c44d08793028213dc326819682831d8c0a0811e81cb05f44a189a30ec606dc08f884110d61ecc3c6878f1fae3e944b980e5133e4d140cb81419aca183c0a081068173047c42081a1030604ac12a855106f605f44d189db12864d140cb8dbb0172091c370906110d605dc0a784830f1a37d20cbc1830c962bc4498417d908231cc4b7878d10d50576051800481cb13947f440c39b52205c6d285c51db502e60d081830256095448a40a3801a00843b4811f034247144308c9d0e46090c907842301f200fc1b88353020e0f5c76890390309018e3b487d504820c143a987ff05aa1c8a010c00d023e218c00c81a102ca060c06d82750186039403180a30172050c0a987ad0f56192c3bd8021059e0c14402815d0a660eb4195917b0d2e28fc2cb8e4e8043068408f886304ea059406d80a301ca02e40a181890ef6192c0a988411bd60c1c152817d075a38941eb831724aa008408341898ef6) (ReplayFast.packedGroup 6 0x4e0423a41cb902a04045f3872b0416084c1a9810b102a072c1a9870b022e1634090411d8286014402588150e4a0404141818506fe0b2c08e406980a201a402541c7912e050c028804b038e0fa40e8c2830309071e44b814300a2012c42080db0e2a060c09d813d05060614069812b08ae07443ab81c70e71074644b88150e4a07441788237067507463918427112e07442a487f90896046414d82f883a31c9440a87ff13720c1417282370d6504ee40a854b0ef21c8c21381d10ffe0b941738353069603440f185f5021e04ec87e41d1902a0bc417a8353069603440f185f5021e04ec0ae403f806e0034028804b04ea036c021816510b2050c3d687ab007e01140a8813d0a961de477b836882a3210438a818305060614069812b02a2071e5f189ef149630848d9843b020a047a0a8c81518f2058c3ab81b70e4a1c8c2868223084e0ce2069c8151b0e0a6c9e88a93021e078a022c051009621041eb83e9008900fe02888590286012c13a81651082004c3f48369027a00fc034c3d703ee01164368523030900fe02888590286012c13a881501b6059401f87570ef606dc022822b0b7e0934547872b042627b45f18caf149644840c2807d07560eb40e3817322da1c342c6811e808b072c1a9870f022e042c299812b020e0114146403f902a37ac3928723058e0c24213826d044600fa028c8911432444c0198d10806f00340b280510076050c803803700ea08941e080d30a9e046422c8d87117a047c09584270c8201a422581d10095034e06982931179034e02890070ec600341438097028607ec3e8804b0422047c069803902a212ea069c00d008601443b19007050e00dc113814301a6025c0808099117a3aac108811f036e0d5c10d833b05863cdc0c24037a00e00343b1828701a6010c45e81e51cca425c4fc8077052607b46d2803683cb00343b19007050e07943e888bd0512012c04c8043053a2054152874903960afc9ab8e5109320904496870a857f1aec2dd870a854b047c028876302861d446d286c902a2116214ec763200e22f4149920f19ce1d42149c42320650a2600690070ec60a1c06980430a9201dc0f6828904863374111803705230b5445e4289801a1d8c80382870a9201dc0f681e50fde152c02188bd05120fe411440379a3600da144c099022e1aec70d85d107321c320f2c763050e025c04c91c506121ff43ff854b0a921c1445e81e51c3635aa143c861238a436400985451c221ffa141c00708fd05460a8812a81a7034c803424188460b543a4844b06a6126441842098ec647140fd910b05aa1ffa069c051001a0b2c0698209015e22f2104c0510596025c080811c82a31904120411d81320f441ea83170239034e04f85f704621aec06988bc823b07dc77440d3822e3d142258e1b196d02be3b18861238a07ec86c84af26ae11c494e409f8ec6399468d839680a3010c5e6800c8087003404f8545023a003402184a30cde047c2a98673112e0594057804b1082027c2a285070c6a036c13a871500a2034c34e86a30256091409e926b030a0f740a883ad059220141868f670eae25c44f689530e723eb41c2845102b217020a8c00d20ea010a069c715055a060c069926b0309034e2a9884107ba21cc52389a106e61622028c00d008619bc04f86b700a1010e057804b001a027c2a2811d01b609d402186f10dd612dc35b815101a5047604d87d30ec647143ff89b90611010e057804b013e026c04c800d02ca036c13a811d0dfe1c0c0a88043093e19c433680d31a9a389c1b3404382ca027c05780db009609d438a81430f561eb442085070c6a060c08f810500860822139c1f9040a361c7818cd6848f1a749dd42098306059404f8507015e012c0a187ad0f56036c08f81051a8218d413a800d0dae050c02581830782080471283df07c2091c3f3415182ca036c38a80af009609d40a187ab0f5a003404f85450a0e18d436b81831cca1de408f8217020a0c5c6a081510782080471283d707c22be410483df0fce0de46b3810684132104283809b030606dc6f8910b0fce0fd43ff8551122614b40758d710959054631a811f0096210428380438aa625c40a1804b17d621041e0911f06220c3c1008e25147a1a8c1ef8a030046010c260879c823b1c540a187ab0f5a012c2a285070136026431a818302a2047c10b8317020a328c4f78209025609cc09e87791e7a04741e091dc823b18d40e68ce3023a442a139c16318f230040db875709520732104c635013215140258151041209860238216848b02640ca810f070108260c185070286047c1048035148d08260c181430f5a1eac08f810506da46c41ef83f512263504075916a820b28ec524810482e3154c38a88411a8227bc4b881710b020814547848519ad054624f8e6501a632042e981f281a704f409580cb8ab2308434e8e42815f003404f8545013606d444887e30d7a1f5c6d588010ff60da43b1877b019601d40a682c70a422e8c23d84e30a61027e31a800d01a61bbc37680af093e19bc91b8e65027a027c104815113261af20a8c12b0d0e054428242098ec6372c80341518096059406d82751cee3bc43fd8a490eae4dd204fc1430d0e059435c86bb009608c406d809f1de102be00680d30dda1bbc343863502ca047c05784b10d7200e435d855300963aec10486730606)) (q (ReplayFast.packedGroup 6 0x174c790859b02de34c471381f4804700340218037007e008c012811f004e012c44891130d7900b63bd83050ff9009e09580db1cca04f422b8687179a050c0b2871504ea3bc45248ca313de058c71181b70eae32741418d1b030a03e460085b7096e049c07e81f715de035a012c027004a012a013c579004600dc095800d00862f340a180db036a2244320802c804b04ac2a8800d008600dc5e6814300461a1c0b287ab0f5a00ec06d818310c609d461b811d1de229245238ca3195e27fc9dd85ad027a244c311854b0ef224741e98027004a1bd41b4880502d250d2013c9c102561c540c18761151e42ac36c82050466124416c80bd0052130a012c12b01b63bc45248ca3277604f43bc854b218a093c7788a4919464eec09e8a47195e16b44a38551186e1eac3d68183096a013c08d804508b60f041ab830f004a0c440138336808b3bc45238caf0b5a244c4728a491946154461b85b901aa02f41f08102804700dc0b2800d008600fc5e681430f561eb401d80db008a22440258275019606dc0688185062e020c011811e810706140958e65027a115c3ae80830139008e0db804b0256050c3d587ad0076036c38a8183023a008c0b1813c804700ec0a1804b036e03440c2812b0f561eb406d87150306152c3bc8101089a116c22e80a7020a10c421f8d4103c2008c8d88a47195e16b431180c50aa207e404d86410b01008e0c2804b02861eac3d6818307be0f842d483f5146a244c6398023184207e404d41018306036c01d81430f5a1eac095804b023a335c116810101a904765f189ef149646cc082410180960f841ef855102861eb401d87150306008c489904f07e9008e02583e1028600ec32a83c50b5a47741008a3d0d4a280c161802313ad03568d88ecb1492293c4f788bb19ae096412d915681a304ac06d871503060ec41ee91211492291c52789ef195e22ec0b1813d1cca047c0f085ad062a0c4c489848d0db2116c66b825904b6101a065c04b0286032c732811f03a21dec09583c123c60b0c64e87f10135032e0a18283030a1dec0958143193a0f0403a8d1b0fe2047c8f182c280eb04f409580cb0135011601b8165001a010c01f8bcd02861eac3d68045030a01d4019804a80eb09d41414045808a04ac5e681430076059406d8715062e006c025827500ea04f422b80d502021a746108a49194627bc9dd8c7901a2047a080c165058604042f5859b0e121514755410189d205b4161813d08ae435404e87570eba1cb40db8227044601dc265809a81ab04ac09e8457062e0274068821502423a14384854503ee0e9204ec7150e723b2c04e89ed07ae27fc1d19307058501d602582751cca152c3bc8369023e1c3c38488051cee17d41758e85002614a48f682c0808b04ac5e680db008a061400d804b04ea01d422b813d0a960da438787091cee17d40d14075830a0eb4095814300760594041875701a2047c8f182c309d2067406a83d500ea0b2479e84de81ab132c21283cf00ed03463ab812b1cca346c09e875d036e327404d869d1e5a308204dc12709d1020e0c2871503061ce476589ed17c627bc1ef83e113fe292c8d98c21020a11f416184e9023e24d425c819d0f3a0a2c0fc812709964cf45d1403391023a6c3eb8032808b2f341ba83d0807f05940068043179a050c3d587ad006e01440258275008a020c0e3803e81070114021800d00a205945e681430f561eb401b804b04ea036c38a854501060344392872b0fd61de43bd813d036e026c2b2843b025630846fd8162813704f4283809b0e2a060c08f90d5020a27bc39c8e23089a04ac01c853081a30034021803702ca2f340a187ad0f56020c028804b04ea21042a780db01a2046422c8d87023e19040c0812a81a3086c028804b10821c540c181f9044606dc1e083571be2034408f8e650aca10ec09e812b08ea27bc0b140d18a0e1c540c18105128e27bc19b83a10e720094083845b08a204ac09e810f0329020e2a28507013601445e68143009609d40b2884101b6060c3ab87250e46086c0808427010603441798c9d061206dc3ff875d0a5e04f47328e51023e01dc08289470742041c2fa8e2c81071d5c392809b00a2012c40a80db01aa1b242df820d025609bc08c8459069a047c1eb808281ab1d5c39184270e4a1514028804b102a0d4c1a783d7197621b45238caf023a06dc3ae813d1cca39440ca811f01aa13b417984b700ee02942fa856881ab205422c80d51c9245b208ec22302321164034c539023d0116021800d00a205945e681430f561eb401b804b04ea205406d8045007e151403487570e4a1c8c6f582c7084e44e4136822304ee15f2034c5450a0e01445e681430096210438a818300d21c3c384811d027a39943bc824506d217d408f8723025614a4742810508620b046a085b4823b1c540c1811d0256402c22b8c7908763b2c4f6811f195e16a208ec183089e15942ef811f020e19040b8810480d31a1c29786b710d60da40958a4926e604f201fc00d00a2012c40a803701b60594034803e808b014402580db0136011409d8151027901a6343801303b2075c1a683530456499c3ab872504de16fa01fc037001a0144025827502ca210440a80db0086060c01f889702861eb43d581c7002601a408e87570fe61de43bd81b7050606146f881cb25f20eac1a981730456) (ReplayFast.packedGroup 6 0x6761ad800c815b0d641ab80ac82f7113c25885c882df07ac7074161a032320c89540f5840a08ca06ec44f177902b60db82a1020d026e05687c2812b10cc062401988b2026a002c005189203747328005009631240d080191eda02540c2830d075e21141ee80f5002a291c4a8838505021e9c3d18bd50fd6346c391844909b903d604a84cd0876217c87581a2812b378462480050342012c00c80950d1a210c0b080db027a04ac22b91c10126328c1eb8a49062e077c10a8ccd1e3e1ecc93d83cd1a3208a43bd8f26812b10ec1054019801a001600280191b3e368433a82cb21b500666248005033a00642b288891b3e368478c86750cee0b2c16480f51746200423c87d90366004c04a8c1c80333124002816f033a06d41ad88891b3e368445686750cf2295416582c9174605ec9cf86cf0eae1dec00c858b0b1e164200cc0f91c4e00649d3419d800a222484b876318d905c618b926c82df49cc00240a3801e2a3a002ce6502de028c6248171000a2d545a1936917221dec9bb81c8800b0d6c6328c49000a1a34421835b18e6017400a8b3b166247041688713166a02ac70a8817160a0c2c07c8de708860892002c35b25222ce417783af000a20743bd8a2519da3ec4197417182de31241ad881f144a05c46768b4326d235dc3bd8fb082e33124051816f099a10ec42f83ad02e2069c75b8a2318e6067434384c70b7a124c1f28db11c1a03d49d487a302ca4c3417687ff0ef606f20cec43b09d20b0c0ce918a834f0d6c40f8a251456288c5178ced12a22f8c639805d1176086412f8f7916762cc459a8ed50eb23b6422b8d6119f23bb4406855d0f7e1cf41f79175000105c60b784cd10be3adc21d8c4917122ce47da81f5000a06c43bd8f79135e1a1c0ce84e882df39940b8816f18920d6c0518de103a2207c5128a2319da31cc02e81a703ce08dc421886f03be085466683d70f660eb41e5927b079a145468c8f270ef60d7a0f3c1a7103e288c02e8c7303a23cfc5c88a81169a2dac4218f1103be0854666855920a23bb40bb927b10ae046420f8449018a0d220d3c81f1446017463981d1034e079c770823796aa47045b941e796da39f45a741a7903e28b47268a2300ba31cc5128ced03a22e445408b8b169a2dac4218f1103be1eec7ec81e71dda05dc57e841f055a0ef433a885f24f61124062832f0e3e086c93f40c5861e03120b8c16f014631241ad8b8917022d2c177881d144601746f08c0116d105be1ad84cd0876217c1d6927b0892168c06c8170814731241ad8e67212e401c10d816102de094c3b1835b16862ce4421868d103e288c639886b0f661d343a58f85014505be3b18d1b200e425c73384cd0876217c4d782cb034e06740b791a10f9213a483488f50ea5055e4258157102508d6015800c844b18d41a441e783ce18f469b4219a7aa211434393d509d20f74957421590d61ecc1c5421382360292105c4cd10be080c93d41298252041a103c235102d080e231803d02cf059c0b98db0826f05b40eb85a30b3603cc09b41db87d6076a0d3c43b034e06740eb85a283f310ec27481d725990516138814483eb2e241ee8b3883db0f740f2d3d507c9078e43d83e483c3319c0efcc2110d61a345b441d7807a25fc27441cb839626345c141d18d121a345b941cb8d1a0f92065c4d50195071e614919516d1068e4c885a28303070c21e41718e461cac3ab821b10b905be03b8675071e167a0b4c4950585059e0b28ab1024d059623b87a082c751541614155844608f410c40a78bbe00e46c380a7120105469de8ea30026116425d82c281ab12546098ea301a9020e3ee808282771e848cd846300ed048621d8d1b193a026a08ec16709d1040602687810a8217d47998ac91e11039e64e845881ab073422c80d1892a032e25b82c2814f177c0bf409d88c60b0a041c4950f4101160b6803c80870d64083403f80362d0201bd27b074900ce22c8816804f38042138f7080471e0464e8d870b9a3bac08a400d801a010c01b803f0046009c034811f008a22440194069978639942e98f211ad605bc2e491c908f215143854045806e012c13a800d008600fc5e6802302ca050c3d680271786041c3d5803b01b6060c0228069128e27bc041809d19ae4cc422685c904c2176c4298655027a188c3ae8919074243c46ac409d8306029c50188330139029e51e8a4b0b5221b204ec2c309721c540c1809d0f3a24ec49b82d904060d1c629808904660f141b181de81070594021803701b600fc0068bcd0076050c01187ad004e2f0c083804b04ea011403489ef0e2a060c0418a47195e27fc2d689131266029c66b82830139029e22684550b92176c09e409da1ee175a043c0870e2a145c2898ae119ae1e7487b820307620f74119836304b2101a041d121083501a63d587ad0e2a060c5008a3b149204142d6912110da21ac28380870a26244c0c2861d0f3a24cc14090f705160cec66b8207075a27b46768d58808b012c5e1810702861eac3d6803b030601140348a4915aa0412034c5531786041c38a81831a8227bc4b880691ad61724139801308d20552034c6410306176c0b8813c808b050c02587ab0f5a060c16780450d461a8408283f51a82244c073916a808b050c32083c10401009e5e6814301b6059434386b90962012c7788a47195e01a4012c6b71cca)))) (q (q (q (ReplayFast.packedGroup 6 0x140138b6500de2e2431b8553117a10c41ad8e68804f0dd4024806b004e00a402d8b8b1bb602be31b868d108630a416e836d191602844ee8a250dc60ffc40f40a18aa631f40f3405b8c6e1a342a9884300b629245238a4d1a8233544d08e4d0b02085440d405b8c6e1a34421886b02ee1eec1b681f308fa207c9498c8b144a11140504029804e01ac024806f17063e8c5c08ddb0e2a01bc53e855310860c5c8d8836d15aa39e41eb841f08fa0d6c40f8a2518fa27fc237820b019a031415984c1056a1e72013c04900d6154c18b806f000a401c3b188bd1c02016c2188b8306b6207c5128a2318fa31cc2c085850c6a2fdc42f83cb079a4b1405783d701862da42768029004d02be2358ea5038e1a1c3d9814880d70124421806f000a2d6c346805b2412376c435405b80921a344218317000a1d8c45e835b103e288c6398c2910d60f5c3d990d9041101260378049172e016c0cd8b3d264201ac28e886f0d0e070c004406b967a066c0d8405b808e0dd40378049170600145af8b97150a2db402d869317160d6c40f8bef23be28945118a2d145e117422d845719da31cc02e8e4d11762d3c76a805300d611f420f8b29126a0314578828f073a14d2024c06f0092201c38a80af017a04b45c88b3b00123d0c0d881c30d0e11aa05ec0af00921c5440380fd00de02f45c88b3b1e8606c40f140bd901a401c45e821b08620d6c40f8a2518fa33b42c0863510be0eb487940af808e012438a805b1722012438a805b150201bc5c08b6b0e361c74407880701fa4c541ad881f20be477c5128a2319da31cc81d8ec302ee000429a83ef077a34aa02dc0af200d012607e806f017a01240238b4306b604449b481c3103e0ebc3bd85bd144a297c182823f19da2c646bb836b04f5012605e80fd16e607b405e80fd041e2e445b98005054601bc5c48a9106b6207c5128a2b144628b45178c7d19da2f8c02e8e4d117606943dc804917de4eec22d8b5500d62cbc3ad923d00a611f420f80c515e2164c15982ab1ce9014e699805300b501ae3bc8c9d01ce11648ed81330d9e37242a185270ffe00f4183806a8093207c511805d0f7228946768c7d034a28ac5f1837515221a1c34a80e7165e1d6c91e882508fa107c460822b10162bc42c982b30a6a39d46af8437045a087402488aa845749841878311010a14d472b83bd1aaa0fba107cb73200e02bc0f6c19b02220d6c93040bd81fa01bc42080bd025a0d6c40f8a251456288c5f18c73008e0f9434381c300122c6c59c8aa11676406c534869910da1d6c1eb80df1cf2002e4ff884108fa107c4ca8c530baa501c00541c3889e1dec00f80f90e4611043f8838909b20b0a096c44f003e08c407c84c7022e32da05ec0fd00de0014096835b103e288c63981e3062e207c5128c7d0296288c02e8c731082070c0ef81771de221ac7888b6b06461eec9308bef017a0fbc23e830f01d2121a0e1c81f144a31f40a58a2f1176288c6398a2b17c632fc4ff8ced10821a1c98a80e70f6a46c473c83d7038603340f68b6916421a5c0d2875b08fa107c1598ae101be230411541ed90821a4c9308b25061e1d6c0428ae083c707b40f1412d908201bc002900704360d6c40f8a25144633b463980af025a21ac7bc805502e31ecc1f9412d9aee4f52057c8bd0ec6380422c824905e6083c6d2874d015e3b440b840e7825a1dec073422b877a2bc410f82ff062209ac50e88a9009103f60028b6500de2d6c1158b5d06b603f440f8a2318e639b40238b56845700145b2806f16b6401c3b1821b06b6207c5128a2319da01746bb8b33062e380400f854f08b22d5c6d286931ce104a602581a107ba002481c8128842b183c3708415097e12241bb41f38c6e154c421886b10de0db47bc87bb07fe061c3718c8b13be27746a081e79342160c2229086829f3c444db814f017a15cc37341df97063bc45c0400b9082113c3cc9331089a003c00585d0813b132404e41a5a72e4d120d1c7a30f42286c86a872a8297333c53a406f829600340a5806e82bb3d0c59d877510da0b5c94a414b912e077c2b3406f800a068c5b288970ace154c9358b4303362e5c1748111075e01bc5c8871508de06944b7856b144a2cbc4a180d910421dec64e8d7720221d6410d836b16aa1cb42a58369087e17d4026814b02b9068e44b856700de49ac0028233042a068c5d08757144628bc63988bb07ca1a1c0f383dd22421ecc9ff87fc83cf2cec3ac875b16622c6c2a583690bb604d473b81f2834708542a9819b103628945158a23145e31f4676895117c631cc45d8c3d07ca068c1ee912103ce0d6c1868f671f5a45a4304841683472cf459d8aa1236211bc547835b07ae0c2c11581a306a6002e087800a842b376c10a423380de49ac44b800516662d7490483dd1c7629245278cd51176089458f835b252a207417d875919ca2d12112c365216501be44b876300de22f210cc31b0abd08561f2869d16da2cd49be8b6a8417154c32192ee81fb066c599920907ba06c471d4029a38a090c3d9835301fa00a2102c4bb12cd077e44b926b10b621641028eb703be19ca102c89710b20b1442d41e78f660da492441df85962f543d38a6b09b906f60b984bb09d106ce02689a4834f0c5c92a83e90abd068e421881d1ce628945158a230d421a8c2378be318e60c3c5478e7914cd) (ReplayFast.packedGroup 6 0x15a042c03b0109003e01d800e816b00ec05a42d9807614220d8c03b0361098e002826285ab001460a42d180762342167c03b1add0b2e01d914c859300ec6f842c780763c42162c03b1cf10afe01d8ec2856b00ec81d42af800a4332155c03b11610aa601d8716842f001410b42a5807638da100c00504010a8601d8cb4853b0014577429b800a4c2214bc0051b2d0a4e01d855a851f00ec659428d800a28ca145c0050721095e0028256851300ec6664287807637ca142c005262d0a0e002933884f700149a94277800a3faa139c005276d09c6002829684db00149c2426b80761dd2046c005011909a601d926084c300ec30a425f807616b212dc03b1769096601d86fa84a700ec8d9424d8076421a122c03b209d090e01d853e848300ec653423f8076408a11bc03b12e108ce01d896e845700147a3421d8076342a10ac0051519083e01d886a841300ec43642038076183a0f9c0051729054e0028152828700140a141ed800a2c5a0f3c00516c5078e0028b8e83a300145c341c7800a2e720e2c00516a5070e0028b70835b00ec3ce41a5800a0f420d1c0051659066e0028b4080c300ec657840509ee001c4d08ced144628bc66a8c7300ba22ec43491b31d8639e423e83f5132a26ec4de89070f5e018470782bd0cae07ac3a08400811f00ec4db8c3f011e03120bbc5bd092a0a9a051c00500762e3c6b7841f18a6000c4cb8b9526a63b84051416989ce080a0b2c03b103a288c63982b104ce0f14217414980760c34626403f800a2e54511930b007d051659c8c51017e227428e4065800a00ec5468b41270a0c341d781b122423de465380b5252a04b420482d70a3624f4180806100ca45a465582ae827f1e8c15487fd05ca0c22091c1ad0dee13a204dc03b00ba31cc2ac869d1842048c4d38177013503b6030821f05fe2bc419b840f062207ac92180ec825f01746398559025e06048ca412f98e604bc3a28c2082671f242a5876d1f2504be01d805d18e615648ca8c21134e114c171809a825b00ec86440ff800a00ec02581a10286095407f812a822300ec1e4865501d633d202dc6350c8212c402d80bc81fb0f2432a80eb21c9039e5708a8f23620b7c31540e180760f2465a819320dd037601d8361103628946768c7d175635d46af93cd156a10cc1878311018a12341a083c707f503368cc81908187086c1d040bd889e12c42ed854b0e163a1427440b98076154455a8311061e206c512808507de395a019c7c90eda2aa486b8467049203e401940a18962113c2e5409d99b21db48188861095501be25880dc8077001401d406b8d262fbc40f844d1446381c3a5405b889e3f02029c44f0b7a00a201bc477054d00a60b484e902e6004a00fc5531e45001600f8da11b3e06ac01581b5000a1f8c13484ef038a3ada010c717112626da00fc00500de008400f80290342047c31b804b10861a3402988430d1a005401b818480a7154c5248a471a8226842c0860f086212e4391877b215900de435886f0f660f5c02d8036805301bc1ad801f0042001440f8a2518fa00a45b28b890aa618dc2c084310e461cac3bc877b14364da485681a317aa1fac2bd833a80530014037835b103e288c639801f00421e2c42180530d1a30a443583d70f66016c01b8029009318dc0244037862e02dc01b405b9ca23c9c3bd81a280a70014037801f10860d6c40f8a2318e628946768c7d14fa2d6c1b685530416014c75f858108621c8c45e87570ef21dec5c08b4b164a2b5473c8e6b086604ba029c021003e210c511805d18e628944a8806f000a18d442f805b10d621bc3d981f50f421e8c93d805309f615bc45e874680b718d4037801f10860084002869d0c122da40298b3903ea3eb2029c85f10b2380493d8d871ca22ac475187eb28a901263468553108628945118a2d0a1231f44d08c730e86393401385810c1e05dc56a8415027d007e010806f000a016c00f800900a6061200fc09d003e016c3bd8c9d289e1c9439184591ca243d4113843f0712125426c816b10be0124497805586de1b3a029c0050042016c037835b013a007c40f8a2f117628b47268a2300ba31cc5128ced18fa2d0c5998b3927aa2cd4035805316763b5402a409d80b603e40b284770f9e1e9c87a8395266e1c9202acb33034a2cec534932b166a01549fe80270f72116c3bc847d083e031439282b304364492035c05b0f9201ac0b280f9102e113c22c93d50aea0152035c89d0011016e0b3805b0992118c1018ea308b1016e0ba831724f626041d283a908b20fac14c801300ee125426c80448093027427484d900ed00860378005004202e2013c64901c10086024806f000a009c0108b65172e2e245d086370aa6289463e8581086222f45c8811108dd0086013804900de0014014805b0c6e2e842a98a25144631f463985810042072a02dcba100de009c59c8049144a288c6768c731fb6072a014cb5b1666376c00a40279742009c0148b91009200145b2806f171218dc2a98b9715220c5c1ba8a25145628b45178c7d19da11bc5f18e4d1176160c2c08bfb01b210c4192830f00d60d6c34581d11f3e2c640d2805b07ae209492a8dfd05a5016e204840703ba016a035c9a1108e154c30780a10982031447e405b95220744345805b165e0bfc17e853480b7043c3bd828506d6051439640298092)) (q (ReplayFast.packedGroup 6 0xf045c48a7d001600245ad881f051e28945118a2f19aa1954676800718e622ec1d98b39025a0f7c0298b6917be0ad443383f51c1e241c1fd81ea801300545c48153001610ec01380091c022ce2013ce67212e07441c48027053e0232013c4db08761d8c625868500790056013805500921a3404881e7103e4a4c31b8a25144628b416c80eb01c626846398e4d049a005411f815b1916061a02ac02700aa071c048c63b051d01560058e67212e009c0a987630d1a207c5118c73041e00ee3d9831903f500de733876306ba425c625805909c227cc87f4027806e01240058037004e1d8c02a81e700760024029819a80ab002c01b802702a61d8c02a828f0c9617ec53880be80ab1f2409f4053889e1d8c0298231098e007201bc0270876015401b8e9e80ab10ec0048e01033500de0058027001e10ec700800914d202fc59e4027806e009c024c049038d009e01b800b0ec6009c0f3803b001600dc013824f008e0192013c81f144a0154023881f144a015444e881f144601746398a25195e1d8c6878317241e009c4308ed1081a05cc8b34055995e1014325808a806f002c84b843b071200dc0e3889d103e289469e800703ae2d0a01bc00b1cce093c01b829f00c900de00590970712136c21d8e6700aa207c5118c73011a00dc09b408d903e288c6398a2519da001c0a24055a12e0e2426d843b0ec6312c56e803d8b7a0474009401d82e6248400e8196807700ec0e140278c9617ec13b8a711e621a4c10e87b3037207ec0df8efa801f468450d9006801700f4051803d011a003c004803d00aa002c5c081d114fa2ce459283c1044a1d6c1508a251456288c51786530caa19046768be318e622ec162812d11a62e0c0c88053043e46645b483a1059e02e2005c03d001e0154004881f144a28ac5118a2d17c631cc02e8e4d0122085414181e303460b2c05782c5058e1d6c013805303e609ec38a91b11de2037c1eb86870015014e0b3844f02ea05dc029405580aa2d6a007c03d001e028e063800c801f00f4007808d838e2e24024c297051d003e127803d02a601240078b8116b6074453e83c1103e0a3c5128a2b144628bc66a86530caa32bc4ff8be318e622ec43482c5025a0f5c0468fa31706077c38a87ad12260aac30e891d0a26335c90981ac811b07445ad828f0c82207c511805d144a33b432a86530c6a29f43c581670a32064486e817500a6466415e845900522da45ef82691b821a1c2d7830f0c55003e01e804906ea093c40f8a251456288c5168c7d19da27fc5f18c7300ba337c7268055012208540f182cb015e0b14163847d0112000c1c98995124a261447580270b4e02340f9827b0e2a46c4778800f07ae028c66b83170eb2117c92a841d0b020fc40f6408d903e28945118c7300ba28b472682c5004e0dd4057815302ce146406b4027859631f40e182850536023486193bb041e009c39a814e81af207c5118c7306ea02bc029c31702ea014c009822b07d60e92048c81f144a32bc8b14055903e28bc45d8a2318e628946768caf03ce29c45ae826308720b2c1e080bf058a0b1c32783f50322236c70782bd03d23972024c055049e012440f8a25144632bc63981cb0122022a024c24f0f16207c5128caf01160124048c0650c961012045c1e7000e2cca02ac1d10c2e2ce201ec03d01b60244004818502a63784006812b0342050c732808b027a1f343e7845703ee09fc0b390dd00a902460d0804b00be01ae048818480b31dec3918d1b0892016202fc143000e291c035403d807a017c5c881c717122a445979369078208943ad82a1144a28ac51186350ca218ec3278ced17c6017421d8de116e6035c5cb923d1226044c5aa84570ae232341fa822d0d2a221c6b04113888e1de463d85a30436036465640d7838e2a440a9878b0116064473287b3233231e45aa405f807a00242bc81d903ca207c5128a2b14462f8c639805f1702074453e8b69164a0b1415f80610eb61c543da8ae101be021202fcc73006e044c163827101ae0b2c162875b072623ac732821100ba2a145a78b6d08ae1a4c02f4271950202fc5c542119cda29d405f403782a600dc08c90d30511079601e80091bc2076201bc08b0f66083c343868d02ce00dc87f41d983360f045348b3b16722c6c3ad8225054228945158a230ca218ec3278ced17c631cc21d82c511a6064464a8af081af2ca47368b20807b084440f8a2519da32bc3bd81e5038e2e2400383c1080a2d0c31a863b024210ec64e8d1b0a2a049c01e85270d9e11840ec829d01ad0796108881f144601741278e6503ca07440f182d5038646fc048806483cb084440f8a2318e628940a98007012209c40f287b30115044e0f182851de207ca048c31705c5016618f85650ef601641c48c9d1b620244078811284231dec2b2821085c71dec522881683af05b426d81d683571fbc38541798876127c0de816701a205e20b4c5d30aca127c258817b17860b0c05e80aa80ab046418b816902ce0a7487c83a500ee06ac014803d08ee125402a419fa31e083a035c143000e0f747bc896311c606ea01dc03b00d5008601d8020829f00ec0a7415d807605720a6c03b033d0016002814c810f00ec04341e18076078216fc03b1e250b7600284f285b700142bb40c7800a031a05dc0050175006e002801a806300140184057800a) (ReplayFast.packedGroup 6 0x2c1406187248053113c2ef8a1302120282005c08b12450006004802d00020034001c31702ce035469381f7002643e486e81cd08b206f2000c02d0016002436b800117222d940e38a9100062dcc1518877103e0a3c5128a2b144628bc31a865519da2f8c02e88bb00522e5c38a87ad0c46244c8b788e91232273c1878311018a116c5f7913f0382040c35583a1187e1d6c11040298f1603540a88d270322118c23b8013055a0aec25d807707ae36fc00c40038012248c22784b1038e0f0454886d7195e33b4202863509d2059c5cb87151786016c58c8b5501d21c4402a400180160024000802900062a040f18b8b16ba2dac023cfe1103e28945118cd50f5a32bc15a85a910d1000e001821503ce070c14d81f3103e091438a8a2b144609a45f18c73061e0c4416282bf01ce18ac044875b19ae249407a40038dae011c40f83c1144a28ac5118a2f19aa31f46578ced13fe2f8c63988bb0296097c20282c5025a13dc00187b50f5a3bc44698623122604141a3837d0eb6314c49989411216021c0f58e7e80072db40c88003056a383c08d80f6808f1b5c5388b5716be207c1e08a251456288c5178caf19da2f8c63988bb080a1eb412982c5057e13dc04485011282064c0c783311cfe0c3c188875b01cd00a6023802c80072c4c0c882bd07410006016800902ce0354693801300022a040f1881f051e335431a8869037a0f5c86e84588003002401680d51a4e004c0d7806102ce002c36b802903ce070c14d881f048a28945158a2318fa31145f18c7300ba0b14001899d010a071416a875919360a947c0853d091610cc000807b03d9021600480d502ce1de403d8fd504e500a63c580851a4e00a440f40858dae29c45ab805f103d00a606a8013097600a203dc175002612ec0f7810b03b500a60b38a2519aa31f4657814b10d210141eb863521ba1164014406d8a9601b2030c1670962113c27482a7094e073423b813b05320c7c9948db080ab1d6406e402d805a071c02580538c2e2d0a016c00b00121b5c01680db023e0614024c143000e291c4b183b7061a060c088883307ba4484096840904821f0407b402d805a002c004803d03ce066c136881f075e06c45128f79224233b44a88242807b1b5c01dc61707824cac59d8a69166a2ccc7f0881f006209145128a23145e335432a8827057a0ae46768c731176383c1d081ff058a03da016c009001600f401d802d0c2e2cec5348b3116662a8459e8031103e1d6438a865319aa1eb43cc8455104d00b6004800b007a00ec30b80310c6a00b201ec44f0962079c0cd830d075e297c5e181ec80770f0422780090962169c00586d7007600f4030881d00a6001c02a8963148e2e2c5938f4305920122030ca251456288c6578ced0116001c5f18c7304be314459d8b1b167a0b143ad88d2807b00ec00485db089e12c410c80bd02f6172c25084a702623f14153403b8782113c00484b100161e2c01d881d007a014c0038963148e0154096815c80ab1d6c5e18d631605014e59d8225163500f6004844f0079012609682d0807b176c0118d6b1b62081a01dc009144a32bc045805b064d00b622784b101a20b0c05584770ba2045c8ce811480170024005804b005a05e4006402d82860f04732813d01b6060c24f843b0dae06140d2830d07ba001c3aa889f12c62624523821b01b2455c09691210b3e0b5c16882750bd6115c024900d0075002e0048e650af21b5c0058b91038e2a445aa83c10eb20a8440e8a251456288c517800717c6017445d8b4309ee05a40bc8b73172e0b4c2b887ad0a020384143881103022092005c0091cca002c0b4881f14562f8c0bc802d03c607140e1827b073607ca016c1791cca00b40b4881f145a337c5128caf093e10ec2bc86d700a64d940308055007a019e3ad87591639015603d805480c32d345c58b11164e1eb420284f70a02064c4f0403d944631cc5158be3144a3a4401e822f045a017c38a87b515c24764042405f80c2289202ac81f145a337c9b28a2f1176288c6398a2b17c628946768b6b168e2db45908b0b27f60f04162812d15c2494c06f88a880a7480c647403d94562f8c5128a8f00c100b640f8a2318e605e43bd849f087606f409081891a361a1c25b8127041e004c0fc87b30059002e0048e650af21b5c01e881f145e22ec5118c73145631145128ced00aa002c3c5805280ab078c0e281c3033609b403282d507c60afc94a875904a635dc12e878880a728946768c51000e2cec0308b3480931dec24f843b0e46062468d8449071203c40b581230b3d00f60b48008807706dc732813d093e10ec08390050862168c3958e4b14360814274401596aa2d0c3ac806680172894515800717c62cec5988b3515420e6c59e400980161d8c00481430096068400a863b0d1a00ec1e08153080a009c1008a3518961ecc6398fd7033e458201dc0090342012c00a868d028618ec0058763212e399c1e081530076080200ac0090286002c00a811f0782009c09480530309009e07f811e802b00240d0804b0876017c20d4009802a0744004802716b600de320828e804f002400a81d107822e2453e800b1cce2d2c0138b25001e1d7c6e68b830542288c164864718e60f9c48940278016002400a8b8902a6009c01b918f03c1009e00480151712074459c81f518de207a004c01503a2))) (q (q (ReplayFast.packedGroup 6 0x1a1c62985c9089a481c66b40238bb6004c2348022807b176c3bc854b077236c494b87a10ffe004c2928279096900ee5388a25144628bc6578c7311760b7c20282c5056218d4322891304ce2d7c707929703ba00e438540338012176c3bc800b062e043c0ca801307d2034c1a98ae905ea0b9c125403194e22c7c1e0875b044a0a845128a23145e19146768c7311760b141b680ed02c900b653a803516ad0066540803516b9005e0978912801f207c63a820e8017000400486d70016003c0a1804b01b606140038a4700920f7408f91951cca04ac2e98028801f00b400581af0002003c019821503c609b41868017038a1d6440e8a25144633b44a882a918e635dc0a4828b07c62b540fe815911fd005e019800f075e0c3413681e3042a002c00080091cca079c2a98a5f0032005c0f686bb080e1024018875b026a068a019c617001d00a604c86bb1ad6045c0ea400f80160004004819b001e00a401980218aca174c6b5401983860f74922400b8002002436b800b0286060c02580db030a0c3400383b712c6291c0d2804907ba3de41b69121023e465444f87551a5e101c15b812b01b2086c0c582fb0a36099c04082cd0c8a0a046844015823e050c60381068017000400a800b0042071a005c00b0c6a35b419340158002005401d8019038d00ee01680150012399401e4015801618d400a81c71686425410d83b8802b00242ed8e650ef2002c0008015042a078c0cd81e7061a154c13683af002e10242038a5f03ba0bec0f680310eb6068c2bf804d08d211942a3801305ba06a40d98239044609f2018c553061a20748378a251446038c7b382a918e61c642598258802b000430b800f9cca003a005c001001600c400a803b008b078c0e181c50eb23304600403b8c2e00ce59d8b35166230046e781c88063002c00a800b000200c4010c21503c6066c13681c5061a1d6440e8a2514462544639828b02ae2b541f18f790c1a0564010841e8063002c0008031001200962b2802500d100565c88015038d00c630b8029967629a45998b3119d600d4512400b8016002473280010dae00b401d8019838609b4922400b8012176c73280010016006400ec1cf038d0066732800f0c2e0062007c19b16661904018400b80123994000800b1722071c5a18b650c8235743ad8219165d002e00485db0002002c0078019861a39943bc854b03c609b40f383af0aa6005c94a840905f607743858687186e07cc6d8824a802f25944b08cd5046e31cc40e87312241003e00480010016001c523800f0d0e3de2007c5db0ef2152c38581f104ca0bcc7288076801739940cd8b3b16660f0432082a10eb6086458d4001801200043b1800b0052011c0078099097605cc18b800303ee007487c8017039a0062014c0010016050c0c28007009600a40838009008a014c0198099148e0c340c1876307ba44843aa87b30436223c3a54053828606140c180530ba620cc08f4053889e35aa014c00b0012000402281af028606140038a4712c60c3402587630dae046c01480550256047c2a880fd07ba455c7bc8053224100ce0a18185000e258c02587630a9600cc31a821707ba45448ab40339cce047c037804b028600cc1a2810680a734bc28d920a808b000443087630012436400987630a8a1d348e28249137208a439240338a96050c0038a4712c6012c2fa83dd1ef234bc343912c801700043b180090016011c019800f097605cc0228017037a0a9c24f9454808b05cc25d8099008e152c733881f144a31f465780190c6a12840e68257081a0eb414a8459054e011402781330652137a022c763060e089c74b8eab0e5900660b984bb0ec606f41608459085a394442481550265003e01980470ec6218400780170032127c0e680630106004a00bc763002d0066007886100ca1d8c2a284b702c613a484b816d137201da007c8610ec6152c00c8061001d0066196807a801f152c43087630032013c1948e51001e26e403b816d008a016c27440199cce014c92f84b7019608f400c4033808e1d8c02a8033097605cc042801728aa0a9a042c1ef02e612ec2a585f506661c2c18f8351039900ce02a88610066018c032408386061ff438087fe80f7352c22c406590c21d8c4a64063808e1d8c2a284b7002e058c030c9b90399005e00b84588067152c2fa83330065016e25b84de80670cb4019405380c6004a023c7630962113c6258141006605cc0de8197094e1f2409d40338ec602a40be400b801600b602981c6801700043978009001600b410a81c3033609b403283af03623de489082bf061a090405a929508120bf428d825904d6241c01981ed103e289467682931486437c1a1403383861b5c08d805503d605840f3402d8016002400086d70782011c016881f144a288c66a8caf19da001c639805d064e314459a8b31160a21a480382bf07be086c78e832f07f6204422983f4805b399c40f8a25000e00cc01640478ec6011c02a881f144a001ca27802c80ab425c21d849f0bd6167c8038c8f01e63ab2023c7630a96399c2fa8047010604cc74b8063060e004c0e684bb0935011e30b802d94d22ccc59a80471679002e00480010ec601bc2278029001607b40cd8065038a0ebc186875f14be4e940f380d9093e174c2cf400b801200043b18029089e08c46b585d3103e002c5128ced000e) (ReplayFast.packedGroup 6 0xebc7ef8d7707b20cc42078d7d01b204e40e287590ae20fd41c188b28013000401581b50036043c005800f03e6078c0cd81a3075e1c54186875b044a00fc837855301b2079c2ec81390011003e000802b00360302005c10f000200ac00d81b50b42207c5128caf19da02cc05d81f30336071438a83af061a1d64198825b01b2079c2ec800996020392002c01b036a207c5128ced000e314459c8b3d166a1a240c64001800a002c0048001001e071c019804a801f003c0a183c1023e04ac29c91e314761ecc65191ad03f5003e3978ba1144a288c639805d001e070c61081711e15003e6398ced195e0f0401682df04a21a7404d814d1225002e04f8004801300143b180090016003c35d8013002a005c6a180a5063e0fac8e84017802a0024002800b001e0fac020401580120014000800b001e004c3b186bb002e005400c8d43014a007408b8944803b006405286c9022e092407c834d26fe03ec0398071089608a43964015802a061200cc01d103e288c6398d0f0f66066410440178a96176c236807f2545004e35d80970ec602742ef81ef021a029c971872514de08340a391a31e3606a40d5870c801f1d8c625886100264de4870876305221ffa005c5650ba635ac3b18c4b1a9636a43b18c4b1a9621842e9817f0aca032406780811e42172c37689b8800b0004004800b000a050c02580db07820034007812b0d3a156400b811f0c82478c29c87b3146a1e844b684b90405005e0a1804b0256156434e83c106ea399409e8457002e00640838c01048a024c4d88ca307be33b44d08a4924a6308469d826080330fac04c831702860f042f581ef021648b4079829d03a602dc32c87b300ee08046098635063a137200bc12b1cca04f422b85590d3a349c1ba803d1b62004c91b8ab10f42141c08c84b909ae149c05880751802024c3e089b113420982007cd27028600e46f0811f0a7228ec6a0800f002e00a42ef916b01d2041a00bcd271b62004c55887a1151602ac26b941c801f1de43918e511c0210fc6c38a8b09ba3a8a002c00100121b5c002800f0042005c40f828f144a190400c801f16c9008602281c6802f005c5c88a9116e62d541e085590eb2115c0e482a1144a28ac5118a2f0c8a191c6768be300ba22ec6218d610d3e008420f847d01120fd41598a0f12264664047402187820b4c06682e0802f00845408b6b169a207c1478a230c8e005c04d40218af21b5c00fc3c1103e0a3c5128a2b144628b45178cd5003e19143238ced188a31cc66f88bb20ee2b5416282b108ea25dc4cc826700be14f415e8e0f168e0cdc0928510803f0f045128a23145e32bc6768c7311760b7c202825106da0b141588645120e05bc133400f800a00040048e65001e00cc0e3400f9cca007c010821503c6070c0f3869d248a091416d800f07be0f8422d8735083e031413440219cca008c01b8e650dae2d5c538881f08061ed402f40118ef2152c2fa806d0afe01341b5852d0a8e3da403b81f102010016000800900221aec0028b91038e0f040108b550eb20a8431a864116ca15940344021838e152c3bc8e6516ca19042a982a11bf21d6c58c8047165d00160108001007600840028011035e002c0008009004a08540e281e70eb2154c735881f144a288c63e8ced18e6082c56a82c50562107c13383bd005e07b42ef8028805f334404a8d58804b1b5c0178067103a289465785390062084c012402f812e02643bd8317022e0fac1a68353047609bc0178d310e5900860088021001100160048011001600040248005014a009604b811707d6330a002c5db1cca1de42a586bb03de0434893870b0b9e001402b802500fa127450d87288093176c18b8d6b022e0fac2cc8d86808f176c35d81ef021a01343858005004b151c88e81468023000400480111722071c1e0804716aa1d6415086350c8200945b24047838e00047328033806e2d92008c01100020024019804703c62d3459383c10ebe0a8431a8641004a2d72023c0330022002c00080090dae019c0239327042a07140d18a251456288c5178c7d197e31cc45d82c506da0ac44838de103ce39ac1058267077a0bfc10f840f158207aa023c0670dae011c40e8a251456288c5168caf19da31146398cdf05be2b540249365006a2c7c0188b4504c60f04162836d07ee1914929847d08a21cfa024c067103a289465784050c6a0092023c6d70236378401b8030807b36c48cd40338002002401e8033007500f600885a700160004004803d042a07143ac881d144a288c5168ced18e6337c56a82c506da0ac420f88e9034e07b401983fd03ce154c7358cd104ce10cc1de80c514bd00f636b81a70066207c5128a2b144628b45178ced188a31cc66f88bb15aa4d9401a8b09168a098c1e183c1058a1d6432283f502ca25dc4cc8e0f057a14f419b81251e2d00ce012866d0ce20e22008c0090bb639943bc854b00160004019803b0022029402784b508d2119400984c50b4900ee0f18023806e2d72008c03d049e3994240802303ce07b40f98d630aa603a438a8a251456288c6fc823318fa2f8c639863f061e0c442c282c515aa0db40088a670826335a011c03d049e176c01d86410aa637e458983c10a721ed451d8a351c4a251c4f78c7307ae0f7c1f0802301a6011a01dc54b0ef239942ed803b103d011e56a8ef1083e)) (q (ReplayFast.packedGroup 3 0x2e004800504aa012c0a1800106ae0f040db815f00d6009a004c00100120014056800c801300040028043000a06840258143000200241ab8153036e0f6c00685a1030a016406340098146320470a852b0342012c08d81bb0bb2043c0a18355098e16f41ab8f95036e013403c8e551a6246240c28635207900161ad8001800a08d40004005800a01440004005800a00043b1802b001e207c5128ced00363a240cd4005800200ac004881f000a06d40e181f303c6156438a803e801300040158009001e0abc0f181ed036a207c0f98715007e154c0f38a2f117628b466f8a2b17c62894676881103a2169c00d819b051a) (ReplayFast.packedGroup 2 0x8003000a16543e4800c80070004001802b0339000e000800500860024002812b01b6012c005800106ae06dc008800f001a047c09e877b000e26c41238003289d001e0c18143000e00d40018184801f1dec68d81890e4a046407782272535)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h44 h54 h58 h59 h64 h90 h91 h113 h114 h120 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 (R Z2909 u118 118) 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z802 1),Z3805,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1595 32),Z2274⟩,⟨⟨(R u7 Z294 7),(R (R Z3260 u123 123) u125 125),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1004,Z3927,Z1004,Z1004⟩,Z1799,Z2379⟩,⟨⟨Z481,Z3452,Z481,Z481⟩,⟨(R Z1186 u56 56),Z4014,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u70 Z1946 70),Z2475⟩,⟨⟨Z633,Z3642,Z633,Z633⟩,⟨Z1445,Z4141,Z1445,Z1445⟩,(R (R Z2138 u44 44) u58 58),(R u114 Z2689 114)⟩⟩,⟨⟨⟨Z35,(R (R (R Z3076 u44 44) u58 58) u59 59),Z35,Z35⟩,⟨(R Z868 u50 50),Z3854,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1661,Z2311⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3319,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,Z3946,Z1048,Z1048⟩,Z1831,Z2396⟩,⟨⟨Z530,Z3501,Z530,Z530⟩,⟨(R u26 Z1272 26),Z4038,(R u26 Z1272 26),(R u26 Z1272 26)⟩,(R u71 Z1993 71),(R u114 Z2583 114)⟩,⟨⟨(R u70 Z670 70),Z3701,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1471,(R Z2167 u122 122),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3116 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z931,Z3879,Z931,Z931⟩,(R u114 Z1725 114),Z2335⟩,⟨⟨(R u1 Z385 1),Z3353,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1086 70),Z3970,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1869,Z2419⟩,⟨⟨Z569,Z3550,Z569,Z569⟩,⟨(R u91 Z1354 91),Z4088,(R u91 Z1354 91),(R u91 Z1354 91)⟩,Z2042,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z704 7),Z3739,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 (R u26 Z1494 26) 32),Z2203,Z2824⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3210 u118 118) u122 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z967,Z3903,Z967,Z967⟩,Z1769,Z2359⟩,⟨⟨Z428,Z3417,Z428,Z428⟩,⟨(R u7 Z1129 7),Z3994,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1902 u69 69),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z606 u5 5),Z3614,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R u26 Z1391 26),Z4120,(R u26 Z1391 26),(R u26 Z1391 26)⟩,(R u57 Z2083 57),(R (R Z2673 u50 50) u56 56)⟩,⟨⟨Z746,Z3761,Z746,Z746⟩,(R u32 Z1544 32),Z2257,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z2924 57),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z811 1),Z3816,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 Z1610 32) u64 64),Z2280⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 Z3292 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,Z3933,Z1022,Z1022⟩,Z1811,Z2383⟩,⟨⟨Z504,Z3470,Z504,Z504⟩,⟨(R Z1210 u96 96),Z4021,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1962 7),Z2482⟩,⟨⟨(R u6 Z642 6),Z3653,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1452,Z4146,Z1452,Z1452⟩,(R (R Z2143 u44 44) u58 58),Z2693⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3097,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z892 u90 90),Z3861,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u65 Z1679 65),(R Z2323 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3323,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1055 u69 69),Z3956,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1837,Z2404⟩,⟨⟨(R Z551 u44 44),Z3509,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u26 Z1283 26),Z4043,(R u26 Z1283 26),(R u26 Z1283 26)⟩,(R u71 Z2000 71),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨(R u70 Z677 70),Z3712,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1479 u125 125),Z2181,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z163,(R u57 Z3123 57),Z163,Z163⟩,⟨(R u91 Z939 91),Z3883,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u114 Z1736 114),Z2340⟩,⟨⟨(R u65 Z402 65),Z3376,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1097 70),Z3976,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1879,Z2424⟩,⟨⟨Z576,Z3568,Z576,Z576⟩,⟨(R u91 Z1365 91),Z4104,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u120 Z2051 120),Z2639⟩,⟨⟨(R u71 Z717 71),Z3745,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u26 Z1500 26),(R Z2217 u123 123),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3231,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z976,Z3911,Z976,Z976⟩,Z1777,Z2363⟩,⟨⟨(R u26 Z437 26),Z3425,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u71 Z1144 71),Z3998,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1912 6),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z612,Z3618,Z612,Z612⟩,⟨Z1395,Z4124,Z1395,Z1395⟩,(R u121 Z2098 121),(R u114 Z2677 114)⟩,⟨⟨(R u32 Z758 32),Z3773,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u91 Z1571 91),Z2261,Z2858⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2928 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z826 65),Z3825,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1640,Z2299⟩,⟨⟨(R u71 Z308 71),(R u120 Z3298 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z3937,Z1032,Z1032⟩,(R Z1823 u44 44),Z2387⟩,⟨⟨(R u91 Z512 91),Z3483,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4026,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,(R u7 Z1971 7),Z2486⟩,⟨⟨(R u6 Z650 6),Z3660,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1456,Z4157,Z1456,Z1456⟩,Z2150,(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3101 u122 122) u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z911,Z3866,Z911,Z911⟩,Z1693,(R Z2327 u125 125)⟩,⟨⟨Z368,Z3328,Z368,Z368⟩,⟨(R u6 Z1063 6),Z3960,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1848,Z2410⟩,⟨⟨Z556,Z3515,Z556,Z556⟩,⟨(R (R u26 Z1292 26) u58 58),Z4078,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,Z2005,Z2595⟩,⟨⟨(R u7 Z688 7),Z3718,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1485 32),(R Z2192 u44 44),(R (R u54 (R Z2779 u50 50) 54) u56 56)⟩⟩,⟨⟨⟨Z189,Z3168,Z189,Z189⟩,⟨Z952,Z3895,Z952,Z952⟩,Z1749,Z2345⟩,⟨⟨(R u65 Z409 65),Z3384,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1113 7),Z3980,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1884,Z2432⟩,⟨⟨Z580,Z3591,Z580,Z580⟩,⟨(R (R u91 Z1373 91) u123 123),Z4110,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u57 Z2067 57),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z726 71),Z3752,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1529 u90 90) u96 96),(R Z2222 u123 123),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3236 u59 59) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z980,Z3917,Z980,Z980⟩,Z1784,Z2368⟩,⟨⟨Z454,Z3434,Z454,Z454⟩,⟨(R u71 Z1152 71),Z4004,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u54 (R u6 Z1921 6) 54),Z2465⟩,⟨⟨Z619,Z3623,Z619,Z619⟩,⟨Z1421,Z4130,Z1421,Z1421⟩,(R u121 Z2106 121),Z2681⟩,⟨⟨Z778,Z3789,Z778,Z778⟩,Z1576,Z2265,(R u120 Z2894 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3052,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z840 u113 113),Z3837,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u1 Z1650 1),Z2304⟩,⟨⟨(R u71 Z312 71),(R u120 Z3307 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z3942,Z1039,Z1039⟩,Z1827,Z2392⟩,⟨⟨Z522,Z3491,Z522,Z522⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4031,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u7 Z1977 7),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z661 70),Z3689,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1462,Z4165,Z1462,Z1462⟩,Z2161,Z2712⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3106 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z3875,Z925,Z925⟩,(R Z1716 u50 50),Z2331⟩,⟨⟨(R u1 Z377 1),Z3337,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3964,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1852,Z2414⟩,⟨⟨Z560,Z3522,Z560,Z560⟩,⟨(R u91 Z1349 91),Z4082,(R u91 Z1349 91),(R u91 Z1349 91)⟩,Z2022,(R Z2615 u59 59)⟩,⟨⟨(R u7 Z697 7),Z3724,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1490,(R Z2196 u59 59),Z2819⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z958,Z3899,Z958,Z958⟩,Z1757,Z2354⟩,⟨⟨Z421,Z3390,Z421,Z421⟩,⟨(R u7 Z1122 7),Z3988,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1892,Z2437⟩,⟨⟨Z599,Z3606,Z599,Z599⟩,⟨(R u32 (R u26 Z1387 26) 32),Z4114,(R u32 (R u26 Z1387 26) 32),(R u32 (R u26 Z1387 26) 32)⟩,(R u57 Z2076 57),Z2655⟩,⟨⟨(R u71 Z732 71),Z3757,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1536 32),Z2253,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3247,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z989,Z3921,Z989,Z989⟩,Z1795,Z2374⟩,⟨⟨(R Z472 u90 90),Z3441,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨Z1158,Z4010,Z1158,Z1158⟩,(R u70 Z1935 70),Z2469⟩,⟨⟨(R Z628 u69 69),Z3633,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1434,Z4135,Z1434,Z1434⟩,Z2117,(R u120 (R u114 Z2685 114) 120)⟩,⟨⟨Z792,Z3795,Z792,Z792⟩,(R u32 Z1588 32),Z2269,(R u120 Z2905 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2910 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z804 1),Z3806,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1599 32),Z2275⟩,⟨⟨(R u7 Z295 7),(R Z3262 u123 123),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1005,Z3928,Z1005,Z1005⟩,Z1800,Z2380⟩,⟨⟨(R Z495 u27 27),Z3458,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u120 Z1193 120),Z4015,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1949 70),Z2477⟩,⟨⟨(R u6 Z635 6),Z3645,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1448,Z4142,Z1448,Z1448⟩,(R (R Z2140 u44 44) u58 58),(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3077 u44 44) u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u114 Z875 114),Z3858,(R u114 Z875 114),(R u114 Z875 114)⟩,(R u65 Z1670 65),Z2315⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3320,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z3951,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1832,Z2398⟩,⟨⟨Z533,Z3503,Z533,Z533⟩,⟨(R u26 Z1274 26),Z4039,(R u26 Z1274 26),(R u26 Z1274 26)⟩,(R u71 Z1994 71),(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3707,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1476 u125 125),(R Z2168 u122 122),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3117 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z933 91),Z3880,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u114 Z1727 114),Z2336⟩,⟨⟨(R u1 Z386 1),Z3372,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1089 70),Z3973,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1874 u5 5),Z2420⟩,⟨⟨Z572,Z3563,Z572,Z572⟩,⟨(R u91 Z1356 91),Z4089,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u120 Z2043 120),Z2626⟩,⟨⟨(R u7 Z706 7),Z3741,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1496 32),Z2209,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3211,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z972,Z3904,Z972,Z972⟩,Z1772,Z2360⟩,⟨⟨(R u26 Z431 26),Z3418,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u7 Z1130 7),Z3995,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1903 u69 69),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z607,Z3615,Z607,Z607⟩,⟨(R u32 Z1392 32),Z4121,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2086,(R u120 (R u114 Z2674 114) 120)⟩,⟨⟨(R u32 Z749 32),Z3762,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1549,Z2258,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2925 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z814,Z3817,Z814,Z814⟩,(R (R u32 Z1611 32) u64 64),Z2283⟩,⟨⟨(R u71 Z301 71),Z3293,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z3934,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1820 u44 44),Z2384⟩,⟨⟨(R u91 Z506 91),Z3472,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1216,Z4022,Z1216,Z1216⟩,(R u7 Z1965 7),Z2483⟩,⟨⟨(R u6 Z644 6),Z3654,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1453,Z4153,Z1453,Z1453⟩,Z2144,Z2700⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3098,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3862,Z898,Z898⟩,(R u65 Z1681 65),Z2324⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3324,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1056 u69 69),Z3957,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1839,Z2406⟩,⟨⟨(R Z552 u44 44),Z3510,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u26 Z1286 26),Z4045,(R u26 Z1286 26),(R u26 Z1286 26)⟩,(R u71 Z2002 71),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R u70 Z679 70),Z3713,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1480 u125 125),Z2183,(R u54 Z2761 54)⟩⟩,⟨⟨⟨Z164,(R u57 Z3124 57),Z164,Z164⟩,⟨(R u91 Z942 91),Z3884,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1741,Z2341⟩,⟨⟨(R u65 Z403 65),Z3378,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1100 70),Z3977,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1880,Z2425⟩,⟨⟨Z577,Z3569,Z577,Z577⟩,⟨(R (R u91 Z1370 91) u123 123),Z4105,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u120 Z2054 120),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z720 71),Z3746,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1516,(R Z2219 u123 123),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3232 u59 59) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z977,Z3912,Z977,Z977⟩,Z1778,Z2365⟩,⟨⟨(R u26 Z440 26),Z3427,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u71 Z1146 71),Z3999,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u54 (R u6 Z1915 6) 54),Z2462⟩,⟨⟨Z613,Z3619,Z613,Z613⟩,⟨(R u91 Z1409 91),Z4126,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u121 Z2100 121),(R u120 Z2678 120)⟩,⟨⟨Z761,Z3784,Z761,Z761⟩,(R u91 Z1572 91),Z2262,(R u120 Z2890 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z830 65),Z3830,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1644 1),Z2301⟩,⟨⟨(R u71 Z309 71),(R u120 Z3301 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z3938,Z1034,Z1034⟩,(R Z1824 u44 44),Z2388⟩,⟨⟨Z513,Z3486,Z513,Z513⟩,⟨(R u57 Z1234 57),Z4027,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1973 7),Z2487⟩,⟨⟨(R u6 Z651 6),Z3661,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1457,Z4159,Z1457,Z1457⟩,Z2154,(R u54 Z2706 54)⟩⟩,⟨⟨⟨Z88,(R (R Z3102 u122 122) u123 123),Z88,Z88⟩,⟨(R Z919 u27 27),Z3868,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1695,(R Z2328 u125 125)⟩,⟨⟨(R u1 Z370 1),Z3331,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),Z3961,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1849,Z2411⟩,⟨⟨Z557,Z3517,Z557,Z557⟩,⟨(R (R u26 Z1293 26) u58 58),Z4079,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,Z2011,Z2600⟩,⟨⟨(R u7 Z691 7),Z3719,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u26 Z1486 26),(R (R Z2193 u44 44) u59 59),Z2806⟩⟩,⟨⟨⟨Z190,(R u54 Z3178 54),Z190,Z190⟩,⟨Z953,Z3896,Z953,Z953⟩,Z1751,Z2346⟩,⟨⟨(R u65 Z411 65),Z3385,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1116 7),Z3981,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1886,Z2433⟩,⟨⟨Z587,Z3593,Z587,Z587⟩,⟨(R (R u91 Z1374 91) u123 123),Z4111,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u57 Z2070 57),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z727 71),Z3753,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1530 u90 90) u96 96),Z2250,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3237 u59 59),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z982,Z3918,Z982,Z982⟩,Z1786,Z2369⟩,⟨⟨Z460,Z3436,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4005,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1923 6),Z2466⟩,⟨⟨Z622,Z3627,Z622,Z622⟩,⟨(R (R Z1427 u90 90) u96 96),Z4131,(R (R Z1427 u90 90) u96 96),(R (R Z1427 u90 90) u96 96)⟩,(R u121 Z2107 121),Z2682⟩,⟨⟨(R Z786 u96 96),Z3791,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u91 Z1578 91),Z2266,(R u120 Z2902 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z845,Z3839,Z845,Z845⟩,(R u1 Z1653 1),Z2306⟩,⟨⟨(R u71 Z313 71),(R Z3313 u96 96),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z3943,Z1041,Z1041⟩,Z1828,Z2393⟩,⟨⟨Z527,Z3495,Z527,Z527⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4034,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1978 7),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z664 70),Z3690,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1465,Z4166,Z1465,Z1465⟩,(R Z2164 u122 122),Z2713⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3110 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z926 91),Z3876,(R u91 Z926 91),(R u91 Z926 91)⟩,(R Z1718 u50 50),Z2332⟩,⟨⟨(R u1 Z379 1),Z3339,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z3967,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1860,Z2415⟩,⟨⟨Z561,Z3524,Z561,Z561⟩,⟨(R u91 Z1350 91),Z4084,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R Z2034 u56 56),(R Z2616 u59 59)⟩,⟨⟨(R u7 Z700 7),Z3733,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1491,Z2198,Z2820⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z960,Z3900,Z960,Z960⟩,Z1760,Z2356⟩,⟨⟨(R u26 Z424 26),Z3412,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u7 Z1124 7),Z3991,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1895,Z2439⟩,⟨⟨(R Z601 u5 5),Z3610,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u32 (R u26 Z1388 26) 32),Z4115,(R u32 (R u26 Z1388 26) 32),(R u32 (R u26 Z1388 26) 32)⟩,(R u57 Z2078 57),Z2656⟩,⟨⟨Z735,Z3758,Z735,Z735⟩,(R u32 Z1537 32),Z2254,Z2843⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3257,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z3922,Z999,Z999⟩,Z1796,Z2376⟩,⟨⟨(R Z473 u90 90),Z3443,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨Z1163,Z4011,Z1163,Z1163⟩,(R u70 Z1938 70),Z2470⟩,⟨⟨(R Z630 u69 69),Z3635,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1436,Z4137,Z1436,Z1436⟩,Z2124,(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨(R u1 Z795 1),Z3799,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1589 32),Z2270,(R u120 (R Z2906 u118 118) 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 (R Z2911 u118 118) 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z806 1),Z3810,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1601 32),Z2276⟩,⟨⟨(R u7 Z296 7),(R (R Z3263 u123 123) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1013,Z3929,Z1013,Z1013⟩,Z1802,Z2381⟩,⟨⟨(R Z500 u27 27),Z3467,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u120 Z1196 120),Z4018,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1952 u118 118),Z2478⟩,⟨⟨(R u6 Z638 6),Z3651,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1450,Z4144,Z1450,Z1450⟩,(R (R Z2141 u44 44) u58 58),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3095,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u114 Z878 114),Z3859,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u65 Z1673 65),Z2317⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3321,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z3952,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1833,Z2399⟩,⟨⟨Z538,Z3505,Z538,Z538⟩,⟨(R u26 Z1275 26),Z4040,(R u26 Z1275 26),(R u26 Z1275 26)⟩,(R u71 Z1997 71),(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3708,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1477 u125 125),(R Z2169 u122 122),(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨Z161,(R u57 Z3118 57),Z161,Z161⟩,⟨(R u91 Z935 91),Z3881,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u114 Z1731 114),Z2337⟩,⟨⟨(R u65 Z396 65),Z3373,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z3974,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1875 u5 5),Z2421⟩,⟨⟨Z574,Z3564,Z574,Z574⟩,⟨(R u91 Z1360 91),Z4102,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u120 Z2045 120),Z2627⟩,⟨⟨Z709,Z3742,Z709,Z709⟩,(R u32 Z1497 32),Z2211,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3225,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z973,Z3905,Z973,Z973⟩,Z1774,Z2361⟩,⟨⟨(R u26 Z433 26),Z3422,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u71 Z1139 71),Z3996,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1905,(R Z2459 u64 64)⟩,⟨⟨Z609,Z3616,Z609,Z609⟩,⟨(R u32 Z1393 32),Z4122,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u121 Z2093 121),(R u114 Z2675 114)⟩,⟨⟨(R u32 Z751 32),Z3763,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1550,Z2259,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2926 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z3823,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 Z1612 32) u64 64),Z2289⟩,⟨⟨(R u71 Z302 71),(R u120 Z3295 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z3935,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1821 u44 44),Z2385⟩,⟨⟨Z507,Z3475,Z507,Z507⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4023,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R u7 Z1967 7),Z2484⟩,⟨⟨(R u6 Z647 6),Z3656,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1454,Z4155,Z1454,Z1454⟩,Z2145,(R u54 Z2701 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3099 u122 122) u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z3863,Z902,Z902⟩,(R u65 Z1684 65),(R Z2325 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3325,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z3958,Z1057,Z1057⟩,Z1846,Z2408⟩,⟨⟨(R Z553 u44 44),Z3512,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u26 Z1290 26),Z4046,(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R u71 Z2003 71),(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨Z682,Z3715,Z682,Z682⟩,Z1481,Z2188,(R u54 Z2762 54)⟩⟩,⟨⟨⟨Z187,Z3158,Z187,Z187⟩,⟨Z947,Z3885,Z947,Z947⟩,Z1746,Z2342⟩,⟨⟨(R u65 Z405 65),Z3380,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1105 u118 118),Z3978,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1881,Z2427⟩,⟨⟨Z578,Z3570,Z578,Z578⟩,⟨(R (R u91 Z1371 91) u123 123),Z4107,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,Z2059,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z721 71),Z3749,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1517,(R Z2220 u123 123),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3233 u59 59) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z978,Z3915,Z978,Z978⟩,Z1780,Z2366⟩,⟨⟨Z443,Z3432,Z443,Z443⟩,⟨(R u71 Z1148 71),Z4000,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1918 6),Z2463⟩,⟨⟨Z616,Z3620,Z616,Z616⟩,⟨(R u91 Z1410 91),Z4127,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u121 Z2102 121),(R u120 Z2679 120)⟩,⟨⟨Z769,Z3786,Z769,Z769⟩,(R u91 Z1573 91),Z2263,(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z2944 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z832 65),Z3833,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1647 1),Z2302⟩,⟨⟨(R u71 Z310 71),Z3302,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z3940,Z1035,Z1035⟩,(R Z1825 u44 44),Z2389⟩,⟨⟨(R u91 Z516 91),Z3488,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u57 Z1235 57),Z4029,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1974 7),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z653 6),Z3663,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1459,Z4160,Z1459,Z1459⟩,Z2156,(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3103 u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z922 u27 27),Z3873,(R Z922 u27 27),(R Z922 u27 27)⟩,Z1698,Z2329⟩,⟨⟨(R u1 Z373 1),Z3333,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3962,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1850,Z2412⟩,⟨⟨Z558,Z3519,Z558,Z558⟩,⟨(R (R u26 Z1294 26) u58 58),Z4080,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,Z2013,Z2606⟩,⟨⟨(R u7 Z694 7),Z3721,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u26 Z1487 26),(R (R Z2194 u44 44) u59 59),Z2817⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3181 u58 58) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z954,Z3897,Z954,Z954⟩,Z1752,Z2348⟩,⟨⟨(R u65 Z412 65),Z3386,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1118 7),Z3982,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1889,Z2434⟩,⟨⟨Z590,Z3595,Z590,Z590⟩,⟨Z1375,Z4112,Z1375,Z1375⟩,(R u57 Z2072 57),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z729 71),Z3754,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1533 u90 90) u96 96),Z2251,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3245,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z3919,Z986,Z986⟩,Z1789,Z2371⟩,⟨⟨(R Z468 u90 90),Z3437,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u71 Z1155 71),Z4006,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u54 (R u6 Z1924 6) 54),Z2467⟩,⟨⟨Z625,Z3629,Z625,Z625⟩,⟨Z1428,Z4132,Z1428,Z1428⟩,(R u121 Z2109 121),Z2683⟩,⟨⟨(R Z789 u96 96),Z3792,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u91 Z1579 91),Z2267,(R u120 Z2903 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z847 26),Z3840,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u1 Z1655 1),Z2307⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3317,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z3944,Z1043,Z1043⟩,Z1829,Z2394⟩,⟨⟨Z528,Z3498,Z528,Z528⟩,⟨(R u121 Z1260 121),Z4036,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1988 71),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z667 70),Z3696,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1466,Z4167,Z1466,Z1466⟩,Z2165,Z2726⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3111 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z3877,Z928,Z928⟩,Z1721,Z2333⟩,⟨⟨(R u1 Z382 1),Z3341,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3968,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1864,Z2416⟩,⟨⟨Z563,Z3545,Z563,Z563⟩,⟨(R u91 Z1351 91),Z4085,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R Z2035 u56 56),(R Z2618 u59 59)⟩,⟨⟨(R u7 Z701 7),Z3735,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 (R u26 Z1492 26) 32),Z2200,Z2821⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3207 u122 122) u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z963,Z3901,Z963,Z963⟩,Z1763,Z2357⟩,⟨⟨Z425,Z3413,Z425,Z425⟩,⟨(R u7 Z1126 7),Z3992,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1900 u69 69),Z2444⟩,⟨⟨(R Z602 u5 5),Z3611,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u26 Z1389 26),Z4117,(R u26 Z1389 26),(R u26 Z1389 26)⟩,(R u57 Z2080 57),Z2657⟩,⟨⟨Z739,Z3759,Z739,Z739⟩,(R u32 Z1538 32),Z2255,Z2844⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3258 u123 123) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,Z3923,Z1000,Z1000⟩,Z1797,Z2377⟩,⟨⟨Z474,Z3445,Z474,Z474⟩,⟨(R u32 Z1168 32),Z4012,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1940 70),Z2472⟩,⟨⟨(R Z631 u69 69),Z3639,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1440,Z4138,Z1440,Z1440⟩,Z2126,(R u114 Z2687 114)⟩,⟨⟨(R u1 Z798 1),Z3801,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1590 32),Z2271,(R u120 (R Z2907 u118 118) 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2923 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z809 1),Z3811,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R u32 Z1609 32) u64 64),Z2278⟩,⟨⟨(R u7 Z297 7),Z3291,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1019,Z3930,Z1019,Z1019⟩,Z1805,Z2382⟩,⟨⟨(R u91 Z503 91),Z3469,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u120 Z1202 120),Z4020,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1958,Z2480⟩,⟨⟨(R u6 Z641 6),Z3652,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1451,Z4145,Z1451,Z1451⟩,(R Z2142 u58 58),(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3096,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u114 Z884 114),Z3860,(R u114 Z884 114),(R u114 Z884 114)⟩,(R u65 Z1675 65),Z2320⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3322,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1054 u69 69),Z3955,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1836,Z2401⟩,⟨⟨(R Z550 u44 44),Z3508,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u26 Z1280 26),Z4042,(R u26 Z1280 26),(R u26 Z1280 26)⟩,(R u71 Z1999 71),(R (R u114 (R Z2590 u113 113) 114) u118 118)⟩,⟨⟨(R u70 Z676 70),Z3710,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1478 u125 125),Z2170,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨Z162,(R u57 Z3122 57),Z162,Z162⟩,⟨Z937,Z3882,Z937,Z937⟩,(R u114 Z1733 114),Z2339⟩,⟨⟨(R u65 Z399 65),Z3375,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z3975,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1876 u5 5),Z2422⟩,⟨⟨Z575,Z3566,Z575,Z575⟩,⟨(R u91 Z1362 91),Z4103,(R u91 Z1362 91),(R u91 Z1362 91)⟩,Z2048,Z2630⟩,⟨⟨(R u71 Z714 71),Z3743,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u26 Z1499 26),Z2214,(R Z2831 u56 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3226,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z975,Z3906,Z975,Z975⟩,Z1775,Z2362⟩,⟨⟨Z434,Z3424,Z434,Z434⟩,⟨(R u71 Z1142 71),Z3997,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1909 6),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z610,Z3617,Z610,Z610⟩,⟨(R u32 Z1394 32),Z4123,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u121 Z2096 121),(R u114 Z2676 114)⟩,⟨⟨(R u32 Z755 32),Z3771,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1560 u27 27),Z2260,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2927 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z3824,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 Z1613 32) u64 64),Z2297⟩,⟨⟨(R u71 Z303 71),Z3296,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1028 u5 5),Z3936,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1822,Z2386⟩,⟨⟨(R u91 Z510 91),Z3477,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4024,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,(R u7 Z1968 7),Z2485⟩,⟨⟨(R u6 Z648 6),Z3658,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1455,Z4156,Z1455,Z1455⟩,Z2148,(R u54 Z2703 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3100 u122 122) u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,Z3864,Z905,Z905⟩,(R Z1687 u113 113),(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3327,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1060 6),Z3959,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1847,Z2409⟩,⟨⟨Z554,Z3514,Z554,Z554⟩,⟨(R (R u26 Z1291 26) u58 58),Z4047,(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,(R u71 Z2004 71),Z2594⟩,⟨⟨Z686,Z3716,Z686,Z686⟩,(R u32 (R u26 Z1482 26) 32),(R (R Z2191 u44 44) u59 59),(R (R u54 (R Z2776 u50 50) 54) u56 56)⟩⟩,⟨⟨⟨Z188,(R u54 Z3166 54),Z188,Z188⟩,⟨Z951,Z3886,Z951,Z951⟩,Z1748,Z2343⟩,⟨⟨(R u65 Z408 65),Z3382,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1110,Z3979,Z1110,Z1110⟩,Z1883,Z2430⟩,⟨⟨Z579,Z3589,Z579,Z579⟩,⟨(R (R u91 Z1372 91) u123 123),Z4108,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,Z2064,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z723 71),Z3750,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1528 u90 90) u96 96),(R Z2221 u123 123),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3234 u59 59) u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z979,Z3916,Z979,Z979⟩,Z1783,Z2367⟩,⟨⟨Z451,Z3433,Z451,Z451⟩,⟨(R u71 Z1150 71),Z4003,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1920 6),Z2464⟩,⟨⟨Z618,Z3621,Z618,Z618⟩,⟨(R u91 Z1411 91),Z4129,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u121 Z2104 121),(R u120 Z2680 120)⟩,⟨⟨Z772,Z3787,Z772,Z772⟩,Z1575,Z2264,(R u120 Z2893 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z835 65),Z3835,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1649 1),Z2303⟩,⟨⟨(R u71 Z311 71),(R u120 Z3304 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z3941,Z1037,Z1037⟩,Z1826,Z2390⟩,⟨⟨(R u91 Z519 91),Z3489,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4030,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u7 Z1976 7),(R u57 Z2502 57)⟩,⟨⟨Z656,Z3670,Z656,Z656⟩,⟨Z1460,Z4161,Z1460,Z1460⟩,Z2158,(R u54 Z2710 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3104 u122 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z924 u27 27),Z3874,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1704,Z2330⟩,⟨⟨(R u1 Z376 1),Z3335,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z3963,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1851,Z2413⟩,⟨⟨Z559,Z3521,Z559,Z559⟩,⟨(R (R u26 Z1295 26) u58 58),Z4081,(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,Z2016,Z2613⟩,⟨⟨(R u7 Z695 7),Z3722,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u26 Z1488 26),(R (R Z2195 u44 44) u59 59),Z2818⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3200,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z957,Z3898,Z957,Z957⟩,Z1754,Z2351⟩,⟨⟨Z417,Z3388,Z417,Z417⟩,⟨(R u7 Z1120 7),Z3987,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1890,Z2435⟩,⟨⟨Z596,Z3596,Z596,Z596⟩,⟨(R u32 (R u26 Z1386 26) 32),Z4113,(R u32 (R u26 Z1386 26) 32),(R u32 (R u26 Z1386 26) 32)⟩,(R u57 Z2074 57),Z2647⟩,⟨⟨(R u71 Z730 71),Z3756,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1534,Z2252,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3246,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z988,Z3920,Z988,Z988⟩,Z1794,Z2372⟩,⟨⟨(R Z471 u90 90),Z3439,(R Z471 u90 90),(R Z471 u90 90)⟩,⟨(R u71 Z1156 71),Z4009,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u54 (R u6 Z1925 6) 54),Z2468⟩,⟨⟨(R Z627 u69 69),Z3632,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1431,Z4134,Z1431,Z1431⟩,Z2112,(R u120 (R u114 Z2684 114) 120)⟩,⟨⟨(R Z790 u96 96),Z3794,(R Z790 u96 96),(R Z790 u96 96)⟩,(R Z1584 u96 96),Z2268,(R u120 Z2904 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u26 Z856 26),Z3841,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u1 Z1656 1),Z2309⟩,⟨⟨Z315,Z3318,Z315,Z315⟩,⟨Z1045,Z3945,Z1045,Z1045⟩,Z1830,Z2395⟩,⟨⟨Z529,Z3500,Z529,Z529⟩,⟨(R u121 Z1261 121),Z4037,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1991 71),(R Z2511 u50 50)⟩,⟨⟨(R u70 Z668 70),Z3697,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1468,(R Z2166 u122 122),Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3112 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z929 91),Z3878,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u114 Z1722 114),Z2334⟩,⟨⟨(R u1 Z383 1),Z3351,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3969,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1866,Z2418⟩,⟨⟨Z567,Z3546,Z567,Z567⟩,⟨(R u91 Z1353 91),Z4087,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u120 Z2040 120),(R Z2619 u59 59)⟩,⟨⟨(R u7 Z703 7),Z3737,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 (R u26 Z1493 26) 32),Z2201,Z2823⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z964,Z3902,Z964,Z964⟩,Z1768,Z2358⟩,⟨⟨(R u26 Z427 26),Z3415,(R u26 Z427 26),(R u26 Z427 26)⟩,⟨(R u7 Z1127 7),Z3993,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1901 u69 69),Z2450⟩,⟨⟨(R Z605 u5 5),Z3613,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨(R u26 Z1390 26),Z4118,(R u26 Z1390 26),(R u26 Z1390 26)⟩,(R u57 Z2081 57),Z2667⟩,⟨⟨(R u32 Z745 32),Z3760,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1543 32),Z2256,Z2845⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R Z3259 u123 123) u125 125),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1002,Z3924,Z1002,Z1002⟩,Z1798,Z2378⟩,⟨⟨Z478,Z3446,Z478,Z478⟩,⟨(R u32 Z1174 32),Z4013,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1944 70),Z2473⟩,⟨⟨(R Z632 u69 69),Z3641,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1442,Z4139,Z1442,Z1442⟩,Z2135,(R u114 Z2688 114)⟩,⟨⟨(R u1 Z800 1),Z3803,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1593 32),Z2273,(R u120 (R Z2908 u118 118) 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
