import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 811059) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 13422862408) (lf 55528357437477) (lf 55528357437477)) (lf 17114325167) (lf 122610379350171)) (node (node (lf 1302663) (lf 3416479) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 14630920282) (lf 102816082665643) (lf 102816082665643)) (lf 118211393151171) (lf 9371950412022486253726)) (node (node (lf 10268893331) (lf 3162419) (lf 10268893331) (lf 10268893331)) (node (lf 3557187619) (lf 128656283091016) (lf 3557187619) (lf 3557187619)) (lf 14027432133) (lf 1612349146651181126)) (node (node (lf 85837127663781805736280084) (lf 3514795) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614280857) (lf 12544200348022960848916) (lf 13429788191944442740780))) (node (node (node (lf 1089541) (lf 1153058409375531192) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 16912523388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13356277955) (lf 68725718605853)) (node (node (lf 1204243) (lf 3293455) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 109961363914776) (lf 3288703013) (lf 3288703013)) (lf 119310502125765) (lf 1153043565163249824)) (node (node (lf 10330428896601853558792) (lf 3375425) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339638579237) (lf 16644751446) (lf 31339638579237) (lf 31339638579237)) (lf 14027448523) (lf 136904835916005)) (node (node (lf 4228112411) (lf 3441003) (lf 4228112411) (lf 4228112411)) (lf 105015911276699) (lf 1540282755446358086) (lf 139104127590573))) (node (node (node (lf 1368199) (lf 69826438225983) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 14227767303) (lf 127005338427555) (lf 127005338427555)) (lf 55531042054213) (lf 14832803997)) (node (node (lf 14161240211) (lf 3162395) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488486564) (lf 125355600674856) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979623499) (lf 15772459235)) (node (node (lf 7969822186296669536392) (lf 3424585) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916265447573) (lf 138553901154406) (lf 103916265447573) (lf 103916265447573)) (lf 1712335) (lf 16712016041)) (node (node (lf 8191210140627843104918) (lf 3219847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 14564384981) (lf 16040911055))) (node (node (node (lf 1286277) (lf 17249067257) (lf 1286277) (lf 1286277)) (node (lf 101716705222821) (lf 17046757502) (lf 101716705222821) (lf 101716705222821)) (lf 8412670172896167501956) (lf 14967070935)) (node (node (lf 117108525670547) (lf 3375401) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 139650057355316) (lf 12819226795) (lf 12819226795)) (lf 981897982156300482) (lf 13134568224772871192612)) (node (node (lf 102815008776339) (lf 3359063) (lf 102815008776339) (lf 102815008776339)) (lf 101167016493206) (lf 14698586323) (lf 131407411765419)) (node (node (lf 3422904355) (lf 1105925) (lf 3422904355) (lf 3422904355)) (lf 1135011022429913260) (lf 16711885001) (lf 17248936145)))) (node (node (node (node (lf 548899) (lf 1859763) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 14362386518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228358177) (lf 122610245001371)) (node (node (lf 1695903) (lf 3547567) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 15436226662) (lf 129205167038635) (lf 129205167038635)) (lf 7896134315035445444742) (lf 14967087265)) (node (node (lf 14429659287) (lf 3375413) (lf 14429659287) (lf 14429659287)) (node (lf 11289668610479358230546) (lf 117661971955796) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 15906480325) (lf 13208364209366475784230)) (node (node (lf 14832345243) (lf 3424613) (lf 14832345243) (lf 14832345243)) (lf 34638710399019) (lf 121510330785989) (lf 15906726061))) (node (node (node (lf 565253) (lf 208915598770236) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 1105937) (lf 1368103) (lf 1368103)) (lf 13624729795) (lf 12839492372788972978204)) (node (node (lf 5570207763) (lf 3227925) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 125354526933016) (lf 7315365933) (lf 7315365933)) (lf 128107668906183) (lf 1859683)) (node (node (lf 101715094462613) (lf 3522881) (lf 101715094462613) (lf 101715094462613)) (node (lf 29140480991253) (lf 126458467762266) (lf 29140480991253) (lf 29140480991253)) (lf 13893198023) (lf 15638257865)) (node (node (lf 6375858207) (lf 3285391) (lf 6375858207) (lf 6375858207)) (lf 855787295844155546) (lf 12617996332616565440534) (lf 61030076833871))) (node (node (node (lf 6198790635083801870468) (lf 1720444884026638398) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 14630469639) (lf 1384489) (lf 1384489)) (lf 125907571876035) (lf 139103053717661)) (node (node (lf 46730922074131) (lf 3522845) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 138549740404776) (lf 7449485359) (lf 7449485359)) (lf 12175256455500821782594) (lf 15504007363)) (node (node (lf 50031738724379) (lf 3195211) (lf 50031738724379) (lf 50031738724379)) (node (lf 828761849185206420) (lf 139653681234026) (lf 828761849185206420) (lf 828761849185206420)) (lf 1712329) (lf 1925227)) (node (node (lf 10625473221738958618640) (lf 3441021) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8389107757) (lf 14564384969) (lf 131407411994831))) (node (node (node (lf 1679517) (lf 2105597) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 11275477032) (lf 128105521225897) (lf 128105521225897)) (lf 47834058006599) (lf 14967038159)) (node (node (lf 117110136316053) (lf 3506473) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 119859250413626) (lf 16040583343) (lf 16040583343)) (lf 5167996997) (lf 128108474425509)) (node (node (lf 837756402579759250) (lf 3490135) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639465) (lf 14430134467) (lf 1071986469458493610)) (node (node (lf 12013838499) (lf 1187845) (lf 12013838499) (lf 12013838499)) (lf 1564735) (lf 9150562459341049888920) (lf 17248919729)))) (node (node (node (node (lf 1597573) (lf 141303956185273) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 15301910628) (lf 99517413499043) (lf 99517413499043)) (lf 1441185969646010416) (lf 999920078253801626)) (node (node (lf 139273) (lf 3244301) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 2031761) (lf 129205167022243) (lf 129205167022243)) (lf 8486466157489704943750) (lf 17248805073)) (node (node (lf 14429708439) (lf 3506485) (lf 14429708439) (lf 14429708439)) (node (lf 12148170899) (lf 128657088397396) (lf 12148170899) (lf 12148170899)) (lf 5436465223) (lf 131407143526599)) (node (node (lf 12684861589) (lf 3359079) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051498) (lf 121510330671253) (lf 139104127639757))) (node (node (node (lf 1613957) (lf 139104127525053) (lf 1613957) (lf 1613957)) (node (lf 10847144907794593103878) (lf 11274616839) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 15235375299) (lf 14832853149)) (node (node (lf 10134659219) (lf 3227927) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 138548666662936) (lf 12684992683) (lf 12684992683)) (lf 128107668971721) (lf 6778806307)) (node (node (lf 119307280507017) (lf 3424579) (lf 119307280507017) (lf 119307280507017)) (node (lf 11363464596172608782372) (lf 139652607492186) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040714439) (lf 128108608430249)) (node (node (lf 12819112095) (lf 3391859) (lf 12819112095) (lf 12819112095)) (lf 4094124085) (lf 122610110881943) (lf 69826438291535))) (node (node (node (lf 368657) (lf 140754603065534) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 15435874311) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 117111747322053) (lf 69825364451415)) (node (node (lf 46731190542357) (lf 3277089) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 116560312827956) (lf 7449468967) (lf 7449468967)) (lf 129206509478091) (lf 8634112179769926238370)) (node (node (lf 10404224882845128286226) (lf 3211601) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416606375) (lf 5704933443) (lf 59930565173323)) (node (node (lf 10805813401) (lf 3359103) (lf 10805813401) (lf 10805813401)) (lf 103916399665325) (lf 119311441666201) (lf 140203773452463))) (node (node (node (lf 385041) (lf 3195139) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 12483436602) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687883331) (lf 17114587295)) (node (node (lf 7822230220957683957892) (lf 3244331) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288703017) (lf 16644522042) (lf 3288703017) (lf 3288703017)) (lf 7315529805) (lf 128108474179749)) (node (node (lf 1946378261) (lf 3440987) (lf 1946378261) (lf 1946378261)) (lf 12416622761) (lf 8043744303020015894674) (lf 68726792478821)) (node (node (lf 15235080355) (lf 10201636888) (lf 15235080355) (lf 15235080355)) (lf 8523341855) (lf 52232909905995) (lf 15638077617)))) (node (node (node (node (lf 1335443) (lf 140754200363192) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 15704563818) (lf 125905692598437) (lf 125905692598437)) (lf 1441184869865881632) (lf 51133398294605)) (node (node (lf 1187977) (lf 3162383) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 17046839422) (lf 1417261) (lf 1417261)) (lf 1477220814650114056) (lf 17248788641)) (node (node (lf 13745439023113) (lf 3440955) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824099) (lf 119861129461846) (lf 12550824099) (lf 12550824099)) (lf 7449731147) (lf 1044962122311188646)) (node (node (lf 1302559) (lf 3506535) (lf 1302559) (lf 1302559)) (lf 11584834533905444192282) (lf 972894631594852500) (lf 15906676909))) (node (node (node (lf 319495) (lf 1153060608667254972) (lf 319495) (lf 319495)) (node (lf 11745435815) (lf 12482723847) (lf 11745435815) (lf 11745435815)) (lf 55530236715075) (lf 139103053766861)) (node (node (lf 10403111059) (lf 3424537) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 109962437656616) (lf 15906250925) (lf 15906250925)) (lf 8560262138234951729288) (lf 7181459523)) (node (node (lf 101715631349897) (lf 3342661) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363464596172608667668) (lf 138553766936676) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1513254010252525584) (lf 136904835899593)) (node (node (lf 14966579355) (lf 3539315) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 999917878962176150) (lf 17114718443))) (node (node (node (lf 9887797121271134814212) (lf 141304359002361) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824421) (lf 2031623) (lf 97318121824421) (lf 97318121824421)) (lf 7822338331541218279556) (lf 69825364418639)) (node (node (lf 83418980732527781374738436) (lf 3162407) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 126455917625396) (lf 11879702695) (lf 11879702695)) (lf 120410416439491) (lf 59930162274341)) (node (node (lf 120407194837147) (lf 3424597) (lf 120407194837147) (lf 120407194837147)) (lf 12819259543) (lf 5839151123) (lf 13355938164705535475754)) (node (node (lf 2885984291) (lf 3473791) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 14564368537) (lf 16040960209))) (node (node (node (lf 9961593105864873607174) (lf 3260675) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 14228267092) (lf 58827831894059) (lf 58827831894059)) (lf 127007083520195) (lf 140202699612367)) (node (node (lf 47830836387863) (lf 3522863) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879686313) (lf 117661166649416) (lf 11879686313) (lf 11879686313)) (lf 14027432139) (lf 1044961022799544484)) (node (node (lf 6241394717) (lf 3342685) (lf 6241394717) (lf 6241394717)) (lf 16711622825) (lf 51132995510293) (lf 68726792478765)) (node (node (lf 29139809902627) (lf 12080685108) (lf 29139809902627) (lf 29139809902627)) (lf 12819325087) (lf 12765570287955624935450) (lf 1153052362329948336))))) (node (node (node (node (node (lf 286725) (lf 679987) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 14227767301) (lf 55528894308389) (lf 55528894308389)) (lf 17114325151) (lf 121510733439131)) (node (node (lf 1433735) (lf 3449251) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 15301640209) (lf 129204361732267) (lf 129204361732267)) (lf 127007486173379) (lf 14967087321)) (node (node (lf 118207768879251) (lf 3195187) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187603) (lf 16644636744) (lf 3557187603) (lf 3557187603)) (lf 14832771277) (lf 1612349146651181094)) (node (node (lf 10805813403) (lf 3342691) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 1531274456545656852) (lf 15906726117))) (node (node (node (lf 73733) (lf 2072701) (lf 73733) (lf 73733)) (node (lf 8412526037914533249156) (lf 17046683653) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13624713411) (lf 68725718556749)) (node (node (lf 1543675923) (lf 3326223) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 116558433779736) (lf 7315267629) (lf 7315267629)) (lf 128106595147973) (lf 1153043565163184288)) (node (node (lf 10330428900450345598984) (lf 3408193) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339638579221) (lf 138552827412566) (lf 31339638579221) (lf 31339638579221)) (lf 14027448519) (lf 128108608659657)) (node (node (lf 6375596059) (lf 3457387) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 1540282755446358038) (lf 9298226494919463764140))) (node (node (node (lf 1630343) (lf 210015244632158) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 14228185172) (lf 15503515811) (lf 15503515811)) (lf 55531042086981) (lf 16980353229)) (node (node (lf 7748434236364146507923) (lf 3195163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 126455112319016) (lf 1433647) (lf 1433647)) (lf 50033081278531) (lf 15369789635)) (node (node (lf 7969822190145161576584) (lf 3457353) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103915996881045) (lf 139653412798566) (lf 103915996881045) (lf 103915996881045)) (lf 14027432137) (lf 15638012073)) (node (node (lf 1318945) (lf 3375485) (lf 1318945) (lf 1318945)) (lf 4094074925) (lf 119311441764553) (lf 16040911023))) (node (node (node (lf 1417349) (lf 2105599) (lf 1417349) (lf 1417349)) (node (lf 128104984289445) (lf 10200743953) (lf 128104984289445) (lf 128104984289445)) (lf 1630279) (lf 14967070927)) (node (node (lf 117110136283283) (lf 3408169) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 109963645616186) (lf 16040452267) (lf 16040452267)) (lf 1053955576194228418) (lf 1603340847750348836)) (node (node (lf 120407194820755) (lf 3408215) (lf 120407194820755) (lf 120407194820755)) (lf 104465954029718) (lf 14295916739) (lf 129207851638955)) (node (node (lf 6644129827) (lf 1089543) (lf 6644129827) (lf 6644129827)) (lf 1135011022429913244) (lf 14564270233) (lf 17248919785)))) (node (node (node (node (lf 9518817198302440767492) (lf 1728691) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 14630469637) (lf 95119098552483) (lf 95119098552483)) (lf 4228259873) (lf 999920078253867210)) (node (node (lf 1695919) (lf 3383707) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 15704342545) (lf 102816082649251) (lf 102816082649251)) (lf 8486430125394151096454) (lf 14967054545)) (node (node (lf 10671546515) (lf 3391797) (lf 10671546515) (lf 10671546515)) (node (lf 1482931) (lf 119860995244116) (lf 1482931) (lf 1482931)) (lf 15906611405) (lf 128108608643239)) (node (node (lf 10805813397) (lf 3457381) (lf 10805813397) (lf 10805813397)) (lf 34638710399003) (lf 121510599237829) (lf 139104127639781))) (node (node (node (lf 1122437) (lf 208915598639164) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 1187975) (lf 56627600613411) (lf 56627600613411)) (lf 14161600707) (lf 14832853205)) (node (node (lf 3422740499) (lf 3277077) (lf 3422740499) (lf 3422740499)) (node (lf 90673421238059478307651620) (lf 126454038577176) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 119311039013061) (lf 6913040483)) (node (node (lf 119307280507029) (lf 3547567) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538930286629) (lf 128657491050586) (lf 33538930286629) (lf 33538930286629)) (lf 14966972619) (lf 15638257833)) (node (node (lf 86441664369572614550798358) (lf 3309935) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 846779546229620890) (lf 122610110882003) (lf 61030076833839))) (node (node (node (lf 7379382255801213173892) (lf 1720444884026638398) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 14630838362) (lf 26940786663461) (lf 26940786663461)) (lf 117111747289283) (lf 9298154428528259072156)) (node (node (lf 29139004465171) (lf 3490079) (lf 29139004465171) (lf 29139004465171)) (node (lf 3154468903) (lf 139649252048936) (lf 3154468903) (lf 3154468903)) (lf 12175328513094859710530) (lf 15504007331)) (node (node (lf 50029859659795) (lf 3293515) (lf 50029859659795) (lf 50029859659795)) (node (lf 846776247694688404) (lf 16913465468) (lf 846776247694688404) (lf 846776247694688404)) (lf 1728595) (lf 61030211084387)) (node (node (lf 88521357631641) (lf 3473789) (lf 88521357631641) (lf 88521357631641)) (lf 8389107741) (lf 16711885015) (lf 131407411994799))) (node (node (node (lf 1679533) (lf 2105593) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 12080021521) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630151028807) (lf 17114587351)) (node (node (lf 117110136348821) (lf 3522857) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 125356808634426) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241755211) (lf 130307497681093)) (node (node (lf 981871590655615122) (lf 3539287) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825639449) (lf 14430134419) (lf 1062978719843958954)) (node (node (lf 15235063971) (lf 1089553) (lf 15235063971) (lf 15235063971)) (lf 4228341791) (lf 1794139) (lf 15906513073)))) (node (node (node (node (lf 1204359) (lf 141303956054201) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 15435874309) (lf 125905692565667) (lf 125905692565667)) (lf 1441185969646010400) (lf 990912328639266970)) (node (node (lf 270353) (lf 3260685) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 16912449553) (lf 837765199746654370) (lf 837765199746654370)) (lf 1646665) (lf 14832836817)) (node (node (lf 7895918115861830975622) (lf 3522869) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1532083) (lf 16644735060) (lf 1532083) (lf 1532083)) (lf 6376005711) (lf 131407143297191)) (node (node (lf 14832345237) (lf 3408231) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051482) (lf 990910679573217476) (lf 139104127639725))) (node (node (node (lf 1105927) (lf 140754468831452) (lf 1105927) (lf 1105927)) (node (lf 96218610196643) (lf 11275395112) (lf 96218610196643) (lf 96218610196643)) (lf 8338874188302428700867) (lf 121510733455565)) (node (node (lf 10403094675) (lf 3277079) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 139648178307096) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443769540) (lf 7181492323)) (node (node (lf 88520954912905) (lf 3457347) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363464596172608782356) (lf 126459138850916) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040845519) (lf 16712016101)) (node (node (lf 14966595743) (lf 3424627) (lf 14966595743) (lf 14966595743)) (lf 4094124077) (lf 122609976631447) (lf 69826438291503))) (node (node (node (lf 630801) (lf 140754602934462) (lf 630801) (lf 630801)) (node (lf 10920724715757726105608) (lf 15436144742) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 125907840344261) (lf 52232909938719)) (node (node (lf 46732801155093) (lf 3178789) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 117659824472116) (lf 7449600047) (lf 7449600047)) (lf 120410282221763) (lf 1876069)) (node (node (lf 10404368998033204142098) (lf 3342673) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416606359) (lf 5704933395) (lf 59930565173291)) (node (node (lf 725166411895472272) (lf 3383707) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916399665309) (lf 136903762043033) (lf 9372022478413690945710))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 13422362641) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687948871) (lf 122610245099727)) (node (node (lf 7822230220957885309060) (lf 3260715) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11215841098488869093392) (lf 138550948364346) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6241755205) (lf 130307497435301)) (node (node (lf 4093878299) (lf 3490139) (lf 4093878299) (lf 4093878299)) (lf 12416622745) (lf 1744981) (lf 59930565189709)) (node (node (lf 15235113123) (lf 11274616837) (lf 15235113123) (lf 15235113123)) (lf 69823216705583) (lf 52232909840411) (lf 1153052362330144976)))) (node (node (node (node (lf 1597587) (lf 140754200232120) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 2031621) (lf 125906229469349) (lf 125906229469349)) (lf 1597507) (lf 68725718605909)) (node (node (lf 1319057) (lf 3211535) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 92369177608216) (lf 3020251173) (lf 3020251173)) (lf 1477224663142154248) (lf 17248755921)) (node (node (lf 18143619768329) (lf 3506491) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824083) (lf 125358687682646) (lf 12550824083) (lf 12550824083)) (lf 6375989319) (lf 1071984270166769830)) (node (node (lf 4228128799) (lf 3539303) (lf 4228128799) (lf 4228128799)) (lf 105016045559963) (lf 990909030104334484) (lf 16980484301))) (node (node (node (lf 581639) (lf 139104060407996) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 12483354682) (lf 127005338443943) (lf 127005338443943)) (lf 55531042021443) (lf 139103053766813)) (node (node (lf 12013723795) (lf 3473689) (lf 12013723795) (lf 12013723795)) (node (lf 12684992677) (lf 116559507521576) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443769480) (lf 7181459491)) (node (node (lf 6789122479188201341064) (lf 3227975) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916265447603) (lf 139653278580836) (lf 103916265447603) (lf 103916265447603)) (lf 114912858317001) (lf 136904835899561)) (node (node (lf 12819095703) (lf 3252619) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 972895731106496662) (lf 16040943823))) (node (node (node (lf 1286289) (lf 17249067261) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 2031751) (lf 128104447402149) (lf 128104447402149)) (lf 8412634141899923931268) (lf 69825364418591)) (node (node (lf 99516071190675) (lf 3211559) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 128654940913716) (lf 12819243183) (lf 12819243183)) (lf 129206509461699) (lf 1603340847750594628)) (node (node (lf 102814874558611) (lf 3473749) (lf 102814874558611) (lf 102814874558611)) (lf 12819161239) (lf 6107586627) (lf 13355938164155175485482)) (node (node (lf 3422855203) (lf 3506559) (lf 3422855203) (lf 3422855203)) (lf 139100905971885) (lf 136903762026697) (lf 17248936169))) (node (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 14362001425) (lf 58827831861283) (lf 58827831861283)) (lf 118211393167559) (lf 140202699612319)) (node (node (lf 47830836371475) (lf 3178801) (lf 47830836371475) (lf 47830836371475)) (node (lf 797232803100295312) (lf 119860189937736) (lf 797232803100295312) (lf 797232803100295312)) (lf 13758980293) (lf 1062975421309026468)) (node (node (lf 4093878293) (lf 3277151) (lf 4093878293) (lf 4093878293)) (lf 16711622809) (lf 1531274456545771588) (lf 68726792429645)) (node (node (lf 55528088969251) (lf 12482723845) (lf 55528088969251) (lf 55528088969251)) (lf 17114325179) (lf 12765561280206010400794) (lf 1153052362061512880))))) (node (node (node (node (node (lf 286739) (lf 203416228479026) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 14228168788) (lf 55528894341157) (lf 55528894341157)) (lf 1144019321196232862) (lf 121510733373595)) (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 15302008932) (lf 102815948431523) (lf 102815948431523)) (lf 127008023044291) (lf 14967087313)) (node (node (lf 10671562903) (lf 3227955) (lf 10671562903) (lf 10671562903)) (node (lf 3959840803) (lf 138551887888456) (lf 3959840803) (lf 3959840803)) (lf 15906513101) (lf 1612345298024710182)) (node (node (lf 10537361557) (lf 3375461) (lf 10537361557) (lf 10537361557)) (lf 1116994424494424216) (lf 119311307530437) (lf 16980484331))) (node (node (node (lf 172037) (lf 68726792364093) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 17046741118) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14161584323) (lf 68725718556701)) (node (node (lf 1812111379) (lf 3490067) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 117657945423896) (lf 4094009381) (lf 4094009381)) (lf 128107132035271) (lf 1153043564894748832)) (node (node (lf 10330428900450345582600) (lf 3440961) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33538661834789) (lf 139652339056726) (lf 33538661834789) (lf 33538661834789)) (lf 14966989007) (lf 128108608659625)) (node (node (lf 4228112407) (lf 3309933) (lf 4228112407) (lf 4228112407)) (lf 855787295844221098) (lf 1540278906820018198) (lf 1957999))) (node (node (node (lf 40134926082057) (lf 210015244632126) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503581351) (lf 14362001415) (lf 15503581351) (lf 15503581351)) (lf 97926681079912863791333380) (lf 16980353181)) (node (node (lf 1220629) (lf 3277083) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 128654135607336) (lf 3288719399) (lf 3288719399)) (lf 58829979639883) (lf 15369789603)) (node (node (lf 7969822190145161560200) (lf 3490121) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 846777897163571364) (lf 16644915306) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027432137) (lf 136904835670185)) (node (node (lf 2214846489) (lf 3391869) (lf 2214846489) (lf 2214846489)) (lf 4094074909) (lf 136903762043093) (lf 17114718415))) (node (node (node (lf 1679493) (lf 17249050873) (lf 1679493) (lf 1679493)) (node (lf 128105521160357) (lf 10201735192) (lf 128105521160357) (lf 128105521160357)) (lf 47833655337027) (lf 17114587355)) (node (node (lf 99516339658901) (lf 3424553) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 116560715481146) (lf 12819226791) (lf 12819226791)) (lf 1053962173398221003) (lf 130307766132963)) (node (node (lf 120409073901723) (lf 3424599) (lf 120409073901723) (lf 120409073901723)) (lf 104465551376534) (lf 14295916691) (lf 1071986469458690250)) (node (node (lf 11208532131) (lf 1106053) (lf 11208532131) (lf 11208532131)) (lf 1135011022429847708) (lf 16711884953) (lf 15906709713)))) (node (node (node (node (lf 1204357) (lf 15168323762) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 14630821978) (lf 99517145063587) (lf 99517145063587)) (lf 4094042145) (lf 8191345281055680184474)) (node (node (lf 927837191354318982) (lf 3178765) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 15704662122) (lf 129204361715875) (lf 129204361715875)) (lf 8486466154191170060422) (lf 17248805081)) (node (node (lf 118208171532435) (lf 3424565) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550840499) (lf 125358553464916) (lf 12550840499) (lf 12550840499)) (lf 8707854109071898132676) (lf 131407277777063)) (node (node (lf 12684894365) (lf 3506533) (lf 12684894365) (lf 12684894365)) (lf 33539064422427) (lf 121510599237781) (lf 130307900350669))) (node (node (node (lf 1220741) (lf 1711436585126035516) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 10200743943) (lf 56628003282983) (lf 56628003282983)) (lf 15235342531) (lf 14832853197)) (node (node (lf 3422773267) (lf 3162391) (lf 3422773267) (lf 3422773267)) (node (lf 11879686315) (lf 128653061865496) (lf 11879686315) (lf 11879686315)) (lf 128107132035269) (lf 7181475939)) (node (node (lf 119307817394327) (lf 3359043) (lf 119307817394327) (lf 119307817394327)) (node (lf 31339638464533) (lf 16644784218) (lf 31339638464533) (lf 31339638464533)) (lf 16040714443) (lf 136904835915977)) (node (node (lf 10805829787) (lf 3482023) (lf 10805829787) (lf 10805829787)) (lf 855786745484361882) (lf 119311441748167) (lf 69826438324303))) (node (node (node (lf 7379454313395251101828) (lf 141304358756543) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833174565) (lf 15301640199) (lf 31338833174565) (lf 31338833174565)) (lf 125907840311491) (lf 1826911)) (node (node (lf 46732801122323) (lf 3522847) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243499) (lf 102266661453876) (lf 4228243499) (lf 4228243499)) (lf 12175328519692063703115) (lf 15772442819)) (node (node (lf 50031738740763) (lf 3342667) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163456660) (lf 17047683198) (lf 846777897163456660) (lf 846777897163456660)) (lf 5839167571) (lf 61030211084363)) (node (node (lf 10805829789) (lf 3506557) (lf 10805829789) (lf 10805829789)) (lf 68723570810925) (lf 14564384921) (lf 140203773485231))) (node (node (node (lf 918828892453732484) (lf 3162371) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 12080783412) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687899719) (lf 14967038111)) (node (node (lf 6641530511650192507012) (lf 3162411) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 126456320278586) (lf 1450033) (lf 1450033)) (lf 7315497035) (lf 125909316706469)) (node (node (lf 981886983952629915) (lf 3359067) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339638497305) (lf 14698569923) (lf 1071985919098699946)) (node (node (lf 11476983971) (lf 1187973) (lf 11476983971) (lf 11476983971)) (lf 8523341883) (lf 52233044189259) (lf 17248886993)))) (node (node (node (node (lf 1335431) (lf 136904835801273) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 15436128358) (lf 125906229436579) (lf 125906229436579)) (lf 1441185969645944864) (lf 999919527894007962)) (node (node (lf 401425) (lf 3293453) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 16912621692) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1477224663142154308) (lf 17248788697)) (node (node (lf 1253401) (lf 3359035) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 138552693194836) (lf 1466531) (lf 1466531)) (lf 5302214727) (lf 1071984270166999238)) (node (node (lf 14832607389) (lf 3424615) (lf 14832607389) (lf 14832607389)) (lf 11584834534455803985946) (lf 8117540287063797563540) (lf 16980484325))) (node (node (node (lf 73735) (lf 140754468831420) (lf 73735) (lf 73735)) (node (lf 11342766243) (lf 12080021511) (lf 11342766243) (lf 11342766243)) (lf 1613893) (lf 139103053766869)) (node (node (lf 12013707411) (lf 3375385) (lf 12013707411) (lf 12013707411)) (node (lf 11879686309) (lf 98967321215016) (lf 11879686309) (lf 11879686309)) (lf 7969930299079227113608) (lf 6913024067)) (node (node (lf 101715631349909) (lf 3490115) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363446580124630417428) (lf 128658162139236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8781650092566125297862) (lf 15638241481)) (node (node (lf 10671579287) (lf 3473779) (lf 10671579287) (lf 10671579287)) (lf 4094124061) (lf 122609976533143) (lf 13503516619794991923246))) (node (node (node (lf 237573) (lf 1153061708313116862) (lf 237573) (lf 237573)) (node (lf 10920724719606218145800) (lf 15704342535) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 125908377215173) (lf 69825364451407)) (node (node (lf 46732801187861) (lf 3227941) (lf 46732801187861) (lf 46732801187861)) (node (lf 91277957943850287122169894) (lf 119858847760436) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 129206375243971) (lf 59930162520133)) (node (node (lf 87421711769747) (lf 3375445) (lf 87421711769747) (lf 87421711769747)) (lf 12819308711) (lf 6107619411) (lf 59930564976683)) (node (node (lf 1335331) (lf 3408255) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 14564368585) (lf 16040960233))) (node (node (node (lf 385055) (lf 3227907) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 13422960712) (lf 1400875) (lf 1400875)) (lf 98530627489893313900199942) (lf 140202699612375)) (node (node (lf 1237015) (lf 3309867) (lf 1237015) (lf 1237015)) (node (lf 11879702701) (lf 139650460008506) (lf 11879702701) (lf 11879702701)) (lf 7315497029) (lf 1062977070778040516)) (node (node (lf 6241361947) (lf 3539291) (lf 6241361947) (lf 6241361947)) (lf 16711622837) (lf 51132995624981) (lf 59930565189677)) (node (node (lf 8338730055520019054755) (lf 11275378728) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705567) (lf 12765570287955625001034) (lf 1153052362330144944)))) (node (node (node (node (lf 1597603) (lf 136904768684216) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 2031749) (lf 125906229502117) (lf 125906229502117)) (lf 5033730115) (lf 51133398294557)) (node (node (lf 1450129) (lf 3244303) (lf 1450129) (lf 1450129)) (node (lf 4094009387) (lf 98966247473176) (lf 4094009387) (lf 4094009387)) (lf 1477224663142137864) (lf 1153043565163249872)) (node (node (lf 31338296188951) (lf 3522875) (lf 31338296188951) (lf 31338296188951)) (node (lf 1482805) (lf 126458199326806) (lf 1482805) (lf 1482805)) (lf 7449731143) (lf 1071983720075411622)) (node (node (lf 6375612447) (lf 3359083) (lf 6375612447) (lf 6375612447)) (lf 103916399648923) (lf 990910679573102740) (lf 16980484269))) (node (node (node (lf 1122439) (lf 1153060608667254972) (lf 1122439) (lf 1122439)) (node (lf 15503532199) (lf 13422362631) (lf 15503532199) (lf 15503532199)) (lf 46734412161093) (lf 14832804045)) (node (node (lf 14161207443) (lf 3490073) (lf 14161207443) (lf 14161207443)) (node (lf 15906218149) (lf 117659019165736) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443753096) (lf 106993846205060452603936802)) (node (node (lf 7969714099905612644488) (lf 3375433) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996995733) (lf 128658296356966) (lf 103915996995733) (lf 103915996995733)) (lf 14027448521) (lf 128108474212521)) (node (node (lf 14966579351) (lf 3449251) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 999917878962077846) (lf 16040943791))) (node (node (node (lf 1417361) (lf 17249067261) (lf 1417361) (lf 1417361)) (node (lf 128104984289447) (lf 16912539772) (lf 128104984289447) (lf 128104984289447)) (lf 8412670170696942895236) (lf 12913148743045081579550)) (node (node (lf 117108257235091) (lf 3227943) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 16644472884) (lf 16040468655) (lf 16040468655)) (lf 129207314800843) (lf 1603340847750594596)) (node (node (lf 120407060603027) (lf 3490133) (lf 120407060603027) (lf 120407060603027)) (lf 104465954128038) (lf 6107586579) (lf 131407546245347)) (node (node (lf 2886000675) (lf 3539327) (lf 2886000675) (lf 2886000675)) (lf 139100905971869) (lf 119311307448473) (lf 16040927441))) (node (node (node (lf 1433745) (lf 3326211) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 14362484822) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486189767) (lf 140202699579599)) (node (node (lf 10256524826167014998022) (lf 3211569) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1466419) (lf 125357748158536) (lf 1466419) (lf 1466419)) (lf 14832738507) (lf 1062977070777794724)) (node (node (lf 6241361941) (lf 3318163) (lf 6241361941) (lf 6241361941)) (lf 101716973658265) (lf 1531274456545771540) (lf 68726792429613)) (node (node (lf 55528894275619) (lf 12483338298) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866543) (lf 12765570287405265141786) (lf 1153051262549885104))))) (node (node (node (node (node (lf 548883) (lf 1859795) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 14362001413) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228358201) (lf 122610245066907)) (node (node (lf 1433759) (lf 3514795) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 15435874321) (lf 129204227498147) (lf 129204227498147)) (lf 127008023109831) (lf 17248805085)) (node (node (lf 118208171548823) (lf 3277107) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959840787) (lf 139651399532616) (lf 3959840787) (lf 3959840787)) (lf 14832738501) (lf 1612349146650951718)) (node (node (lf 12684861595) (lf 3391845) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 119311307530389) (lf 15906726093))) (node (node (node (lf 303109) (lf 208915598770268) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 1187847) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 15235326147) (lf 12839352759550854397980)) (node (node (lf 3422724115) (lf 3178773) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 119856968712216) (lf 7315234853) (lf 7315234853)) (lf 114912455614601) (lf 1153042465383121056)) (node (node (lf 88520954929301) (lf 3473729) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538661834773) (lf 125358956118106) (lf 33538661834773) (lf 33538661834773)) (lf 16040730831) (lf 16712016103)) (node (node (lf 6375596055) (lf 3342701) (lf 6375596055) (lf 6375596055)) (lf 855787295844221082) (lf 1540282755446259734) (lf 69826438324327))) (node (node (node (lf 110512261243017) (lf 210015244501054) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486285992611741450374) (lf 14362402902) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 117111478853827) (lf 139103053717709)) (node (node (lf 29138736029715) (lf 3490077) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 16644374568) (lf 4228259887) (lf 4228259887)) (lf 58829979607107) (lf 15772475619)) (node (node (lf 1269787) (lf 3162443) (lf 1269787) (lf 1269787)) (node (lf 846777897163571348) (lf 138554169589866) (lf 846777897163571348) (lf 846777897163571348)) (lf 1712333) (lf 9150634525732254580904)) (node (node (lf 2214830105) (lf 3416479) (lf 2214830105) (lf 2214830105)) (lf 8389107765) (lf 119311441764505) (lf 17114718383))) (node (node (node (lf 1417373) (lf 17249050873) (lf 1417373) (lf 1417373)) (node (lf 101716705222793) (lf 11274616849) (lf 101716705222793) (lf 101716705222793)) (lf 56629748359235) (lf 14967070879)) (node (node (lf 117108525703317) (lf 3457321) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 117660227125306) (lf 16040452263) (lf 16040452263)) (lf 1053962173263995074) (lf 128108474425541)) (node (node (lf 120409073868947) (lf 3473751) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 14698602707) (lf 1071986469458690218)) (node (node (lf 11476967587) (lf 139269) (lf 11476967587) (lf 11476967587)) (lf 1135011022027194524) (lf 136903761928345) (lf 17248919761)))) (node (node (node (node (lf 1335429) (lf 141303956185305) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 15301640197) (lf 125905424130211) (lf 125905424130211)) (lf 11806195463340117327904) (lf 999920078253867162)) (node (node (lf 1187857) (lf 3195149) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 2031633) (lf 129205167055019) (lf 129205167055019)) (lf 8486466157489772093574) (lf 14967054497)) (node (node (lf 14429642899) (lf 3473717) (lf 14429642899) (lf 14429642899)) (node (lf 12148170915) (lf 126458065109076) (lf 12148170915) (lf 12148170915)) (lf 1695823) (lf 128108608413863)) (node (node (lf 14832378013) (lf 3539301) (lf 14832378013) (lf 14832378013)) (lf 32439015923739) (lf 119311307415701) (lf 130307900350637))) (node (node (node (lf 1351813) (lf 141304224522429) (lf 1351813) (lf 1351813)) (node (lf 10846892702916925472774) (lf 10201653272) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 14161633475) (lf 16980353243)) (node (node (lf 82814444134824463330082835) (lf 3211543) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11611234469) (lf 16644243480) (lf 11611234469) (lf 11611234469)) (lf 128107668906181) (lf 6778806339)) (node (node (lf 101715094462601) (lf 3391811) (lf 101715094462601) (lf 101715094462601)) (node (lf 93089501971846011145191444) (lf 138553095848026) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14966972615) (lf 136904835915945)) (node (node (lf 10805829783) (lf 3359091) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 122610110881991) (lf 69826438324271))) (node (node (node (lf 237585) (lf 140754603065566) (lf 237585) (lf 237585)) (node (lf 22542605918217) (lf 15301927012) (lf 22542605918217) (lf 22542605918217)) (lf 125908377182403) (lf 52232909938767)) (node (node (lf 29139004497941) (lf 3178785) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 109963242962996) (lf 4228243495) (lf 4228243495)) (lf 120410416455883) (lf 15772442787)) (node (node (lf 50031738707987) (lf 3178833) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819308723) (lf 139654889193596) (lf 12819308723) (lf 12819308723)) (lf 6107603027) (lf 61030211084331)) (node (node (lf 10805829785) (lf 3539325) (lf 10805829785) (lf 10805829785)) (lf 68723570810909) (lf 136903762043081) (lf 140203773452495))) (node (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 12482723857) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630151012419) (lf 17114587343)) (node (node (lf 7822122132367603810436) (lf 3195179) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719401) (lf 128655343566906) (lf 3288719401) (lf 3288719401)) (lf 5436448837) (lf 130307766132933)) (node (node (lf 1286173) (lf 3391835) (lf 1286173) (lf 1286173)) (lf 3825541145) (lf 14698569875) (lf 1941613)) (node (node (lf 12013854883) (lf 10200743941) (lf 12013854883) (lf 12013854883)) (lf 8523341871) (lf 51133398278171) (lf 17248886961)))) (node (node (node (node (lf 1597575) (lf 140754200363224) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 15704342533) (lf 99517413531813) (lf 99517413531813)) (lf 1441185969377509408) (lf 1810525)) (node (node (lf 663569) (lf 3326221) (lf 663569) (lf 663569)) (node (lf 1053944578930204834) (lf 17046683665) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12101424440460528091144) (lf 17248788689)) (node (node (lf 18143619768341) (lf 3391803) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466515) (lf 139652204838996) (lf 1466515) (lf 1466515)) (lf 6375989323) (lf 1071984270166999206)) (node (node (lf 8117414157133615939732) (lf 3457383) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584825526706189451290) (lf 990910679573217428) (lf 15906676941))) (node (node (node (lf 188423) (lf 140754468700348) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 12080701492) (lf 127004935774371) (lf 127004935774371)) (lf 46734143692867) (lf 121510733455517)) (node (node (lf 14161191059) (lf 3408153) (lf 14161191059) (lf 14161191059)) (node (lf 12685025453) (lf 102265856147496) (lf 12685025453) (lf 12685025453)) (lf 8560226109437932765320) (lf 6913024035)) (node (node (lf 119309428007061) (lf 3195205) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464594523139899412) (lf 16644866148) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1712209) (lf 15638241449)) (node (node (lf 12819095707) (lf 3506547) (lf 12819095707) (lf 12819095707)) (lf 8389107771) (lf 999917878962176198) (lf 16040943847))) (node (node (node (lf 368645) (lf 140203706269886) (lf 368645) (lf 368645)) (node (lf 10920724719606218129416) (lf 15704580202) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 125908377247941) (lf 69825364451359)) (node (node (lf 83417800140907063963435012) (lf 3309861) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 125356405981236) (lf 11879702699) (lf 11879702699)) (lf 129207314784459) (lf 59930162520101)) (node (node (lf 102815008792731) (lf 3391829) (lf 102815008792731) (lf 102815008792731)) (lf 12819308695) (lf 5839151171) (lf 13355938164705535475786)) (node (node (lf 2617548835) (lf 3441023) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 16711885013) (lf 17248936173))) (node (node (node (lf 647215) (lf 3252619) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 14227767313) (lf 58827831877675) (lf 58827831877675)) (lf 118210990497987) (lf 122610245099679)) (node (node (lf 47830433718291) (lf 3457325) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702697) (lf 116561655005256) (lf 11879702697) (lf 11879702697)) (lf 7315628109) (lf 1062977070778040484)) (node (node (lf 2214830101) (lf 3277149) (lf 2214830101) (lf 2214830101)) (lf 12416524441) (lf 46734814781461) (lf 68726792478797)) (node (node (lf 1351717) (lf 12080021509) (lf 1351717) (lf 1351717)) (lf 12819325103) (lf 12765570287955625000986) (lf 1071986469257216176)))) (node (node (node (node (lf 873787397950718084) (lf 1153058409375531192) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 16912449541) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 97322144410151951708749891) (lf 68725718605901)) (node (node (lf 1712273) (lf 3260687) (lf 1712273) (lf 1712273)) (node (lf 7315234859) (lf 102264782405656) (lf 7315234859) (lf 7315234859)) (lf 114912455614661) (lf 999920078052524192)) (node (node (lf 84626873552489231146975240) (lf 3350935) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33538930286643) (lf 128657222615126) (lf 33538930286643) (lf 33538930286643)) (lf 7449862223) (lf 15638257893)) (node (node (lf 2080595991) (lf 3391851) (lf 2080595991) (lf 2080595991)) (lf 103916399583387) (lf 1761367) (lf 139104127590605))) (node (node (node (lf 1237127) (lf 2089087) (lf 1237127) (lf 1237127)) (node (lf 11745419427) (lf 13422878792) (lf 11745419427) (lf 11745419427)) (lf 55530505183301) (lf 16980353237)) (node (node (lf 12013756563) (lf 3522841) (lf 12013756563) (lf 12013756563)) (node (lf 15906349229) (lf 119858042454056) (lf 15906349229) (lf 15906349229)) (lf 1663051) (lf 15504023779)) (node (node (lf 7969822190145161576596) (lf 3408201) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447589) (lf 16644882534) (lf 103916265447589) (lf 103916265447589)) (lf 14027448521) (lf 16712016073)) (node (node (lf 14966841503) (lf 3187075) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 999917328870719638) (lf 17114718439))) (node (node (node (lf 1679505) (lf 17249067257) (lf 1679505) (lf 1679505)) (node (lf 128105521160359) (lf 17046683655) (lf 128105521160359) (lf 128105521160359)) (lf 8412670172895966150788) (lf 12913288357382577569822)) (node (node (lf 99516339626131) (lf 3260711) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 138550545711156) (lf 11745452199) (lf 11745452199)) (lf 129207314768067) (lf 1603336999258325028)) (node (node (lf 120409073885339) (lf 3539285) (lf 120409073885339) (lf 120409073885339)) (lf 104465954128022) (lf 14430150867) (lf 130307900137643)) (node (node (lf 3422871587) (lf 57349) (lf 3422871587) (lf 3422871587)) (lf 851282596235411612) (lf 136903762026649) (lf 16040927409))) (node (node (node (lf 1695889) (lf 3350935) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 14630469649) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023060679) (lf 140202699579551)) (node (node (lf 10256777031044682629126) (lf 3309873) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959857203) (lf 126457259802696) (lf 3959857203) (lf 3959857203)) (lf 15906480331) (lf 1892455)) (node (node (lf 6241624093) (lf 3342687) (lf 6241624093) (lf 6241624093)) (lf 136901614280873) (lf 1531270608053633044) (lf 13429720636300764741676)) (node (node (lf 29140078370853) (lf 13422362629) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866527) (lf 122610379350219) (lf 811091))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x312e39f88168e131e9c3844c4988a2164a460c9bf1181311e423851f1089311630b83af106d310e1d783c7076e27dc4fd8c31861a0e9a44dc07902a6226c616c9c1118530563938246823b168428e884280073054001811d028e03d40138025143630c450f886b187a27dc61683c70671310612989f2987f00a40128c2e986303d4013802510ce30c461f89f7066a0ce417e82ff075e27ec5d0c9e900422e8261fc867187b00a4013802500462f541ba881b0bae178450189ff0a9a15fc4ab888111c624fc1298c3b893227cc236823d142530e62a087f8986f19bc5c94c358e66205a619c45700d930c64338c2d80520094488888712ba30b44f983791036175c5018c2f8a9a15fa616c90b1102238c013802304a530ae185837506bd30a61db882a984f22144734c25900a24244e989ae984719cc26e86148897112c2c94c218f4201b260fc7bf10a1307624285be9833271c4e24c15940e286c001811d033e015400089df01fe22bc43988c302a2305460c89f29837171440d4c19804e009401185cb182e27dc17f8335121622044718252982f0dd460844a58b96218433586a50b7216f42b48523102e12942454bdb805200945ed4c1586f2304e2e58c1190d6206a607c5cb06f22784010830b17aa0d7c11c8235080a2d5433685b8981b1c9c40b4bf98b8a157c2dd4bed8b9e205a48ac74117f123762af85c10cd616e2197c6770b7d015e2b08c0c800703d40cf811d00ae000c197487791162744422400393e608a4013802514360de45ea836106c627dc17e831307d227ec1d883391216220449f88770006284a43bcbed0052008c3978b6508c611e424c89fe800701544f38027004a000c00089df06722424445891512c20e44165822f11b623744398877118622740a98bd700f13036315860e92272224489432f80ae27cc114811d033e03d402a80030002277c19748df8f7e213a43dc67f0f8e0232197c0ff115e22cc439887b1186237c0a8822f059e0b2c60589f705fe2f9c484888b122a0cba605c30b06e20d82604c88712b9301e36f8c058afe300e4c589ad12b530064ae8bff930224425fec93f17f7271c4ab4bf986fe20725fbcb87121d2fd62e58bce97e7274c4e84bf188d61c025f7c6ab0dbd2e8641b83ab106a19142858ba097db27840108317062a007a5f4c9e70006277c03c8231113a2f8e4dd88dc865f0ec41c8405780ae08a408e819f01ea01544f38027004600044ef8a1b065e095c47088e3111622044e8890b17c627ec0a8831317d2230c1b2850f10e60fa41fd889b144601e4168884497c72f545f389f688171ccc40c432f8452102c1628bd513ee01544f3800113be2f8c03c889b10e6230c0a882ff081a0cbc1c88beb911624525f1c50f17d22f8c4fd4be986260d944f489e107f20fdc0464be785fe2f96013802506692f8e5ea89f705fe1034197888b08162f8a5ecc47f17b12f8e48a840d07212f7624c8bc7910e251249dc78b106923ce42f8a22916311cc2d0851f0e010e3e4b289bd13ad0e364dd893a80af067c1658bc7071a0e3c114811d01ea015c02a89e7000600044ef88f302a622c4503855517ba0cbc4458961135e2f5c03c889b10e623bc13f8be18d6620125ebc5550c9e11cc2d0432f804e0094484832f17ad2f762aa82cb0452279c01380250006277c509823111ba21dc44e80790c9e286c5ea89f7065e2424485888b110225844d7893f17c21cb42d084630e321aa440248b1859608a407a805713ce009c01280030002277c2cf80ff115e22c4459887310ee21ec477889d11be09fc03c82310d661ea450d8bd513ee0cbc484890b1222222c4408887132224fc4ae8bdd17c32f2c4ff4bdd8b9e2f745efc4630e012f76014802517b216ec501854b0afd2f6e2a7857e97b3157c2e185ba979b1efc3fd4bcb8052008c5e648f3859608a407a805713ce000c4ef88c3118a21cc43d889b115e236c479807904fe2f2c5ebc9f714362f56185837506c12f4e2e58bd18e4e2f3e4358816979704740138025065e2424445899117952f3624c851109392f2e001800113be03fc1188bc988e61acc3d48700978f015c02a80030002054413e88c5135223ca5e2c2ff077a0cc25e1c9d313212f0622086de977f1aac36e4bbd90c2179440d4bbb8a9e20125cec4fd17392ee62af85c50b712ede37c86f70a121e640364bb58df21bdc2848458974f14c45d34bb385221db25d8c7b70ed92ebe35687710ead2eb6356877116c61d5c5d5c9c31753274c4ce4ba785d202325d2c85f109d2e8e27f8ba1856601b25cfc99113a623825cec4ff10652e6e405839d0c1d2e661ff83fd01192e5e42d8852972b1b144064b9390b62e463e2884e971f26b44cb4b5f96be002a5c6c1f70df52e2e42d88509713059c3074b87910a262a5c2c4410af52e0e5be896097031b1c4064b7f9102255c2be4b7d911625525b4c00b040a2da25bdc63900d92de61ec879096ef1d9c3b682bf09fe01b25bac85b10692dce42d883296e3226c447c05910e6223a436c86d00152dbe36684df0ed52db606a8b6b80162da602c886d137e22325b3c79d00d91e463c9879100d92d964048b5096c70f1c4144b6188fe16da5afc07910e2270444d4b5d913601e25adc82716b3220c4e44b57884e108c3b24b558ad215ac00f4b53821216ea5a8c23d0e31) (ReplayFast.packedGroup 6 0x1b6c3b787710ee62a5466b86170b0615ec2a88cde99cb2a346728a79151a1ab436d876f0ee22a5466b86350b1a2a041a4855519a93396356854d19aa15fc06283489977027c04e8cba99bb3374671c5e114e933861ba834899bf289c4f4808f019203445b54cdd8882336e2eb8a7899b307c41234cd790ca20ca66ac2fd1009334e03e807b07aa101442c883299a3173c2e28a75088229e2667c88313ae2112666c3e906c921c64e0887096e32dc403c4bcd813e027402f805d0f7e2f343d187f699971d6c3ac84ed0991332617e82ff14e20fec1b285b110a530be0698c2e998f07dc548809d01321d041bc8272979b027c04e885b179933163e987f8911b223402c4cc38a9a3306069857c997f110436d486f87d20e92436c86f10d932f623685a099771dbc3fe4cb9878e20aa65bc0d306652d6e5ad8988996b110436d8cb3980615ea611c567184532c613b827b0bee17d40a4814f098e13045b54caf97ee1b724a3c9bf128d0f8e21184fb08bd0f861f1806707c132b62b0860e995720dc41a86498c92000a654c23d04e1329e2b3855f0c9532963e182410e2d31ee2438c7a9947142c03686450f4532862838458993f15a424287150b7e1f0c3e08111011932762e58b1a993717842e58af89933141c22f4c978f861fea64ac09b013e29f42e586a4992700fc02185bf148d324602e805f013e1e8c3fe4b7b8d7e1be24cec36d008a049231dc63b16f517c641689c3111626744d787570be22012647c5e30d49323623e8714991715243534c898e561ff2643c5490975321617b87fa99071ff416e87f2990308d41b04c7f90160d7a4a1c9ad128531f6185834898f71f0438a4c798ede1bd263bc24306c131d650b8771141d31ce15d806c98df0e0440d4c67904e239e5f989c280ab286c637800113de319c503837b1032206c47385df00a931c63dc8ba498cf00044f785d318ce206a637c86b143531b639f881c98cf00041bd89ee98ab0e3c2d04c4d937a25925cfc705173e094a61fcb830b4130f64e9896091cf239c4ad4be9978626125b3c7270e662d9c50940018002286a5b3cb67141d2f2e10d87370ded2e863ce89df87b620d24a2c46d0e01242e2b0880c91d31b0440648a384361cdc36087830ded21fe4bf840d80f221fc4514001800203d4206886b13bd22ee1de83929137318442148879322274c49e440d81ea000407c886b081a009c01285d71406226c4fb8c3f12b6257444288871316244419c8335075e0f1c1d882fd1002287c4fd89e90052009c0108ba1106a20dc0c4876f0a1601b437087a1141d103645d81c318b627dc0148027004a008c40d881718960de44ff89f3081a095c47188e91102221c4858957128a0ce424e83c70a6e287c35386170c7e160c501440d804e00942068339121e239e3938733110a284c507898b16cd22ee0118025024a22ec442894311ce00a4013881b18960de44ff89f317961264129825705de11b45f44bdb90121d9a5aac1670c2910262b38c548003281c07a80010b9627a44f0802106d60dbc4fb89f318562f5411c823516aa16ec2dc852f037e0232000ca070b9603d40008a0710d610245018c4b13fe2f6c0148025004625544ab888b110225b445b893f024a126424e81c308c614dc2de85bb0d4e1934330854b0c2e30f2204c027004a008c2af8bb90b76193440d8c6d110a22ec487812511ba288c62684090672319a636c55f0b76118c01480231286126462589fe989b118c6264c6b8842122a626c0290046312c6264c698f62210a5edc029004a2f6a633c37513ed31960b383ac98c71e5c03648eb911223aa472c9bd11c931865f9898498870de43a0881c98832f9c4154c3d8bee282a607cc05178100060008a1a96cf00a40138bee8717115437a40038f362d9a000c00301ea00041f48c2b071627da5f3cb5912190e2e1f4814706d62f9c1d7838b13f62f7618983a693bf0d9c014802306d60dbc4fb89f317aa08f440c8a130e8a27fc4ef846d17ba266207fcb5912b1000607a819f000603fc000886b181d30ee355870093bf08a411e87450e76284c4ff8a0f08da23ce355870480ab30fc5014001804a008c09288b5117222ec4458883110a274449288e7128601544ef89f717ce00044798a2293cf08f438b49df8052009c0118bd506ea08a440c8c4104a630ec4ff48f3828e0ebc47989fb0762226c4fb48f386260fec1d340018046009409288b51116274445c8883124a000244dcbd5045230f2000c001082d01560a38413082e00045118859143e310c1db83fb13f5000602a89e70002277c42388450cb21944164889a9187313c47148af8a621fea439c47f0e2903fe02a819f0002277c07f88af10e6230c0a8800301ea286c47983e9071630ac4fb836b17cf009c0128023024a0ce462b88b690f7214443d885291e7286c02a819f0002277c07f88af10e6230c0a88a07000603d45f388f3181d314e172808c981f0d9c1b78c5313e523ce5f3838706d60dbc4fb89f311e620fc6074c5d96fa27425f3c0250046049445b88b91102220c485892517ce27dc62e8c5f8b96316a62ec413076e219c50f4c5b86ea206a62ccc571245310601380230e8a310262bc9c712152f6e2bf8bdb0a96282c62ac6610b71314e3a0881898a324fc627c9c7130d22f64c088bc989b211c4ff8bdd13b5)) (q (ReplayFast.packedGroup 6 0x15c26a9c6171aa634044ae898112223534536836b07620bfc1994d5381a629b46a6c3750815351635686dc913b227403c4d418e3e1bd2459c079113e26a445980fc99db11b4648c5a112ce265e4d689970e012eae3d287f89117157c5b048858036059c676488397561d622c6c6871a822a546a68d4514fa221430b809f013a017402d8a911aa21c9c399874115122a1453486ab0b1a20ac4e189c91116220c4c8898919221ee442887f907f61dbc1f28d370dba29b40fb8cdc8b1b22146a08a95075e0f1c536837518b60c2c2c683469aa3175c40b4d4f87f621426a6cd45110a01fc03d862b0d0135166a28a909a97239c4154d4991ce210a6a3c6870ff1351644285c51a8a1a1c40d4d45910a17143358a991a822a54326861706ea0de45368a69078e20ac4e189c91116220c4e8898910861e94435809f013a205c39387f90e662a243b78d371509350e1bd81429a8318fc4424d3f8d661c0269ec1470bed34ee18983a49a7334944064d3784062efa69ac5d318dd34ce04f809d10ca1c9c3fd4d118ede1b6a679c0d3066922166798a790c2e1a0c34386611502153c548881b102e303462d8a6d0e6622143a08a68910b2a2454286ab04061cfc53a84411782262c442895b0b02034c6884d3193ae34be4de89949a5b080c1988bf7178134ae36387649a531e5437b4d2780ba27b40f4821e9a4b006400d86d09a47258c4e389b09a43034c67d4b838a9a11b422085a1170615ea68fc09f013201fc515805f13da124422f84b699e71a0c6798a909a3b0c2c68dc6bf101933ce3438cf3103534661d7882a99e729f453c864d0c2e1a1c6798d109a2f153439c872114ea2a242368c3f987e3402679cc5b14da15340698d0112aa256c445888512c2262c1bc8a69102e33cc2d04d1584060ce2679ccf308c6027c04c846d14ea1ce425a8a85086a344e1018bee9a230dec5324d0f818a034c1a38a6c9a1301ec51580bd0225335604f809d0f721e143fc4cbb951a1ab4386833d19761b744c2888b135e26441ce86d3013e027404c805f13da217c5e687fb15121e94380846308da29d42ed84b714f2117c212854d084e3354406439d867a0e743868a8d0d5a2a642f285e10bae299453a8a7901a615342208bc114da26144c5888b110a25844e8895b0af6185c04f809d013621ac3fd86a30f4a193467fc84b0b460fa407a8c2a998b1e943fb433d8e1a2a34356833d15321cfc6628a750dba2614445899119fd336e33286a299231cfc6488a74867b1c3454686ad067a1cfc53a8bc119b50cf64c2888b0e7e1c9c53a8a891a12152c2a6855514f20cf45404d0d8a9a15ea1cec5e10739342e3d288429a0f0de4683439d910229d219ec5df14ca29d419e870d0da62a3403d805f00ba016c4f6885f1a161e8c31a859b106e116c21184270036184c406839d02d1342e356809f013a1ff43fc87410e4e1e945348a89008a11b43808991111624f44c284990dba10d43b8859b0c6a2a52662ca8d013e027403f807d0ede32ec407872719893426236885f151a1ab44b089910b421c0432687a5109d2206546870d1102336a683c09d013232a2682c37906c132ee3b88cba91031ab44404cbb952a219465d433d951a1c3419e8a650bb229e406286ad0b9a178c53e8a75110315342208c0e867b031419e88811521340e1bf88189a0315342be4881951a1ab438688809923017c02e86d30f462a34356809f013a32443fc87270f4a25145444cff8e4e338c5444cfd84861c7267cc2430e3133de31788369103172c4408a7c867b2a343b88a9510d20cf2676c4e30c290cf619e876f151a1dc441a8a94867b0cf45484cbf90d21fe24c3ccbf0882301219ec115018a1c3454686ad00fe017c02d89ed130e29f42e28cd114f203cc077833d0032006c05b80b309c633dc370898b110a256c2bf85830a9e185c6764cf78da62a3404f809d0ede1dc454a88650ffa1c9c67c4987822a1b4c04f809d00b627b44c38cf70ede21943fe8cd70e4e163407980ef067a006400d80b719f31b444064cf7818a1c3454686ad110124a64ee8413111322244944cf38e4e2a22671c46d19a71e9c3804987818a1c3454686ad152a1dc4440c5e10bae29d453c854d08823014370470d951a1b4c04f809d00be01740fb8987110222dc4c989d5152233e467b8a69040629b4386830d06920d1406283d50f461794532836f19c603d41af83e907f62a644228c158f4a21ac3fc482f81fe20b2386c6ad03ee33dc534820314da027c04e805d00b633f406285cb14fa305453285df0bce04ac53c8a750a9a11042bf895512b6222c44289af1316335436d83450ede2f541af83e519a608a441787f910321e943868cf2982b29a467e80c503ee01f403d8a2b00ba016c4f6811506de338c18580f5068a0f945ea835f080a216440c85d701de006460a4cfd83ee31f267cca9119f233ee1ba8a6c99c704840228ce299f3080c1bc8a6896fb153c5dd857f16fa26ba67bc09d01321d041394b5996b2262266ec37519b933d63d38702930f261c5484cf38e062a22678c43f0db533be2ab886c99db184c5404ceb90d220ca674c7711051339e2a8855316d533960628c7c99bb0c2c1a24cc78d5a1dcc22186da930f331c534820314da07ec10089b1130e255c0fb8a8d0d5a33741ba8ce514fa174c2e28a6514f2) (q (ReplayFast.packedGroup 6 0x1bd269cc3ad074a061c5bb4c638f32318a060c0c11a71362611e835c99f3090c1b24cd18c160afc0c38b9d00d9333e32d884699931b2c67c4cb59002265c4224995999e265264ac4890a4614c43fb4c9387f22e9a629c6430c8a01b2628c06900d60f7a5ddc1bf08092ed61a48345032203ba5ccc3b715dd2dd65da887b80621be2252c6ab19690176252805d007e01045ea8a368b5f1d04681405d9b52017442f887b080216ba4aec9b1100916be02e8da90b5d237e10786f68e1b314424c44a59b52217c02e859f094a19d42b38853109e324c3e385af88060232252c5af10be2eec38684a5149e1ccc67d44a59b52017442f887b0b5e2eec3868da910be162c02e8b991b1212942e285d3106e2dd430b879516662c9c59a8aeb161a2aa42a786b305fe034c4ae857c8b5f36a402e885f0f7e237c606872710a219fc2d7871b17f301046294bbb8f723322386cda910be162c02e8d930e1a171440b8c951b121d041d78dab19a22fe46cd470d9b2636a442f858b00ba1c343b7883316ea185c2528dab19a2366c51f8a4b148611042a7857b12bb25745dd8981136d1c366d4885f0b1601743868d971b571f1c1fe88509b2f33446cb8d9a8e1b217c3868d918e8236426d4c67d1725365e6c98d969b470bdc3e387fa8e1b36242e2885f0b1612945ba87850ede20dc30b805d0e1a1efc46f872710a216bc40c83550e351c366d38da3172633443864da78f8e369620088509b4719fc33e8d9319a202346cbca3f149616ac5214d8990be162c2528b750f2a1e1441b861700ba303440b87410faa213c42886750cfa19fc64a8401011a294c51f8a4b1466295c5278a4304061acc2a78d9e8e1b364c3864c958abe32ac4c5c02d00621662386c70d192a080c36e898b135a256c1d88ae515c62ba45c2c54f1709162e2e78c4a894b365c4188d8910be017466487c50f8e33443dc87bf075e368c03182bb094a005c5298a570d662fe452787331b3a205c2c58ca0894b023433f8853036206ec2524bf9807e010c51f8bf91465368e6cb8195063a0f7a6d0c2031b3f11046c14d9d8e661bf26cbc85f19922dcc3ea8cfa9b13217c3a08cfb8b96205a66cc5670c1d334617e82ff1b2d332642f866b109d2fe61b48d2d17f2290a64acd930e1a0da46c78b0f1a5a2bfa386cd9315722afc2d58aba8b63157c2e285968b5711045dd86db170e26d202ec85f0b3e016c02e809d013e32546848cd516e620dc54283af199229c4386884f1a661fec3a083df00fa28ac62d88150b6216ac185836119b22032386c76f151a1ab442f87d51032205c1b38cd10e1a1b844c589ad121e361467d4cc990be167c64a8837075e2dcc3b78d09150a335454686ad07aa29b46c487d51032205c1b385c50ba6173c668870d14f2299453a86e101a633244c789130665362642f8d4e99930bfc40082fd0f4a1efc3e287c71b2e325466b8d0919922a243b78a85045211046c487029b2f365c6cd803f008226426cdc08d1732366a6cbca3b1b2d366e33f88529b1f080c6c78d369b3306ec2df4d97811a19fc20188529b2b183c308842f09c5364e35586ad1679230e4618252913326fc44c4d9186f220626c7cbf70661363621184e29b171c046c4cbe90db5361e01681910005348e4028d230b41361617f83309b0715ec4e2cc030dbd26461fd836491032164427429d910218bc440862b0539255e42f8816867b1dc4413429d952a325419e858d013e026c30b8a7910d61a942f285e114ca29d4544854d08da2644542809f013a1ccc3fe87fb0ede1e0c3d28a8d0d660a744e389930e010a764ab89c5133e26c42bd857d105a1d64402843d086e078414e8cde9323027c04e86ab088215ec4aa895713a6271c4c8893f0e0212643d2804514d21d043fd4d818f6e1c5219ec33d0e4e027c04e87b71af935fe07f857a92b326f44ac4d7d90d61fea19ec727067a2f3a690c31310190cf664a833d0d2a35d46904989937a2622690c819152a325444086171aee18ac2f28a7914ca153441389c9137a2564690857c9af725a44c089db10850cf6390833d150922e64de88b8932f265c4ec4c95952216344358c949af31ccc40e4941937a2502445c5c3111535de04f809d0ede1fe43fe87b70e3e2a343b88a849aeb18bc4404d738ec60eb26b8c31702d135be185880c9adb02e41d348df90b6237a6b5cb8f12cd35a6698884292cb26f44b285a09103163404f88810136357c3524d67846e1c5a6b2c04504a5358e3d288449ac3218c3524d5f90d62a426aec4630b41356e43386a49ab30c444064d5789c21daa6aac735071534263ca809f013a219439987fc99ff157c2db48818b1a1a544408bff992a2a424e8c95d17fe0cca4b0c3ed1089220634a8a810b1a016c02f86170aaa2a442eb85e50bc229e43258a6514ea342454284410af625544e98961132227446aa8a990ca22e0c5448d330f4a33fc53680d30f6e22026aac84f0f4a1efc5448d5388da30ea68bcc5510853426548805f00b6175c32585e114ea17945328a791502155434a86171aa62a643288d5514da29942cf807d00f6185c1ba830b1032345c0628d0f06920f54374880d080a34246154d5581a6340468b895513a625844e885a108c611b454486bf1a161c526a9c6951522175c2c688530bca299453c8d5307f629c22b8c019003a) (ReplayFast.packedGroup 6 0x2d7a726c5370ff1392e37c86f51c930af410f4e4782120d7a1dcc3b91c8b07fc1984c358b8a30d2721c9471119390644489dc9c7f1ccc37b4e3d8d661e9c49889d5108538ee29884889c731afc39087149c6f158c22784329c6b1c7c38a4e338d7e1bd2718c3f507e62dc2717c80906bd0aae10083b305e209dc1554e2d8c2e388a715c5df1c3938a60a78b6a93571c9c40c47b593561ed2713c5db1c4b1cb440b4e238f0a20ca540ca81002e004c00a895c9c43111400589389c3f24244e34e1d86f6206a70dc2ff1261382e705815085571dd41554e1986f6206270bc9d51bd9385618a82469c2724c44ea4e1185fe383e4028913138d3836221857a9c1730b45ae49c78762271a704c2830ed1381e292852f097538166f8842d0b75380e1488d389c03318c03684570df537fe17182e703e937f6120871c9bf70a446e987669bf3374c3b24df78e6a1bd26fac08b0a561db415982929be71ca438a4df1808600fc2dd4def8a5e124267ac6b319e937b61f68846993f327c6f5cb490ee22cea6f4c1b902d1327e5a48a5b167529866c98a5d8ee21b6a52dc6ad0db521ee017887a94af00bc016834894a71b3c187880c949f1f6c3f187649497158c366880c948f06f40894a438d921c52026c099009928fe2cc81930b2528ee1888565101928de087835e94670ab43b34a2f80d205a2515c02f005a0d32514c04300821c72510c6fb1377079c4dd4a0d84062f124f6c37b155127961a48347057608824f0c56109be135c2ff845b0b25274e396881c938f0bfc1b489c184060cc24dfc4df086526f639c881c85671d94159876c93770abc10f49b984022efa4dbc6c9193d007e504801e936b28144da49b3944226ca4d7ca1d135d26b651289ac935328644d449839402260a4c0c9f9130125f64f8897c92e728544b9496f942225ba4b6c9f512d925a64fe896892bb28344ae408d93da02324a5c9ed129525264f58948807b00ac01e403393c600ca48fc021123d0136015804c809300ac024404b8056012a046c9e50119005e00b808c802b005404640138026023200fca47003d26d6521801e9367297400f49af94b6007a4d6ca61003d26a652b801e930728fc00f4981946e007a4beca2f003d25ce529801e92df293c00f496d9466007a4b4ca3b003d2576525801e929728ac00f49499452007a041c083003d0206040801e8087010c00f40418082007a01ec03d003d00ce019801e923f278400f4085810a007a01fc03f003d016648f80588017247c005407992fa01e249ac97d1295224e4d4889290fb26a443e4879935221e2450c9bb114121d64dd887491ab26ec46a48a9937622a2463c9c1118d24ce4e0894891df270447748a5937e2292476c9bf11d923664df88d8915b26fc4564903937a240a466c9bd119924c64e3895c91ef271c47b492f938e25ba48bc9c7122d24064e989009193274c464492b93a625b216ac92b05a906ae49581aa830324ac0c0491d9256247245fc92b117d232e4c088ca913f260444f48979302225a057c981015d24b64c08972920f26044b4441f935a107a155c9ad055520164dc8804920b26dc402490393662012480c9af100923e64da88048d7b260c35e441f9266107a47bc92f083d2336498841e919724d420f48c9925a107a184c9070611231e4818308914b240418448a1920a0c2216ac8f905a90aae47b82aa835723340d5489f919606aa0c0c8c90301225e4638180815f22940574079914201e2449c89f00f1016644b80589123224402c487d91260162005c87d001521e643c800a90eb21d40054bb38d9e2eca2d5c6ad0b55362e3558d8a993f005c64f4c9580863252060c0bf018122162b788848e131acc3844c938086324a67cc31519f132963658ca497631b1c5d842f3812a0bca0e4c0930391036601280d8840f009c1034209804e082207ec03701f908be01c822e846300e41184475807611d2222c029088914e604b853881af009406b4c6b808631aa66ac85b19a932860188ca09a0f1cbc6834c9980623262248c043092112260218488891b010c246448f8086123a245c04309151176018845c809b00f402640ed805a03b2077c02d01dd03c601680f085f7027417d41d38136074a024c03d0091012e01e804a974f010c5d34113807e044a22cc03108b103ce01680f2844f00bc11342478082091a22fc03108bd116e018845a88c300c42304225805e0892110c02f0441088e0178222843f00bc10f4dbd805a36f26c6c4fb1b190f8e01883e29bcf1cec40e4de5862636226f1c06b07cd378626e860a97c3121c38e49b1938e26c45f04ddf8a6614943fd45278fea149c3fe4ddd808e12ea4d1c9ad1345051602381449bb70cc4486c9bd121937663288b0a933f271c4cf4dd788a61bf26eac1b9074d374e3c3878900d9226644c80789ba313443b24dcf85660a526e6c66b10a534fe2368d3e9b9705f4199489580b225f444a4dc98ca215542d04dc783261a7a6e2c80b074d370e60c89629b83118c2db487190e2002a5edcbdb074936fe0628332926f270449b4dbd8166061407841ef83de07b41d24dbb90121b043628295074936e615783a49b6f0b7c1d6481f8e8a173c40f4db58f4e210a6d9c291074936c63a2881c9adb0c6c6b64daf8ace20326d6c73b103136a62aa8b0a9b37275c4214d9788a6)))) (q (q (ReplayFast.packedGroup 6 0x19631f8a051412219c0068011001e18bc4ae80651f6228442a68617088215ec4aa8c3d1062205c34183510ca228941a788529063282431f8a051f62284430b88310c9a2202418c065102a185c504863f140a219c0068011001e18bc4ae8fb1142220c46068a1490631534220857b12aa2f0c355846d17061c0432887a5109e2892032ca090c7e28142a6800d0022003c317895d0c2e219c17e880900ca00bc40c881b0bca1784341897d140221645088efb0e4220c43c58973145628644c086b31e56330a42cc81905fa0044007800d088222043288a2510b227f4185898106d60ec47c34351997a168450a846306a13ece18589f891032e0c7d9435190120d4440a871890b32164429888105d20ffc7dbc7c501193ed638280f91c9d3ece3938a149f632024018802f0e661be274dc011001e003439387410e7e25cc4b68e9b14013ebe1f28a2a9f5b03547d5c44308762daa7d4c011001e00346148969061a32e44c04fa79202270a7d2c52b0c253e8e41b830b06260f7a7d0c80b0b8a262a78dc5c11e3535161028d448f1f1e3c3c6806c9f3f03a41a34f9d80d2019c3d14f9b8b4a3e666b587049f2f11b40228705110f221c24d4f958e7e12f27c9c47108e62d7a7c8c3db07ba01b2639c83510661bdc0ca8c729f1f169449889629f1b057c3094f8b939220a27c4c1d10d4d3e1e2a680d31f0b27442bf4f83884212427c0c3c706653dfe1d382b107593df616581dd04f93dee10d86f69ef30f1c1b482031eef262448686dd1eeb200419849e18ac23a043158dcb0c1e27843094f738366074a7b8cf210db53dbe358830112053db61e3836b06723d645b4c1fd16d136063638d809ed70f347b4c77d10513d9e358830112613d961ba835c9ebf00ec4478f5e9ec70ef430d8c01866630042be4f618d921b2c4d44f5f8a3606a45ae4f5d8aae11942d24f5b847a0de41374f59818e0c0c1994f57878e0dac486898906720cc406780c710020c0436e86df0ef61df421c8b6a9867165c2cc819518653d5600a8017007d3d4e32a8c689ea31edc38b4f4f805a00c42ce4f4d8a821a727a5c5bb1e9314bc6354f47866a2fdc5f74f4588ae35027a1c097012212745394f418caa210a79fc65116353cf621084589e77153c2fb4f3990d220da68bc4691a2d3cde0ba8ebc877303341dc4f339232275c7994055804a008c02a8be51d5227ba4b5c123117e25aa79ac65916413cce1c8874f10893cc64e1892b0be93cbe48e89ce9e5b15fc795cc09120932de1b58cb69e53128c210845a9d031584315859690ff034c740465d90fe1972793c4290a52122278acd2f189a3c52792cc010afd3c8e33686691cd93c865c388f89e3f00d401c8a4d0406094a610c79f18413c6673f8203150516362c68f189e3b00b40188a050c7e16722c6c09b013e16343534f1b8abe165a78cc09b013e1a9278bc03b006e1692439c6bf10e525ee4498b5d12f619742a7888f087a18642bd4b618b922d8278ac46d1e271c043ff85a09e230f044154ecf862a3b3a787c77910513c3618383929e171adc11587029e13164c783c4231e0b13ec22d4ec38e463b0a781c54f0af53bce2328ef29e030b1c12a4eaf83c63aba77fc90d066526f62f389bc9dfb15346ae4efb8dee1bec39c84589df32f9c65c4ef786da32da77acbe70665265e3d8846b132e31a2779c5570b413bc62a685a093a7179c4e94d438212174c6a14eef9bd2184a776c52909c53b5676a860a9dd71e0c37a4ee985621d9a773c9bb0ed53b9606a8d009dc715bc18b880c9a531c7c35f8d289dc32d143568b369dbf0c5476ec6cf10193b6e18a8b9489d717dc27585fc9db3011424c4ed78372030a76ac1b90c253b4e122871c9da312fc3b24ecf847e0d726e5c185016603b21ddc2ff077521ce391887298ff042463f8e5087770eec6e54ecd89ee223a765c3b107253b261df8829053e0e421f9c3f507e62d72763c77d13713b165368013002e00544c0496593ae11b44b24ec38d7e0e2a760c55f0b313afe65c88e7108d07a60f4880c9d7b189c43e89769d77177c40d4eb9802a25b275bc015135d3ad65ac88289d671e9c59f4eb18b8a177c5524eaf8ea609fa756c4550df93aae08481409d53244445e81209d4f11542c943b99b0a0ee4752c1f916d53a8e22785929d4323140a94e9f8aa603342be4e9d971e23e274dc6ab1a59047632c811c98ab196462a8c68824b03440924e99906e20d43d0863a9d2f110424c4e958e5221ca2e8c5d11ca13a4e35886af10e13a462a8855310e13a3e21a86f89d1b07b41494e8b8ace174c7284e898a9a2c92743c901130a1b72742c1090ba211fc2dd4e838486121c7364e81888215fa73fc091012a095a73ec4410af61ffc5e048399072183c1d78147072539ee066857e9cf311042c14e778ba627c2712c5e71c4939d62a886b9120539ce36782870ecd39c62a689029cdf0bfc1dd80d5066539b600b8013008139ae3ac84ed0eb5392637c86f503ca3922731c6bf0f06398a734c6c10f1e1bea733c0450939399635f8e638e3e1bda730c2030dc5334641b883319a2183a3c8c7911069397e2958d8c87730bfc1dc4577866a1ffc2bb86de9cbb2fdc19a4e5b8aa2154c4364e5981a62a6a72bc5d31c3915762ae88749cab2a1c5288b709ca7157c2e38e51821216e2727c22d0456) (q (ReplayFast.packedGroup 6 0x34da801c00d00c21bfc800816b0022003c4ae84650ede3b044c080651222302450e837b131625f450280d30a9e3f4c2be89b30c2e335a760c00d0022003c2328db786ea26ba032c011001e00344b684651fd200b45088065063a080c6db837b131625f450280d31d820ce27eec02d142227ac01084f508763eee7dd888c9b6f1bfc032800f1fba36dc123500180ca003c04381111fbd3ffe1f68ff69ffb04441b240cf879e033c19c4ffb8cb231a27b6c5551ed93fe61018c4510022f027fbc7a710893fd621c86af0dbd3eee4f1802106060c04436408d87f20fdc0464fa1845209ba7b6c6510b45295e2a087f293831e943b344658022003c0068465135d234e233849888cb00b45088ff5140a0044007800d14ae260423289b310ce206c40c85e50bc2172c4be8a011412034c220854d0afe256c5c389c088cb21ac008800f001a11944c188598bc23eea232cfe91fea281442c8a25001e00340088a5713020f1c0168a1113d6278c010844110363e842f285cb100625f450480d30afe25544ad895f12b230f44a1891313923f3465c8f6b0c46189402c8f6d12a6119429c849490b3003c006801114ae26041e3802d1422218446989fd05fe3e8442c882091a701941fd885106ba214c17388d29f7b25647de4ff59fe23fce43585d710353fc6007800d002226ba7f7c3f116e13fb632888469fd71d041374fe9801e0034008836714ae26047f4836912d93fa650e874106ce3f9a52bc06514ad3f9e4358818805f00ac0178f5b8e5e3d6a7f0c54d0b49377e30585330ec933860cd819d108d215e42b87db10a5286608485cd081121ee0e986a4805b00c40178a1d005a1e546ce486f85ca091a016c87b144a0034007801113662874016898100ca018c0308031005e367439983e70ede1e0c37c8b7b16c6286435489731396270c3d389a317e625843ac884510de25a243dca1d00c600c4017885f0e6620645bd83791fc2100420182fb011a21ec6ef8ba4805b0194016802f19c13f964148fe39832248a7f0c065001e2144429887b0f8e06f47efc24706c93f76032835d06ca04241c242c5859e0b1420845118a2214e27edc43716d53f6621d857a9faf217c42948d38cde234a7eac61b10553f4e2a7861b0af939161e18e4485430a842084ec1875e0e9a2e3c5c71d813f4614783ac9f9f146c3804ebf8c36194475f4ea5878e10420ffc1ff1d493f3632c84690b413f2e4348cf691f723ec1794fc98e5e20727e3c43b10e93f164238c470cb93f0e315859a93a3034c4e88cc29f830044007800d075e0f1c4d98867106d3efe77c83329f7b272465c4fb193061cfc7d84fbb8e7e208277acef510513ee614a8fb78f860b7c38b4fb38f5a2262437c27510dd3ec6018802b0a92172425e4faf8e6e1bf27d4c5610b353e8e4da898b8b8a157c4c54fa18022003c00685cb0bca1784504897d14023e062208f869e3b0044007800d136a175c78e4f63883a1322792c54f01a63d8a755c011001e003430b862f12ba153c2be4d019d56104c0bc81771a013aae0bf817b1a013a460fe8e909d5319944294e9b851e1d9a36acc190daa209a73bc7b71d291b565fd89310daa15ea689c7c10e2d27d62a484bc933b06fc0dc83a891a719c404640658022003c0068065135d21ee3e38fb680cb01947d943519cb6234c10340658022003c00683511366219403248318d5e1ac44364065801a003c0088351136601947d08a051012267443d8817103228442e785d306ce28044be844101a620c4689837913e9344e50082fd188b080c2208bc1066a1ffc79249c18022003c00687270e8225cc689896c933b01947d08a05001a003c00882fd133a21641d88ea8933b01941b3836b1cee206a440c9d10b0520c617e898d131e30244898333188a160a1a8c3c700ca3e845028881142220c41a882fd1d3522063998350906320c41b3806506d627c4016802b1d5520c61a880650022003c00685d312fa0db43a089f486a30194008800f001a0d441b3881d0ba60dac4be435180ca00c401583510b9e12f440b881d00ca202c1a986910b710d460328351121e24445c38c09106222044fa83790b962072440c80910f628440328fa1140a280422082030dbe1ffc2bf483194020d4448689c9121e2e1c404887b142201947d08a0508820bf44f589e30022003c010800d01a6033406a89f10ba620741c1896d078e3ea47308d2d0c461df435786b116d50d46404887b142201947d08a0505fa0044007800d06a2034c4f885d3103a0e0c4b683c713810d4617e8f8080cb0bf4008800f001a282403289b306a220c4502830b130222044be8fa3142221ac4ce88170bc2280422083c71f0d26760698011001e0034393873f0e8225cc500896d0406267419a4fa3801e0034008830b130220c4502888112fa282403289b305fa2024018802f0df21ce4390873b140225cc4b6899d1dee0ef4754c31312d12676236804501a6153448789091222250c61e8c09117a126c65e857d133a14dc326861703863046351880f0d3d28ae75483349103003c0068011061626044188a0506a201944d982fd0bca0f1c435881710b31ccc74d8a109063202c2eb898a86a30194031806106ce0d444fc830d1f5d0d461b3836b13e21794608406580c601844338fa310ce0044007800d00ca260c1a7c5e11895) (ReplayFast.packedGroup 6 0x2f1c2e585e514fa27e45324d7d8eba40844078bcd15121aa43d2829d013e026c2e586a314fa193465dc54d19d91d76810809f013a409453e8cbb1afa1d7443587fc9afb027c04e8d7ca04b172c8104bcd8da640843638727179a0e742e58a7c9a3f347c21684b69fc73f8c2095023884e117a810c86b0b19407e0b38612a03b164c80dc42708b52ffe2eb85e117fe29e453a854d08da11042d086db2033313c4b14db7884e36da699c7bf1a652ffe53e866b17fd405e2aa8e131fd921e643c8308a02b158c7514c79886a31e44135013861a2032808c0e90b2d403e25d8f83097932be1018caf138d3c165ab8f04a01b0d84437835ea017064c6509009803603ba803c2910ed53c4e1a4834503223c4a802c30d068a400e1e883d300d93ed618786c506920d1437b86f903221424789c2bf00d9155e5e18c3d1e2616842d387b10ffe155c2ac8fb49e272f0c61e8f1287030dfc1c08048a00324b44ed4ff18abe3fc27fcc6c50df53fc62e285929fd3142c0ca806c8abb156c2ae4fdd925e17d479d88470a320684052817105a6224c44e8b5d118a21d47498151060a24c27e0cfbb0c8a314c00183d71069382e2fe85f5034205d47054fbb906e20cc1ec80029eeb26244868f750dbd3ec62a485d50d393e96395823b0e2d33c63bd8cf09f4718ac78d4f91908a311c67082c916b93d5601480270dc53d3e4f78a6311293c8e02c89a70efd3c762b08fa519593be605e8a4692fb299400a8017002625f2760c80b06ba0d840dd8112816f0d2405b8bb490bb2174622400d801a3e42755c00d1e453a660068f5498430034610478f801a1e3a3c8c00d0f2131ce0068c72986700346194cd1801a3342741c00d1d3139b60068e829c0b00347364e01801a38026fdc00d1bf5380e0068e02810700340414df9801a37e2040c00d010100fe006803e810b00340424041801a01026f8c00d1be1010e0068042945300345144dd3801a3812631c00d18c5314e0068c529a73003469c4cdb801a374a5dac00d176932ae0068caa994700346514003801a000a31dc00d0c752e8e0068ba2976f00345db406d801a01b25bbc00d16ed2de60068b78988b027c04d8cda980b06540c483a88c93301432485db135d19263248c45106e21944d74c458c922da4502894b188936de284845a988b202c3cd8d8708b6166a602c00d140a252c001800d140a202c32485930a122da422d8597008600f40c88837180a1f8c25d4c058fce28125b4c7951409287632888428c930034502894b0c91285627d84e09423061c0b44a098d66240a502c63f19d527f6157829293eb1b1c38e49f1888610ec5b449eb8a921ca425b4991840207ec5b5498b801a010401f82fd05fe26444b4472d8a9a11960698a00804304441af401186f21d04410400f9df22f12006c011001e0034232802113fa27c21e1c95100630114733851109310086008800f001a1194010900480571df41e4882880430034008800f005626d408a802113663c744d7402f836a044a016c7d90d45008618e8021142a1194018802d13922d8a016c4650042285418e80310022003c00689af005a2844008800f001a00bc7bc896c806300b45088011001e00343b7877113521edc363803100c71cac4f340318d8e1edc0318011070a262c3938d810e2e091417d87f70a923252015c0d3005a284418e8115004228542328fe9006200ac008800f001a0f0c4b6838513d628044c185e10e5a27d2500c441180a3fe24f5c02d1422080c008800f001a200c2a68335003e243c4f58b87188a28024f5c72d006200ac23f85cf0971278e2f0881687870044007800d07861192010c4650022003c006802107870de44d740658786081419c4061891616fa010c6ff08ca00b450889eb13c600440078021001a25b40328ff106ea0dec4c0897d040628144da85d71e3a3d3c4d98617197227247ab8061130528160328a09005a2844008800f001a25b42328fe9140a26344c78c09122628741ba837b130225f410180d319860ce430b8fc0940b00b45088011001e00344b68465140a080c8024a05802200340078a05005a284403286ab0dfe11945e08983143a1784030c54900c106ae0a683eb03552816008800f001a11944fec37b135d27e623684411db1018603080310056004425e84b5102212446f7808910f50f162a48f9480cb0044007800d08ca3fa403285670cc228646db8011001a003c4be896d13020e144c585cb140a16e406980f5078a22dc09080451f6125766278bc0878b00b45088203189e315c69b8bef06720cd415483c51fb90196008800f001a25b44ae806513f1234e02288d293f327f40168a110d563aac76089f89d5700b45088011001e00344e382ff1212240450e854f1f4528960e380d1030102361d882ff1b1d01960068011001e25740168a1112da11947f4806300ca0fa41fd808d07ee289417d8ec11302080c7dd8bbf131a263c5c38a1d1812244c4e5837b13162d8c4be8a051366034c19c8eab1f813eee007800d002226044b684651fd21dbc7f8837b131625f450280d31f76275442287a510d630e27ddc54f005a284410186ab13d600846278bfb18ae24c45f7857d067213d421d861d07863eea032c00d0022003c37f846500c240040b5900300ca40166db89f880cb0044007800d12da00b4508806517ee))) (q (ReplayFast.packedGroup 6 0x230c5f750b78b2e166c2ea845aa16b016c31e864100d942ce4248d3113d142c63b5876505c60a4a857c05b002a004c00b8968a15b1d943b486cf21570b84149450b80b6115475386f50df228fc28582bd00d935ae6b585a69daf202440381bd1dad42a6294842909c1429e00e84db052942963978716a147043c1b250a1841e37fa84fc489213b006c089504f836a413a3f3c6a10fce1a7a84dc18b03a542663568ce90ee20cf43d786dd19e205fc152887d111e25dc5ae86570c4d425e3918716a12b057c1d5509388f616da848c2f904e1423e3a184baa11b1e9c56d508b8baa152434f50898806100476250878cde2e42842c7430ff9420e17a87f8a10319a43368ec4821b0434040507f93922564686507d8ede14dc3f94a6594ca099e02d8267009141ee15682faa0f302b40a8507792c241d64738a8ca0e7172c2db50718882362a837c2450e2d41b6498906b93aa212a6a4cd49067941a60f0827e834b196c42381a50b51419e546906591ce37b252ec6ad14b9418e30d857aa0c3137426f8488a0bf1dc46c5505d8882416e2368d8aa0b3153425250578e7e1784259505589fa138a829cfa7104d41465758203156d413e05c8168a09b016c4299041109d3a6602d80131d31412e2a881fd16d9412611c835ca08f06441f3504586f20eb40f68246a087016c00a8017002626ca820c1bb174d40fe1738e04a07b04442dc4e0580b6381281dc041007e0d92530c74914c135163ba8d44946f0c5c51b500780b606140364991804e26424f8c02713e13e4e01d8f929c9f00e47274f2585fe3c9272aca131ca902361b4808c9c8b0da47224f458f2e3d126fac5331be9334e3598cd29ba7201c6e94fa58f863e926fec6cb1bf93abe36790069d1b0a7c7574e378d8638da6dbc2df1d190a76294829c8dd71bac6db49fd83ce27f27b0c6c71ec112e625c85230979323602d80150026005c4b94a29991a28a281cc47d1be500be05c802ea06f0dac7c34a2980b6004c00b8015145140d6563823d167d2fe602d8bf89c0b00547025033917e257a4dec37b137940c61f48844a05f10942af8458a04b0c64406502197f634327c1c33106720c0c06c4f658ef21ddc5b84e15808a0dbc12b4daf861604241b983609aef00640764d7586162ed481680192019357e1de8ef49a6703a4693c37d0691343e1b883449a130ef44144d078706207266fcc1916c5311638f871695331c8440e4a9583ce08821eac3d510752a462ee859695130a443b34a85878e3de47c54a7d846a0d7253cc01901e129d64e58828858f104c20c82c705e529c600c81e5176929b63d98845059e27a2534c01b01d9236e6a588448463236c1184a659f2a3e0c25d4a2792b23f4a4f4c6ab0e051b561858f648b1b0c4c6d7443d8ee21ab467486dd075e07dc1a2433b83ca088214ec4290915016e6af805a813f15543288cbc80b7016c53c858d0bae2a4204ec847034a168a04dc3cb01331894415407f8c4610f42bd405b80b62a4203ec4350b01016e02d85e5204101ee1bd881c80bf0d7c70a836280b72a4402d8a991abe163453e854d14ca0cec54a809f013601f403d807f053a17843518c4514ea193404c8a8100be258c65e85a3151203d404e89c912b215ec661844114da2a141ba87211031027665c8c2914da29c41fd8c2a80bf153402f8bfb183215f42bd8fd5104e10d4220843d086e0ebc3b782a9150a337c37a8721102a2a24687846d0d6e0bf4691408f8daa111202dcd5f0b1a027c04e809b1a0e1a8c326805b10861e943fd8a9114fa2994513808f13d2178439987410e4e29d45428a69151227e423685571279016e53e859f107e01fc03d809f0136357c68386a30d02193419d8a950b1a15342b989d713aa313460c8a910bc229d465e8a891aee016c4144d07853a2a424a5c1ed0759016e02f805b075e0f1c1db8a6d14e20c34406856f0ada181c077894b0756079c1a5497f8ada203232fc40d12fe197a66ac0d3067131e607c865b0b45047661e8bf302392e262b78b8894fb29f48128a9097ff275c4ea8959183231e42bd4b5181fe3f4a546c3b7105121761e48410867721a419d478b89be182a19dc33b15210e763928b50867740bc3b7809f013635d4351864d0b1a172c2eb85e10bca0e7442e8837067634cc5448d0917fe2a1219dc3af14ca29e453e805f00fa01ec03f880119aa2a143c58a8d0d662a24390881906ce0cec7628f87086a2dec683805f1c96349c2b88b9486770cfc19d86f916ea10944064cd58d5a3354546439d8b1a172c53e902f1a121e141ce8a84a05f35d441948cf919e0722816c34901622ed2815c42d0915097e1b2825f06bd40a63c28ceaa04f0714209405f80be2a426bec6171851347e0b383aa979b1dc436e475d826e03ca39cc68d0ff1026603e807b00fe186c3328a8080bf027c04c807f2042017c54286bf0d821b0c5e68a750b9e1ce424884b70dd61d725e6c05f150a1b0435f8a8920420a7404f809d013601f403d807f1a121ccc54a875d0ede175c43585cb0d4629e43fd8a7d0c9a15343e98cbd188a258c5408c19101f186c413475d813e027403e807f0fee1ff442f87d280bf40842eb8bcd0da6408404f809900be29e4811875d14ea173c39f8d1e8ebb1d743a08a692042203c2208bcd15121aa404f809d1afa1fe43b786db131a) (q (ReplayFast.packedGroup 6 0x46663878f1d073620ec1fd8561003a0fa421a860b099e137422d8729231b2d34630cb45166e2cfc5a58ff718c22982759ceb31689462e59a87a716654616431869c8e1f0074387873f0e661172387c663230a466400e873508b213ec757871f0de21b1418c83e92316184438783a30f4a07d41148b4d108a275c697918d167d466639a86790f8a462c38751858cc600741f1845f0a02117425791850fb61a728cbc6790f8a46128cac6630c15464e8728b34a3230d141a5837301dd463e365880ca31b33d43838b0108da2c7a6c9cd93166a1acc599518b8d8a16328c4c84718c21b6a8c3c611073620ea387c6f10d8a0c6400e845909f6140430885350746123438781f4a30b182c2b0845f08ba14042518534895712ac8c1c50108b1460603684d71bf142568019094a2ff06ec0da83aca2fb2d0430d8b28a2f711b42a68495178e24128bcc20306d2094a8bbc31b07591e2e2b6878aa2eb16ec2dc852f205545ce11687ab8f561c0a89bc015226d45c628085070d4d412e5e08e9f0b06412c2bd516f8ac23c746c68612a2db1eec3de8e98a2d71fe43f982d7055a1cdc17d4c8f8a92323a8b4c3071201459e4048348a2cb1afc392820f16e9458e10b834c8b8f03a42e351618d7e1c9438b4e29829238a28afc1010709142e35f87230a1545760dc8313075a375415882949ffb19fc33e915d048a3ff4404831522121c727fec24506ca3ff42da8dfca2bb0c5c00982452145456e0208364a2b30ef46848f2f0725455e18a8080a2ab04242e685bd1b9a213c2018ba697171f1c5c550938b86424a8a9c23906c928fe2008403002d03b62cc8a3f01d9454611c8362a29f166c0958592a29b1cc423c8b64a29704141b1514989be1d92884c48500853ff67fe83652146442488a9143007d3ff62018ffca28f0f1c209513986ee013409e5135a26a44e21cec6bf07394516365871d0f821f0c00a5143890a1c728a0cbd9227f043c88a513d85b61fe289dc4bf0be944e60df853305d244de0098017135944d629981bf05d20052899c2a105e2095a092c1c7024944c6087856b0b7d44be0648990a25b1f043e18e98a2571fec3f982b905f544a646a8890a24f137c858512586160dc46c45123890a121c0098042a24306340e9511f802e004c00a801ea23b0c2c1b890fca237218c42a4e6d848a39b42df4511832603ba24ec4990a22127288cc30b06e2412288bc06d08ae164a88ac6cb0d9200fa889cbb501de019c11051118e2e0914514510f8a46122264ac2fb192944362ec90b50b2d442e10a8348a2131f3c3e88e98a20f01340a1510588f616f2881c54d1a453ece3d78fb2a2031e9c3598ceca1ff36ac42887c51d3143f611e8360a1f7186c2fd4f918fde1f8c16042a38546183a766c561195a0a8e305815f09ae01b20bcc3c7124a27244eb8ea508262d8c65c82a31f2205e476642b3900e1db41598db698b3104462c8330a1f30dec1bc8048a1ef171467f4f738d4e3dcc34e50f1995643c441a88330c8e003287ac399072a0c1418383c1077e2daa877c20f0df141d61f69074a1cb1e9c6b48cf4a0eb43d483a88470c9a43942af8b2110d6303440b8b1d0fca3fdc34e8b1f0c82336a872c55f20ea201c2a590ef16460edc87a8b2121ee21143d2886b181a205c58e87331fee2c6c58f86ab0ece240c13a90e4a1ef157c87c8b20a0eb201c2a585610abe43bc59183b721ea2c842b28563003e07544ea8c1920ea1dbc41590f721f30bfc60b8ad2a1ef2c64310861f13aa245c60c89d714f6291450383910726240c7648275029e1d4c4488b1f10ea1dac3b386af0d6a14b458d8b1d142a1c8437a50f58abe175c59050ef8abe2c842eb90ef0abe2c84432881aa1df157c59090ef06ea2b4a879c837106643c63cd800ca1df157c59088650bae0bfc2af8b210a96205c39987410e4e2c6c55e8b1d21db271c3558c249c771c5c71d8718a1d718845b850e9837a06fc67c50e7851a0052872c9190721438e3e88850a1c31e5467550df8fda1a8286ec3f70029436e1ec83d700d943662608b709f8321a47e048838d5a33a43b88882a1af194467650d588da348a150c2a505413fa63dd87bd00252a4606e8a9080b7016c7f4438180b60e02789c05b1e25401602d90049f83016c7e04fbb80b63eea7dac05b1f69003602d800c9d57016c7554c2180b630823c7c05b0f1d1e4602d879098e7016c6394c3380b630ca668c05b19a13a0e02d8e829cdb016c7364e0180b638026fdc05b1bf5380e02d8e029bf3016c6fc401580b60052009c05b0025005e02d801698c7016c6314c9380b6324a629c05b18a534e602d8d3899b7016c66d4d8780b6361a4dbc05b136d32ae02d8caa9947016c651400380b6000a31dc05b0c752e8e02d8ba2976f016c5db404980b60122025c05b00952e9e02d8ba680db016c0364b7780b62dda5bcc05b16f1434e39487c108fa1c6a868c05b1c0a004c00b801500861c6a867c05b0c6e18cc0364bcd8d5a2f32866c3771c8d432e1b58f58a1931b0c36289aea18f0af41a54eb780b6005c75b50c590e2223c1808e44a187214481f8364a183016c10d8f7b0df2142478950bf90d6162a801c05b200542f615d819507c942ee15f82bd069900b63eb802c9d73016c00b8eb8a083016c1b0871920821c5a85cc189209d37560df8dd49187) (ReplayFast.packedGroup 6 0x9928d7cde1235a158413280bf0e1e1e2c5c4860b010602148e38f069bc3099405f870f07c646bc80f8a911bc237d4299801708ba471639f89ae9beb1d943b488070746184a6f0c2e916ae020a548c60b0c22201c1d1876a84cb09946f0844f0e1e46b405f86e723662a446fa90ab8e663c1600989ae952346cc6568a9102d2019c85587670f7210126f0c0bf04ca1b9c8d9870f1e0a06fc6fa80171bc142b62b391d49e0b02fc13286e70e1e1e2c6f0c73510992a462b78de1002528be0db80810ade183a426d1e9109a1162132c2650e1e02fc51791ad080a1c3c05f8a2f235a1994251c5610c16183c78391c1234d099638780bf145e158417482e105b646cc1d08b571e0a202426b8083095e12b4548859701c60384132874504463dcc43384a284cb15842cb8ceb0162038c16d82e105ca0d842518265070928be1f191af074228bc8e2860b1bea14cc811806b215928be1f18a2f002e184c22f8807109b01ac85843a185d2382485640bf909a02fc37391c90ac20e848b751c9909a1ccc8e451f19a623fda8e4c70f109a472405f51ed9712477430551c987f6472439a91eca3df004c295901ea3db1b9c189864d12fe1b9c2c691e9203e1c7c00f51eb862625fa80fc56f203d007e4d689b5003e26a44c1910112e547265c491dd2391479e5808ac5167a2c7c8f38aaca203153488051e989f6108c22c51e189f6108c5ca51bf95e22b7417f83928947038c07083e1058201b205fc84d0e6602fc8df884d0cc21b9c8f0840505d20b9404584a30e3a0fa439a91e4a3cf11b476c51bfa3c202fc202808b1b1a1c3c8df860aa3cb2d345a28b0316422cfc8f1cff708da32fe6988cd2817f2134373870f197e158433280be997f199465f51e1811236348d751899df62d32765c2ff1d953bee5898af1168a2c8459f8add05fe1534709c6b31c263fda65fc84d0de21b9c3878403017e202c2b6856f008200f401f91dd06c218448e0816900d2061c0c184591df60d2c257873d027a0e1205fc80d0c1e182c05f91dc909b21342b08cbf0e1e45bc0b391dd0c160e6c41d91ad231146d68da89d6a31319341f4843507ee0fec3319137002e410c4d4918912dd477e2e28df0a3bb36342118084a0a3414456651db8b824742846d08d15b1462635687712311476659d8b4f164a2c1c6f5905b1685475e3d3884b1e2a275a8eac673002e004c6f851d18b7233fc74c810f0902010a251c4a3239d32fe42691ad197e101417482db23a21ce48b791c11d011ce63458738a3a747048b751d1909a15840458d8d0c15473e2108488a3972d1c3d38b40997f1994426916f036e47042b0860b09f6108c8d3845a909b1c3c4268cbf23960f8c39f845d0ada109c30983a1874220328e5c3e3235e472c33191cd80263ada8e5c3e317124726305856d135d471e39f8eb6997f0fdc426c70f109a0f8c8d7840507c6471c5178cbea38f19e430591c58ada15bc0424cbf8cca1842517c017002628bc22f4a11942220ea426c84d05b60ba48dc8cbea387061c827484d87c61c3c8df8613109a182a8e0c0b31021213604391bb05b60ba48dc84350ff21ca439f83e9109a46328dfc56d0ade020a8decc9f169d46ee22e8461003628ba8dcc4ad0a021182777c06900d60f926fec4a308421172387ceef0e1e37f48d690dca36f0f1c56b421184220b02777c70f1bfa46b400a8eef0de22fe400a82e10d8a0c540fa51ad837e06dc6564eef9dde46b28dac9890dbd46c64e58a8ca35b021c6fe8561003246b42578597102245ba8d6c0871bfa007400c845b00d205a48b74eef8d9e46ca6fec70f003a3bbc6fe86c50de246b400a8165037e18446c684d7172946b618c82e5230f0a2c0fa4dfd9dde1c3c00e843507c611742518dfd037e43726feceaf07d2461c3088165002a0ba41fe8dfd0e7e4632777c01d003246b440386e708be0f8c0348eef0c1546b638791ad0e6a46c28d9c2e905c21d9a8d8c70f235a12b4251801d086a117c1f191af00d200541748765236237f439f8ceb07d246328d8c01902d2184400a82db05d221343fc51ad803a117422c86c50de201a427d91ad235f06fc0db8610a35b006400a8bf902d20b84309880b03e946ae2018401002946a6044808b080920460c281688e1f0224387808b1022101252ecbf31fed204640885610e1e022400c86790c163c742678169030a29748d3c4af0b2d469617f88ba94bb158400e8edb08b5204600e881114ba133c5ca40f18282050c0c580f0a3471acc38151a18ace16da8cbcae70a9a2b92306c01d0032159c306816900d2116425784a30b6d2976044870f01161014408870f0112007400c8a5d02d201a45cac73508b12046387801d1021297633c861090230f8c0458089232e1012387c3190e1e15845ca870f0ac20c6400e843514ba1cfc22d806b09f614048cb8811203307ac40648118ac2182c33985330c9a3abc78e839b10760c6481281f11021338e4c48d2f233e4672408c7271b261d0439f808b07d20bec3fc881106c20d1407a9019108e275c4c48d2f233a467c5828b23168e338c5a0519f9b2646628cecb3516362ccc57e919b88da334a8ccc6df14c22b6c1018ac4a0332c1c5a78b25168611b464f90190b4d29763878f1d0736466429583fb169a19341f4884713ae262441d84351d5e2d1459b8a5d1695))))) (q (q (q (ReplayFast.packedGroup 6 0x19343318667003e496e00a828b047e07d2093c283091a182c308869f0d3a05940e987db23fe46c40938f04a46f407c8c08a4f24121eec91b8eb6a4b31cd422c8501230b19948c252578f7246028eec30d09f60f8c80186f1074a30c489a8167200e0a2414291dca4ab213408952538ac248ac2cb5249848a0d7202fc05f2492175c7408ea9240a158439f92519e0e48aa927d223201949365998ac3138e2b62925cb590db531f6185837518fa20340f589e4a493017c75492478e7e1172754c73300bd058e4308ea880bf058c02f87350c563282922ccf5168941968328c28a48716dc2318cd2a41b30a447389609f4720ac1db8cb9159935c61db83c7159918360828e9882c733ac0b142838ace1984305416380be1c7c39b873502c60a0c05f920d1f46198422c806923d2159c3068611209e35c42df83650916022c123412986ba04a41b2524187da2b8a91fc5d9202148f65818b1322022c82906c05f0e6a483438f8283246b0cbc5a65207908e481c907521d9c0a3a641b152078f4e485a8e9c5b9231314bc2454fa3a3a63e8a782c56f245d02e605c803e9d1308fc702416380be1c7c90682830112363439a86f102c6158476a432f95e20fb48f2416381123634426848b065e058c22c432f8ace0cba0b1c89b00d23bbc333861102c646445a6918907da2bc2426c1bd1099380615881f4909b06d430842939d122c5a141c05f0dce2134378923f0ac2377c91a87671bd20a0c65682930b2e487478242938d1a1a2c91e4283852638041419206a47f017c373884d0ac2226c406523da2d61d9a91dc667195a128c0d692398fb61f74351484d80be1cd437391e908b221343b2876b149e14043dd90e7246f199c30881ad0d4548ce073910c9bbf13746ef5231a15e37b489b4d0f8616343a8cac4dd232948be40583651c0a4894020427f872e0e4c166827ea45302fc42b5227a18a2d72912c80b047e0d92149c06702ba020c1495129a252081a911c0b1007d487690484d71bd21d9c1419230a4131d94171876aa40708cc0fa515f96462c5456f8c2f1561455e0b1808091370c5c8ab42978a9a3dc2111d20322de226c2cb405f852e017c904902880bf0a5c02f88070ac2326422f845d07c601ac3b2876b149e42c43dd822321cd3fa62dd80b11be137a63678d2ba1ce1d9a02fd205052e017c8fb874300d201ac27d845d242a184c9158ed51bd200647f487690526165c17b87388ec73b5426b84a30cce32b2251c15902c6489c036413586ca0d748af803e80bf0a5c69584af017e48a4228859700be04d43ed82238cce487209ac6670945017e14b8d2b095e1ca491280bf2452165c91584dd08a212b491a922f24660f8436787632446088c0368f9105821a9c7b982f5024e04d402f52358f7a3fa475b52338ece439c9188283239948c6036829301c2020a917c0eb01c601b473989aea45b16ec406810f0d9e00fa915c60b1136184a695cf070e8e1edc695522988be0f8c034806b0c16184c0dc8de91ae2413c7f487691b6e0d92251c60f0946401c05992279ce60202912c315062e26ba911c06908be165c07380eb01c20e148ec522196462d0465e8b04852f10d490682970ac2326422e872919d6486a90fc80b06ca0d741b98ef8a43748445a651d986be0d7401f823f1d310a5e14b920919d5226e0dc91c084b71c2c3a38371238e096c1b1470b901a1c2c1b24297a41a486c14b8729086a2d343268b37168a2d2c59f8a610f4e226a14bd20d2436481405f845b00d201ac33086631b1a199c21a921f0e8e184c6f4920700320bdc11c829705d61e9490891d8a43f184c8278d71240e09141b251bd96762d245a791bd16b20cf290ec4af095a1a7290dd2050c16480c1f1521987da2baa90bc3ed15d94856783845b0a0e182a909c3ed15e5484657883ed2319483e1f68aeea41b02fc3328856a417080c56f52098c6a3262903c01302d148163158c98a407182c25180891b1942ae855882b067a2e62900c73f08c147fe3318534a3f70c348fd4de18e663782132c2890ed502fe13280bf23d7109c8f551fd8a6a005a8fbc7370e86116a05fc0bf0c5647da8fdc319044544f640486cf227947e633a91f9174e213a8fcc675234144d61869134a3ef02fc8e2d1c5193147d61d18614a3e706ec74c4f2f876e3cbc65c470f99722b72132c70f04ca02fc0df86630d0e1a146fa8016a3bf18c403651d5962a153459151c99622472458b42658e1e15b42118265017d47267fb8b0ea38f0dc463e470f817e18ac38780bf238b1cd465051b186e631f28d6c1bb036e020418b80c29e5f3cbc1c8513d81860202855cc2915d51c3e05f862b0e1d37d6174913c9bc31cfc22d4d478ee246c45c38a608e1f02fc64c91b90e1e06fc6a38663002d351e16d82e91a8d1c3e05f8c990ada0f8c132c01b0c2a06240db8168817f1c3c05f82651bc21b9c37891b31bea113c8d691c523de021485551c59d9a32b4144839b0ece46be3ef82c09beb378439a91af037e099405f8de10dce46cc38791e91bea14cc00b90aaa35f099405f8de123c22a4289ad003069537868e48de1235a09948d791c723de02fc3879135088e471289ad1ad23de19342b083e91e0e37d430987a50a6644d41d180170ed6260c78286a90d8e323442589d71a5e25148ef911ea39319948d751c787ee) (ReplayFast.packedGroup 6 0x18c403686850d0e049c3968b950c2e10d417a87f90f4a346486f86650c9a2d2c8de884313aa30648554d19824e1cb400f86870d0a141c318806d05ea1fe43e182e3172a1994330903b0c9a185c37884490582437c5a589811386346286fc01f0a0e18c40368601017e378281dc62b003d3a2656e8b4b15e20ef49054de186263dfa5cac127084e007c2ff92090e59049e00f85070c562e5422f401f803e049c211856d0c15377e2eb8a1084b7364c12d472d8cc6199c00b425b931234bc36d919c84472c045628b1f15b62c443968aac824f007c21184270cce198c00b9209024e096c1114d73968e2c145a08b232426475a111c4230ada199c39f8733044646ec30942238e66175c1114127803e108c2b681270c15284686f869e824f007c211856d0036096c09386131daa2842685cb45247a2cfa66bcb130a9a2c824c0cbf3187a26045838b2516860a4c65e41278cca049a304c2f70c11049e00f825b0ada108c76a8427024e335c2108d0b0cc6005c3e18ed29a1710d490d44ad95ea2d3c1db84ac99af1124211871f050648d24c0d207108525ce5688203157525b65f1822e92970b641604763a0060e92304c23905d5181e84687a7078e2d021cfc54d1979096e8f5801e83e7149429987f8825b34bc4a241278ada3b546ef9209002d007e093812d073e049c66b801e80bf217c6d5401f84b6017c00f812d024e07cc72f861302be378c6f041f384b6049c096805f017e181c18c83a503e63482303c7270e661b44690425b824e04b412d839f8c1613ec6f0425b817e017c30481270e66017c39f8f07203e25bc3a0896d0e4e25cc21a801f1302080c5f7898517e60214041803f008204b490a864d1daa37840358069017e342a093c94b017e017c093825b0c12181c096839e8c133abc304812a873f0e7c4048761203e40ea3b0c8090c1235ca1cfc39f07c60e7c3048313075a0a3c3b089af0ec647ba4a5c12700be02fc6d9894a9a17342c40483649a17495c8c08d0b226d36ce18c8db29297096c02f80bf129618241d38db9863626ba303c127025a017c18988e8873f184c1cf876a82570c64095425b825a182c27d91f704b6049c02f812d05460a2430781650c16137405f8607074a2f6c8fd91ae8c0f2e245cd82bb135e1b3c7018dff0029096e02f8127025a0a8c14486e70ece1bc48d7812700be04b430584dd0c1e059415182890dce1d9c81f86f117122e6c12d89ae824f017c7e08126825308cc1754127825a017c0948e5f1daa36e418c80bf024e0e9414586630029049e09391f700d6007c02f812d0252397c7448612895b2cec5a491d9169d049e8ee801f00be04b40948e5f1daa181c6dc8319017e12b41d281ef137607cc3318126895b10d41d7920a8253017c6dc831923ba04b405f92150c16183c25784ad07c605940af869f03a620342cb81f10251482e5a28b4b23b22cda8eec12d00be1b9c8128db8a0230c6492d4e8982be0f9a6fec60b0c1e13ec0af806c9b7304b402f91ed1cbe252e80f89ae8c0f04b438f805f0e523c1c80f89af0d96409222ec3190d96049c120c2410029096e14281f4825b158409692470e6604b602f8fc1017e017c096856108be01ac00f845d0e86089c25780691bfa0f8c8dc860704b514069058ac884b715bc4d7412d8e3e15bc40580bf2076017c00f86f104b612bc2b084ab23d2159c7e0848d230e116403580691016201c05f894b0ace15848c385e91016201c1f381ef024e47fc3ed86a3025a0d9212dc71f0de215bc40580bf0e6a096c81d805f0ac247a422c850100d601a42b3848d003e02fc303c3e7230e202c40383a703de181c093869d0fb647fa426c99f0eb1096e7e0805e82570a441d6401f80be02fc186801f0256141c2c890cf200636e489a412b803e158402f830d0256096c42684af0b1e205422d8349101a01ac0f587410441213600f85610b2e038c02f812b04b60c3405f873f1e0e4854744867310993a26095805f003e158412d9011017e165c39f8f0701c64954615425b861a1b9c406412b803e158409584af00be163c7448f07203e0c3405f923f0b82495412d4e898de21c2e22b91348257007c2b0859701c6404402f830d017e3a2409587291e0e0a0c92a870a825715842cb8e8901c640440958f070e8e012c90a8ed50cc64714041837124394716186820d002a0a2c11982f7074a0d04135412b8ac2165c07180eb061a11440954e8981c603ac18684570257400c03683a5050a26ba00fd1c5003e12bc22e86f100be02fc8ee901f061a04ac40a85e5176904ae05f805f23ba007c257845d0de204aa4a5c6630d1a3a22095c2830bd20c348d8837302560d7a00fc01f08ba1cfc00f845d0e52252a8ecca6116b233a2744c015024e37fc16c87f89297007c22f806b00be117405f91dd203e0c3414191870e8648dc744894b100e1b4430581f10cc647641b2837324a93a2618682210676079c1d2833f06b9252e02f80bf23ba007c22f91b900d237f48c3901f061a252c305866324b626ba4a5d01f061a464481d8283061a3a24303894b243d3a268c386110d3a0e7c3ed81f523fe3a2291bceaf135d461e0b286670c21007e399801e909b30ac1ba884d23b1007e3788e65003d049e8c38014803f017c18680bf23ba407c378873508b201a492c850100d61b9c1419237024e)) (q (ReplayFast.packedGroup 6 0x6b40c1801f03a612d40998594a19317042c94fc395da1e9c5774f0181c63ea2735cc0b0d86488a6b0c0890cce36526acc9a313b104d609a86ef8f2a18bc67544a9820200fa1c4c6b50e0106762df84a90b7104d65a683890f061b0409a86ef033a1bec10e82152162137c4d7856f1ab12e362b080eb23d528660ae860e833b04d41c487830e6a1cdc3778b4b033a2c0a126c40d12a613ba0cecadd15e20bfc1de8ac7167e1b043a486d307da29744868d2f14322c842368b8d033a2b7457882ff077a2a3c50d88450e0e27541268c19122e0cdc3878ec9105205f427b8f22971b24345c68bc49433159c50c8aaf06da3bdc1998b13018a3f0a52ec91913ae0e4442289c184ea2702091c1a7024528861de82ff07211ba61168f00833b1e9451087668247067409144ef8932126c277853887130e245a643c1838e2dc21c4cb4b14ba04d439a87370dde286c52c8a8f167e2d145818af10f4e1acc37491e5164234fc4c98b8f1832267c4ec88431ff619341c48af1151e296450d882b1052185c3b784f70ef238c43128b130ac2015c2cd860b01c635821c4c3bf07820e247358e308dd32cfc5a287a7158e2a3c50d85670dd235bc1b3837321922abc0508961076e0fb44eb89dd1a5e22240b48cf5082611ac23381c51c9d1ba618585671ade1b0c36286e9249e459a685c93307e51bbe37780be94bb04d439a8b4d1696297459f8b4515ba2bc41f683bd23ca3fdc2b3866113aa183c48b8147237d2d56069836d024129765a68b4b0c2e2cfc5a2870f15e2270c1f68a5c8ebf0eac3af901f0c26202c2b683ab052226ba372c2a30c22202c3af83aa826b04d437786e50f061cd43cc8c63241619340af83130b1a342c5aa83a69a17016c0c88fa91a162d32905d20b07d216348f25211a19e32b2905c15f0fca1f8c18983a700b6481e0c686a2a40310cc04146798cf22e428ffcb0508da2c8a8fec3d70c7547ee25f875aa1bb0fe486e41359f8204d268fc31b1a3d47de18983aaa3df46cc0df91cc98cf319c42251eba19e166a8efc56d23bb183c305815f09a601b28ecc617097e182a6dcc16717123dfc8eb44b1a3ae1a8c25886a0826b04d43608e9b23021cdc00f91cd1b720c3437d821523b136e636091811d36473437d816513762dbc6dc821f07f204aa6dcc2bb042636e41d551d991d215b42b780809d371ef474d51d78c5a477a8dec29d0b7d018600b8e9900c1460626e87bb0ec904d65a69181026a193439a8b3f16062d1459087a71ad335a469f51918c56164a787c3cd1e1d46063308134a077087489a4285a2620a127b2cf7f219d04d609a8561003e18ac02b8b890c16164c2cd85d91b96358686486fb043a085480384d3135d293e3d38c908c0f136400b42858dce16fa09ac13517121cd400f8607050a0c34864880d0df615b410a89ae850b2d3450d8a59151e2cfc5898b0316962d1456e91e5164215341f883ef050a11b44e48c5501363d945b1494b9516295450b8179168d181e09a85670e6a0a0c14e8b89149e16fa240c2bb07cd04d65a5801f0e6e1cd4316863100da12043038135091a0c4c2b6842d1019181e801830d043a0d2c37d86c30d8a488c4a5860716ab0fa48f24607861a0d9209ac61716420a144e489d71056475c1d783130c0e1bc47bf83a50c0a0abc09a86c308650a1681d8b3f08da2c0a09ac3a5050a252c09a44818e6a18b4318806d0ace1204801830d043a20341a586c30d8a488c2df829d16aa010a240c7350c5a18c403686171ac2118c14e903b1392275c41591d70902181e1f4860689031204231903b139220ac1d78d3a8903159c30a8167050a0a040218481024d40ee6978169169935862b385bf021e293e2c686e78d861b1401f46078c0e32e457046078c0e21120b4cb3f19a62d12093c56d002e059430a401f817e007c09385070c5605a2257d01b1a4105a63948460824f1c7c05fc01f0c5e40ec00f8507215640ec373801f0a0e117c2b6801b08c212bc8dc83e3024e18543188a4f017e05a40d68d60a0471f1c42a4a4f803e141c81d86e708be15b4093863107c6185400d8461095e46e48118617086a02fc0b481ad0d4a293c90891bc817f40ec00f85070dce408c1f1845f0c6201b4132801b017e10d47c89003061a0e9415791909f232d2c9058d19878e2b72373cd190dcd252e4a582468dcf007c31786e69d5341fc61446e7824e48a43734b5790562d2a373c6e71d52108c2b68127003e112421086171f222d5c3d2904f96962d349068af09f23185491a81890fe3413c2df46f19016180c7bf46e7824e02fc39988570de240ec093801f0a0e1cd48f484590ada108430a818902ca01b437383d71d061fb43ed91811f211b9e373858d0fe1475e65c8ada8fe340ec373873523d2007c283812708b215b430a818900da09943788617086a2d2c3f887a516422cfc8eb899317f6343458951d7968a34fc58151bba3461c1c2368b008fe3007c28381270ada18540c4806d02ca108430b80bf0fe246bc00b828105d60b0411483af105627246978b3f248a2d328d7c54123fd1fc63f882f523f91d8e89a830d055e1d8a8c0c28123f9437e021803f0b7942ae3999200a1070ac43b54d6b9a7e11b46b54127824e346600f85070e661cfc315846092970b7c4a54127803e18bc0934b958f8e420a093c01f0a0e) (q (ReplayFast.packedGroup 6 0x2564678904a9737160c2bd80d519cd2dbe463861717122e6c4d78e731a4e1f6c3ee81650d4606c47bf42638266193425882630fc61f943728cda84c7098c09944b18f1212c2105c2891a3e082c4d74a1984d201b45b78a19135d232622086ab013207f44468e5b128e2404181886d08ce232428b84cca1330f4410b830d06890efe3be83bf10513d5660c8c4f0ac215cc3268771096a3d543d387ad150e294484c8afe9d430f4410b8d0e99b3475c34e86a303a2060c66c85e896df1d0c106830f1a4e07340ac8a110c1e159c5b741739006154c1a881d703b227a442087b307320e4444981731d4142567b5888c9a4f1b3c8c08b5796ae0052605c01d0d9a449a50cc56f14312dbe2f480e51a4d2d5e3de8de8850f1584035862b00ae1e2c91d91c1216d082e10582870581233610b856f0c1e02cc8e346e582be475c90386e484c7193413148c78d9a137c8c08e9b024d1656186909500d9098e00f826304d3151c91442638b2a098c134900489630f4417c84b08b2b0c3480184b100da475c0af878b17120eac148803f0082302a258c289042e0b02099c133119a1e7431d87850fc604d47dd918c826723343f18135166e1d1c2f58b4b026645b432691d9118d04ce0998af1169604d4466876f166e2cfc3a38cdb20ce05bc563864d0b2a2d2c5898af1151e286c8348a8d16de270c3118bf3111e491a099cb4b026a2cdc3a385eb02662d2c46687e30ede2b1c09a8b37167e1d1c3c48cdb0f0e12c48d3914915b912c609a8747167e2cdc563919102be475c25886610ebe2b741018b4b20d234641b48b568ebf0c34801875ea3231934258c15f23ae12c40c686e4919b04d4466919123ea46365788ac7166e2cfc5a287a712c2275c48689c7231947d67e088cca3232174466518da4362b72466c135166e1d1c2f58b4b119a04ce8b688c70ac217ac8b6864d168a2cfc3d384b5132605a42318132a2db2cfc5a287a7151e286c5d788431a6205a2463cb13026a2b1c3a38135166e2d2c5a28771167e1e9c83b8af1118e452669b8b6d96b22d8a463c135166e2d2c32685eb070e231c5b68b20918f2cfc59b8b450f4e2d2c83486ab151e296450d86590cb6153446383ef16ba23bc8a4827d1e1607844d88992a2931dc43ac888313420f2c4c4916c918f2cfc5a287a7166e1aac5478a59231a3fdc22189d713aa34bc481899f19ea45cc78588c716b92db659f8b450f4e159c2e484b52342264c2318168919b04d43a38b6d119936e618985611b72495c86f87bb0f7a47340b28f7f2421437e70189af0d9a45226dcc3f907ee473426e87bb23ea1da25b6c01f232123364668135167e1d1c9138b6c9847059c18d8db918460eb433b828f0025380e36783191c052db609a8ac7166e2b741018b4b167e1d1c68c836920d2437c5abcb1316961aac5478a5914362c842a68b570d562db44eb8c6924892db64868f751ede240c19c843b06062db292bc31b1b71489e5638b3716262b745a586ab151e296450d8d1906d2437c59086590cb615349138b578c46487c5ac8b56a44f41a410186ab248a24346978f7512060ce491e843b060603549135245939205e48f7c3ef1fdd3cd64868178919b04d400f874723222332548c7b108e61c02466c135166e2cfc3a38b130e922d2c3558ac7151e296450d85eb20d23cd45488af120ce37b4832877b13ae27543128d2f00b222444a690df1642233426685150f621c0286fc66121bd2336355854d12620c1c1828875087611c446651bf87f20fdc8e64a918a9246fc8018f011522199c33191cd23de0a3c36786cd1a3e26ba79ad24516962c4c32690690e922a3c52c8a1b15222bc41f683b716de1894311888f248e275c4ea8d2f247a3adc86f8f34a48f0fb43268a8f14b2311c42287b316ba196c86f8b20a0d33b1c5ac802a9d6f313c48b8ec7112a223c47a8b5d03460e54834839296df2bc41db864d0e921aac5478a59143617ac415920d1392270c28f87b31312487c86f8b210cb615345ae890112660c1c18284cd10e23e4c21d88cc9523400c780830d16de2e243c58a91135e137436782911d360eac0b28eb696df475c1448b6f1a3e0eac4d786051d5d3b368678ecc84230a1c10851a7a19e15845c680eb234d48d65c6806c9e030c3480192348a8b1e1c26b854508a218cc2864811860e3e4a20bc093012a105a251ccad0f163c047d484a3102116562b085d50c56015c7d88a11232a1e2c3f187db030606b400f813303a637a42ca80dd008549162a291be9d73004c75c5235874e0e940af9234a37f1e1c00f9228a2db487c44750df8a921724204811122da437c3c487e3237d26fe36689bea1bf159c8d085b908f611dc0878de921bd48f611687b313d148de27b86daa46b0a2403652298f0e135c316850ca05300ec01c870490bb18bc81442f185e2217204cc3cf013146462b085d52321344621a8d11017d2a561578a949fdf026c7f7521f88861dec36d521b8c5e21a48794e438a2e3d8a5d7c84313aa267c60c89d7131235245e68a6119d22ebc27982a502fe14547218f62887b313c60c843c918f24cc47788c6a41706b48f5c18303a547962a485c90d39231e463800709921d5c3ad87751ef947663158fb0a37f475c34e516784062f3225ac99f18320cf48ec8bae8267158402b85490baa18ac7d88a110fc6) (ReplayFast.packedGroup 6 0x17240304739909e215c33ac7c70806410a0cec675037606dc30a819d23791c3e3178e228c6b2d041cf8b148c531d9c40483ac8b4f218c05f45958cea213a2bbc56d137d146e081803e89df218c3dc8665109d133e9158fa8899324a47fb44a38d562efc4f886da87ab34bc67a43bf87da0ec417f8a5c877701644bc862887470a440fa439b8d9e07d2197cd8710650b1e72d916910d902fe05f8b4c851b0fe41d6428786320eaa141c62f10661f94903800284d30b841d3425f85fe2402119c9551985081e31a8cab1c4620cc0018d87030e45bc7d441d7897e09d43ad413599b61ef47044133989e315c2bb8930817f04d4099874303ae364c59f8b03168a1e9c10380be82d3349418d880c817f02fc0b486350ac2075c0998743026a32b43058cd11e0e0a743f18fa9030a08cc3f8832e846718d46568fa9016620ec2b085930c160f540b283d721b60e6c6e591dd099e453c09b89af239a08cc1b1416983ae2d1459f87a702661d0c58181351b2605a4103c64d1b6a275c697894504bd05a609a81330e8602fc0eb862f166e364c1348af116062c4c2208b45167e2a3c52c8a1b10d2486c56e82ff1ffe275c4ea89891a5e240c48b820714b605a42a5876f08d60fcc41c4269817e18bc4348fba84bf19845904207989e24c474886de83af217405f412995ce0bfc56940bf826a17ac09480bf166e45b45a5411b93fe29cc58087a710862ebc65f4119862a29f205fc1330e862c0c0948b4b167e04d459b86ab151e286c0eb85730bd605cc1418b2108da02fc5788ded13ae27544c4890d189a34bc60c89171a2233c4479894504521e941df828d197a169c56e870f100603d475e83bb02ea0d9c45d83e906c502fe099874316062cfc09a81d705062c84236862b0ac246540b98129166e02fc103811913ae31342d380f5062646fc12f411995ba11b43158b4b0d56265c5478a590492210c42387a50f6609a42ec8aaf1a320dac1f88893081a01e44bb895311fe0a1c491893f12c613bc65e85a70236046440182c70efa3bd2143cb4b0ae617ac6278c1919e232e45b186270ede05bc6dc828700d90d466f68acc851b18ac2b085931f5203ac66d806d09460a1e17c8738850718ac1418f070c5615848644097812e024453d846d093502fe05f8f071f1a336a103c4b1040d09a62b08592840f433c780859500da0e8c5c6875f017d075e3a48129026a04cc3a185eb143629645478b3f166e2c0c5a58b130d56265c0eb8add040e258c4ea8843108e1e941348ded15e109a61f48b1316060e7c5908c230cc22dbc86f420788821aac6278c191782487c7b5809903fa223444889471cb61334498830310ea119c47b41d796962c4c1348af11c2e2c4c3558af10e862c0c2208c4f18321b6c3b78ded13ae31341cf8b210cc2081c0eb426996961d0c581826912c6275442188470f4a0fa4780878721be0e7c6118b2084d312c43a18b030d56265c2208c4f18322f0490f86db054e1dbc13489d7189a0e7c5908661118d09a65478a591436210c42387b31fdd098e67887ff00fd082e194857e8353189478841738f0e007c1344129826a04cc3a185eb14b22a3c59f8b3716062d2c3558129168a1dc43d381731626082c56e81a915e23a24684843f087227244e589c31a5e268c5f981690eae211428d8d0b099106a65a28287167e1e9c3558b03151e296450d83871eaa264c4ea816919ea211428d82cf035201e444c88f504c50a1e6a28b591ed5098e3b88f7d11061d641e789a1111a2624678420b967e1e9c5a58771041641dc578420b8ac22cfc3d38b4b160619347aa899313aa34fc4228b2107d2495c75090cf242247746fe860b1f5205944d785c7200e012c26791c482e72cfc5a287a7166e2d2c3b88a8f14b211048388c6114c2416c28d81a9130a19745e182cf19e904a65a5864d026605cc2b0820b15ba0a1c57882ff04c6433c908878b0c16051c26b84dd00da05640ae91cd135e1ef417b828d0252349c1f4876f22b1098e09a864d04c50a1e3268ecd0f1236e2105c1730ac219340998743026a082c867878b0c16485426b9234841704cc3268173041604d4131c789050d082e2588ecc82e72d2c09a8b37167e1aac099874316062c4c220820b02e62b741318f6b0efa492a131ca1b14b22a3c57882ff0d56098c4e4898912b2240c6788bc10aa615440fe88751122189406a8e7884c72bc417f83bd08821aac415862304c61b7c4c2898f1202244c2ba833684c72a3c04c8a1b111a23b446082ff077a11043a486ab14b217ac46481fd12aa396c481891904fe068c73d815282e704cc3a1864d16de04cc105864d02e6075e605801f23ae28620b9c20b16960a6418e8af102661d0c5818135166e2c4c2208b3f0d562a3c52c8a1b0c9a09242f582071392270c4c489591a5e2fac6788bc102e615ec4818625060a44a20b9c3510aa2075c0ec89e91082147c87a81a302e5081e14c831d15e21d0c5818b1308822a3c50d82491afa1e2c4668a8d013626bc3bd889503aa39cc46b87a5040e46d44b0420b96262d2c09987430c9a098c1058b6f8fc61f943c48cd919b5082e10588c7918e007c13491d700da0a8c5c4815f100e26bc09582911a4e06c491c87668417231c56e81330e862c0c09a8b3708822cfc3558a8f14b2286c14c82f904162dbc65c89c91312)))) (q (q (ReplayFast.packedGroup 6 0x2bfc21a85e1078901567398375076e0de46c38055141e293454189ed16362b5c560854d05fe3bdc48489011b2631c459d92191cdd01564358061102e1aac7398375076e0de46c380551a8e326a02ace7306f217841ba83b706f6361c1b3886b00c217ac2a688ff00aa0eec4fb8a3514d62a745678ae1156a1d2423683ed18aa27e45cc8e09127e24f491e86250c463adc2ab48ff90d6058c63886790802100c8d588ff044628fc84480131326262c4d8413990d61524647869d02723e5425d84212409299643585490d4a1a740c791d703a602240438a651d231ff43fd87890fa5361e57283b7161a2c3c1b3837506f22b446c38abb05fe363c58b877118e22c42744c54d1cf70db423246d98db20cda739c0611fcd377e74e8dde80ab0bfc02a475f83ee3e8202ac3b70d56015473980d30666243c484890d171e24043af8ddf052629ec52283ed02f139ce5598a2d14c62a8455283ed02f234bc6ef4e719d923cdc1c94e6f86d6034c70fceff02f138262a686ab1852483483289c90f621ecc32d8959120622742bd8305060e3f1a6fec54d1bda386c4ea4c7d857601b25dac30b0ade15b47608c7d1769377e2a686ab11f22e1c2208d5322f61b6c3d2907c81df0b743e940b3816606140774d078ba6341a6cac6ab088202fa5dfcad915a22b5c5699059159d0306060801b0ade2efc30a4521830e06346ca86110a421a8a141c10f201902fe795857a80c3018405f886505063f2a6e6cae1160e2b2c1498da09afb21945d0863b21e5349e74e89449a1716fc898803e99cb158431585d70b25221e4438700997f488c4f24c9f88822c1a4d7c2b5056e0d2a3f8c0130fe10ee60fb8ce480c302fc4d783b9168202fc0308c711afa02fc3998b430e822b645438a5114262b0c5769217249a0da479a482586da3e1a1dcc0bf135e02fc399806118e20ee459d86ab15ea1cfc583874115962c5c4358cbf05262d9c6938ae0877302fc4d783b9162a02fc3998b390d561cfc5828af300c21d044358cbf164615345b38adf0a020bfc68543b9817e26bc05f873f00c232fc3998741104a283c5268afd15062c345758ac11636153464f8ad705fe0ef490c836902f22564486890300fe0ccc73786b50771327e3998c9e904b02fc39f8061197e1ccc3a086ab1afa20944fd8a6f15ce2adc572919714722b8c566905108da11048348369078e360c62a8f750c464912412c6ab0e821cfc4128ab90ebe387c56748258e82361c1db86ab104a351e55e8ad306d20bfc696482588820edc355886b0e921d04236854d18aa36e46a38825156a0bfc81b4db98bca38726c3ca0314ee290455d8ad1138e0da41f68f349afb018405f87330e7e32fc64fc86b0e822d9e62d837514c217942b7856d193e35d2412c54d08821aac4fc893f127a313c5fd8e1b178630f45b38cf10db6343451a8a6b1aa648f465e8625104a210475b4d47953a2a6c693c2ff0406342e4808ce3930a2f02607c441068e0d1406281f7181d327e7608c7d83ca01025ccc46d18aa0fb41db86ab132626646278c191262241c678809b196a32f43d98eb694c30dd4529830b18fa203480686cd2445018605f886b017e01842b0862b0bae1a742c987e5003d018605f87330e7e01845768b33167a2c3c57f8b4112bb11046a34061817e1ccc03087410e7e17ac65f83ba895b0bfc1d88d2c8777364c67384ad16462d3c5a38a1f15262c1459c854d08da472c2208d8b0e021dcc3ba899317f60eec68644ad895a2c045838ae31a162bf2256cce71b2612b459d8b1b0f3e467490c854d08da264c65a8930895b339c6c98441095a2d2450b8a5515162b1458f8b99241e41a42a6846d193e3154530877b19c60dd462d85e51aea479c0fb895d127d338e6718a7d06d24912530c25b1f1512b63b884ad164a2b9c6689076895b11045308985178611b466984ac99cf2c545728b11161a2c5c0ce8ce69a1726e4673c77120ed3366220919e935f158431580570bae377c4d7859687770eec2bf4cbf8b96159c20485b7053a32fa668cb250f4e2c7a64fcd93128a264c5c78c4f13b221148e48441193d29f68468ae093732c043d38b068f3f462c59d419d96221e9c58b4061817e217c42787d5003e26e405f885f109e1f1c3d2867900c2214c399873f033a100c8d58a3f191a447c009898312de26a44da846d0882417a31cc79f0c7220ca4dcca7d0fba26e253eca7d10a90eee0be83ba997f182c85c861490230c144084cad9ce22c82630c7a104261bea611c21d0df52efe29684e2975f086c8e34b8d830e01b25b7c4f3246d2d6656b86ab15b129f631588cc9433074434f49ff8d66097a33ac67510a527c65bb82b107c9169e0d881bb028502fe05f8665017e169c4f88857080647324f8c40110ad169e05f85a70cf126fe3609180937318ac02b8fa90d4626be0d691c091ff100c20088fe925313f430a48ff8cf2213c88f8013191a005400b87a5135234fc4c148d79d8a0ef485748cd995a3ea40db91c091931b048d9876713fa1bea463c7c710a122ee20184010cf2473241cc31310712176543883b812e29ca41cc3fb21fe430a3f8c015002e25ba3f1c775137118063008f648ebf2bdc57c8acf0a9a097a39ccaed15ce2b8c8cb8cbc8b2b2c3c5848d5315ed067633c873880c319942b38dcd0b2a06748fc86790f8e) (q (ReplayFast.packedGroup 6 0x12ac3c28aeb1f86417247bc8671915096e1618a6f13f628e4579825b15c611b41cf910318aa258c626830106062fec4eb807f108e36d41f8840d16ba253443884cd086e23da12dc5e115e60b0c53789fb147221ac641873f0ede20845b189c91386240c5f983010606211c1bd837907e22a7c55b8f930aad02360d386650c9a27e4433862f106e0c7441982bf07be06343b782ff09561e140468c8b1c9a2c9457c8b1b19a20fb4220884b04b6275a726c54d120a24c448389d5073e2c1c4dc83ed1095322e2f08c8a811b2c340468d91157527e60d386650cc6199c32682ff0bd637744fc8a7b164a281c5228b2320ca0fb41d886230c4a37b44eb89d5121a240c60c89170aa615442ba8ec907220cdc44881d910e927e62a682ff13f224144808931120e270c4ea839f151a48c43b78e4d190721ac39f8549190539c616e87fc9c9b37b45834e45996e2aa2104c2f70411377617f8a7714062c5c58a83b120ca0fb48338ded09ee275460c89171ce1351e07f882694bb004c00b8a5c9a4f1004463c85f118d260e0098017002a260a52ec015136927e65918dfd169d27064328d90937f2be41d88d4691930ec417f8cb7138e2a6a377c85f1b211ade15b87f88d6b0bb472644ab90ca1ccc255881689230edc17f8cb684131d043fa41a780aa2cfc0d382090d561242104c1a700aa0824248c6ef166d0efe4ea89608413069c02a8af116422c4c59f80610c5e0ec417f854d10d227e44808b031212152465b869d0bc62aba0d3c055167e069c3598b450d562cdc35b86b50d522d2c57883b105fe2c4c52c8a8f143601843c188c909222d341df890d137e188c3128208937f0fb490689c11e5512463c1805515e201844648b4d077e24345898a8f143629644128aaf137e0bfc18e82991c8a302c5638491173223562f185491bb90826446889110da23540668333066e0da410448c98f06218c3dc88550fe61d94464854923d122ee45d8852834f01540d38b4a8cbf0fac76541a780aa2bc41d88b131642153417f8901138620a461484f70ede026c48189d7167e0c747aa8b37034e2d341f68efb0d8229720d3c3b10a9a0bfc48089c31852185c4848cb7155e24c44b18a59151e17ac41f8f6316060e7c498896308da16940d388f9171e22c4693870505a2197a7b1c5490bc646127aaca59151e286c3b8877d168a223c7aa8b4d12c237b43d9865b18aa2d727aac7b910c622ec42a4f2f8a9e3cba5dac56717690a0e00c82829e8b19dc85647d188021f42780c1bf1e013bfe3668efe9e6f153c87d4f35862e428a5d0c8691742314c8794f2f804a3f72372c0670dc93cae17f8f2e98ab11cc62a4283862e0a0a788c55f23a13c162af91da8fa31f447fe4f01810e45723b1c06b0ec528be0df8a2e9dff201c89e4ef98ada3c12773c01d22c93b3635991729d8344e409f4d5f85fe357a09ac06702690a16403828499fb1b2c67e4eb78abe424a750c6bf212d3a7633591549d1f1b148504e438a92415a6fdc6cf1bf531863628c6089d313a47214e83861e442a739c08b214d39be2748f629c1316448054ddf8d7e3d122d9c5b31df128562118a1480b70afc02d44198126025420c484987de1ecc42449fd8f2a20ca4dfc783137d1c3e052827e8c771bd44fe86f68c73364c498405580aa219438780550a4335f4432862f19ee20cc6288521000512ae4328e830f2a18e441986c30c760aec15b8d9d09561ff26c3c33319f7097c48446398c721e54639405580c22fd402a4cef8436343a65ac55919dd326e10a8fb491af141c37a405580c2278c46b8af315be0ec417f8b15164615345a0805500c221ac6c8807b102e2b2455885e11dee28244848b470d6624025cccb991411323e2f28c8e91af235c03089e390d623fa09cc0d312b224346178139067101ee2f2807a92971a8c8f5861091af0154030886b11ae278c70c8d9110320d9c5048c9b12962bb45098a51150e2c3c56c8b43104a2aaa64dcb0915ce281c53d8a4515a62c944128aa49297252c5378a39232e2bd45718aef153e2adc7e1846d008a1acc62a8cd31922349c4cc865b196a2f1c1f7824c92970edc4a58c9a94131b043c186f50dee47a4773494b8a9a0edc504894b159e2b8456d8a7d08da0fb43598cb51a4d252e17f8cb71212243448086b31692483c4a54a09953a2acc17f83ed1411326e5018a7714822c5c57b8ad115462aec1f6817908da011448689411a5e334c24c8d85162210d40fb86c10df1323e1c18820947f1e6437a482587da2092504ca9d156627bc5168a63155a28240bc49e390d6278a4ffc2b50ff9235e435806102c631c45d289570cf21f1c2f284032356422451f88d712fa42bc88f8013136a262c4d48cb70a9a24244ff8c8c97331b043c186f50dee47a410c820f2161299610a8b7493fb47a433ad20913fa1daa09cc1f71d1d015602a85cb00c22f3a02ac055162a2bcc030867516462ce45a0886b02722c144fc82ff11fe2b7a4fcc54d0d56377a09cc86b0bc2208409c8a648ceb0154430884f0cf219d247fc375103120961db82ff1cdd0f1673d8ae287772c7456c8ac315563a2457f405590d6018467d8e731b0e21ac030837506f20dec02a8aeb232e2b3455b8a9f1cf6278c57140559ce643e41bd837906ea361c1db805516662c7456c8ac31556153417f8e7b104a) (ReplayFast.packedGroup 6 0xc4c6dc820920aa150437287f905f60adc03382ad0c091b962a08fc1041221ac6dc83130dca3e743968e8b0c0b074c1d58c110c0a180c8d78d21085a12320f7cfc1084e371412d898110d6495c0f787dd1ac21b9c8eb86f1062636e4690811306ca07c412341ef9f82109c6e2825b03dd1b9e37385e50d391cb66e78ba3003a005424691ae8dcb1b9466d41ef9f82495c43583131b7208248039055022615041b286e70ff2091c02d81ee84b7193433186670e5a004c8218eb9002a1fc488f898314ba323489b9069123e00cc4a486ab17060e7c4cb862312c6313460c89d704b5260643588ff1f82109c6e2904b1d1221ac104881906ce26041f490550a8244ac3d287bb0a5a252c30b8bbf11b626f458b4bbfa36e088c3b883c7177d3a265918b1516722c1456f8ac91d122ac282ac97d1d721fc488f898314ba3a24762498184120c4c435925702260d944c082471c0a057c0f785411d160f9c15b87fca09721ac6dc500785f60ab415b83a49ac302246b087d29b8b21ac6c84d6d857a0892504d1d723bd26f66f590068ebb007472546e78d46482c0e9860f031a3712213c7331f8221ac6dc8dad11fe205c40c8a09084e193433186670d0641141fb90490dce26f46b6875ca09316cc77c49bd8626348437386c302ce26f480f504594ba411489b442790d636b46dc87331f820824824808b0a8244ac296894b0c5a18c48eb8c630ffa0ad46ce8bb7084e1162824cfc104121ccc4358dad11fe28246dc904907d20fdc86e8017002626a489b8c8d1306478c88f5049a4ae1b9c0898ef8a08b005c0098015223e260c646910113511e3e36082890f1e1daa81bc3bb16654096189837916922fe41af49bd89c63dfc4de500b947e1bd427f806c8547475c151500796862c94583905d16751b9e7e383131a421b0c373915a99c333842094d61824e059492b812b0101049e0438089024d33de10e834a84130594043831307f226041d68f7f24ae0e9c08291d723be4954040820903da358436a89bd80d20f9a282c8670c5e33dc4de83d921b614145ce86a30d3a461c2f281d29a4b27944068d2522253ffe0ce8b0e8ebb0c6c0b38013018609a40c8875c942f285c52a8a8b16e13ff65078a4d15062dc26d8c5cf1b613936084837b1c9a391a7f7c405243909c617b823904e13f765a08b390d562f027e5c7411a0d3f1e362902484d309a41d54fb58ffa1fcc16e82fa9f533d5c0bc4fa18ee22b6a7cdc1111d313b7618c8edc9f1b2f545fc8c2a9b5b0de46d64f658c2a41543074f6387d23fda7aad19316653d163398677002a3d1277dc31307ee4122775d1f119a53a2e15f83e6990304246404e4d97f20d826fec03f00820d826eec5d30ace3a2c084858d0ce640ac2dd4c0f8d56303a61fc54d187d365e3cb8d969afb019c10e8bb69ae70c348019005068e0874072806c9a0b1bec00f86f699cf3dfc14a4ce386260d721c4c4710711322e39989f88cf719ec5ccc3ff10a52d261898d04950f00ec01b80391f3526f641991fd1069049e26f812693030c4c1af904506c925fe423884307d21e94701495d8d9a25fa408c37b0bcf179c636420989be0a44040411b82362b3440880550cca2b94331864d1afa2bb457586ab15ea29bc4fd8ae714722bcc1048ae3073e2e0c4b18c4d0c46265c60c89d70056096e8f7884684131cfc104411b84b6046c408c86b1a99082643585e10a9220841c0900e8237096c08d82091afa2d02104cb3300aa19945a186670cc6323432690670ede1dc459e886b0411046e12d8d7d023508263de82088237015433288110c9a046c40086ab0d662ce459d8a83141e419483383ed1bda188c31289d51832245c7648f228237204402a86650c9a17ac435837511fe36e46c8873f16ce35d40fb895d1c9a35cc4c08ce3023525765a78b3b160e25745a448119afa0154333866314ba199458b864d162a339c833886b0f7a1dbc104c20916cd096e02a86650cc6199c3268ad915a23b1440886ab0d662d6412d8ada902301543328ae10cce198c76282c315a62b643268a8715a2153453589f706a2275c626839f159e26f44088a9c950f01543328ae115a2199c3318ec515b2193456b8a8715be18bc433883319ee1dbc62882bf00da06345cc905d19162b3a5ccce2314f9204662689030b4231e44084a87a0ce1dbc1a88c8313ae2b3c626839e93f31b0477548f792b215f2255c2290da9069e1bb9150811b069c32686670cc6199404684ab15da42bc35586b315d62bbc572831d04b7096c4fc44ab91ee18bc43384ab1c46364a47bc8010cca198c333864d0bd6377447b8a13150e32345a18b410586485c8329067108e188c31289d51832245c7648a21112a23d474648f78bd619343328ddd063a1aac35988f713f327e472687331732483c58f8dfd1601393690c8b1b15fa37f64238cd1871e0e7a4fccb3b16921ccc5cc48f78bd619343328ddd0cc6199c2f086b30d561aa418e886b0e7e208447b89f919a21dbc3c19067168d33462f0886b0e7e20842a48c830ffa1bdc00a82b504c2087a4fcc6ab16722a0c5268a0f104a27b247bd13716762d2412dc783190502360d386650c9a02345878b1d15da37f45a1408d834e199433186670c9a02345739197215e2bd4572831d0bd6096c3178867106620dc15f83df031a23dc571876f15ca))) (q (ReplayFast.packedGroup 6 0x1164244858f1e353f860b184e28783104420982ef078112de23c8449096d3e762a7854d16313d96106823504dd35166278bcd03fa351460c86ad067a33a45b78325079e24c4448855d1d793be617d82d705b60e926e7c54f1661357e1b583c70c36274264fcaf11abe2b7245dcb17193e2cea332cdcf1625015e02b86651df222ea519c78914661fd27b0c21d0ded22ee332886311753d563bb877911213c661fd88529353005c009801513513c0610a86f69df3297402a4e8b88521222744c1651ec938d63cc87f69bcb1afc71a42af8d96279214ac2af05290ff618583fc9bc708f48b043fd820a0ff26eec03b006e3f845224dcf9606110459b4c458d7e31126e6cbb7043201b21d9c3b3111d35863568d229ab31c8435f8508916700dc4594d4b8e3e1afc83749bf937e2b4a5b3c73116cd34ee15687688bff433c2ff81348fd31fa416b87669a4b08d41b24ca5836e329430a4d1f94d63c645334ce7808e403a66cc05b218d30ee59c8c3b1681333639e90ee947f1c8c35f8a3e994b14a42148f64991f08547fc4c65968e1ab459c4c11809212da277c73104d9015e2778056977f2b8c5758d5315cd2ed610e8e68919b200c1c9460785ae1fda1fec37306bd015e2b086650c56182c02b8863176a15046c688cd10a5015e332805702ca1584315860b10c62ed42a3854109c6181c1fe9022976b218c02b862b230a1a8c2ec920a84e70be413982bd0fed0bae12282ea974b2d1459b877116952e8e23c84b296cf08ec38d4b49861a44d41e882af075529763df8ba4948f10048714a09862a463a4dec36915351bae78387691e0e1bac3b649b9a49a2bb23e5c6eb003d030639380c08cf72dd4725821f00d6116233cc23d06f241046c4442790ce205a1f1d11313c90e063e5876c82d301040b4885f0cf505a602080550e4e217c02f867901831efc868404180aa010406086c90d961b1c0b48165037e26b20b4c0550e4e030435f86c900821984331886b00f6109c47f816903d612243e182450e3505a602a804101820a8c0b486630d7e1b1c36586c91012178440b881d10ce0f8c388804321a2059c80f82691cbe138c25e83810e590f8e25d84b3007a0f8c80f49ad810e020418d85049303329400a494b9a96210a378c50708c11a4614986048183010402a87270d16030465290e9002912d63b78e648183015402087270d1603043db8d810cce1b9425a90d0818301540208f010e4e1a2c37286910c52004c7db80c08d231c9c34580170f860d5443582a30ff51a2e29785330e29141667383ac896b1f2c147876d0182137c021435585ba0b6438b42a38d161a4440b41698d061a1c40b404180aa05a44358727102e17842e588190a0a1b1c35f86cb0d92202440382a30de2122488a8f61008226cc4d6896f0e361e9425a89d5199a2112151c86b0e4e022c04287c10a82495c895835506ae2d220b4c05505461c9c43587c10a82058c3fd87f30572475c351869d02d21842494c48720e50a8e02a872710d60a8c494801d194a00540b28f650ace205c2f08489199124a602a87270dce34823efc693102d0a8e43587270f6e360444282a31412159c3ef488585121e243b347df902e178424446f182ce1bc45c4472d80d2378a378c92911091b9e2b6856f0c511b962848bf9174e1c5a368c7571ab22112314c04100861c62302cb17160e2b845658ab31cf62cea2c6c3791bc9142638c903f0e29058e29685290e2901561dd866500aa0fec0b14427884e14222bbc9b915fd142674c9024891f21ac3a08c8e884f0de477d43bb811a198402a86610ace41cc85f829d0c2a21ac2e5858d1bba40ac905825b8a821a92111ccdb0ed1023604682098bc221ac625411b8d661d62060c31b18c90236060808d023507be1118b3483d7198c3339054818321ac2138dc503d603020b4c5e524150306060886b02d20b8c17482e70aed05a606083f702d105ce42388e7105105a610480c10116123c213886b03de14dc345881702e6109c6c9864d0182021c0458dc510d60c4c6dc881b20920d9c0b48a4706ca08a412d8b43164a2c1c5658f971565096e7aa822321ca0eec58741ef84120304045848f1f82109c435850902e6021c0458fc110d60c4c6dc904902d2291c1b282df05b20e941d681ef0ff105ce14781730c0a42ac314816704b514263fd87f305ae0bd43028f9d0f463a2c27f8509074a347c404880b06324802302c78719b611840af917704b515de1898db906ca00bc1d6420981820fdc10480c10116123c21392570aee46e412d8fc1084e364c92b80c1010e022c6e2886b062636e474481131df20d94690822905be08fc3688431074a182c1d786170dca181441589c91a5e1b9c8ce8b0f033a1652373c9891a5e33648ce460595fe2be44dc8b0115fa46ec25a89928aef021c43586e723ae0a0417a87f900b634ea104c2090181096e7018577010508260438fc110d60c4c6dc83f724ae044c1b282df05b20e941d687f503df057c74540c19b8a109c43580c103d70c346dc8b6706ea2ed46ba8d2103d63492060cfc1084e371412d89810c0a1f543ef87dd0f4a07bc1f4886b062636e41048e8920aa14b43dd894b1b26185c316863123ae03040e981130d4a20541b0900d03ca07b416083af11b61b9658b8dcd167518167e084271b8a096c4c08fc110d6) (q (ReplayFast.packedGroup 6 0x1b242428c258b6e19a42dd902b0b6d308685a9116977f06bc34f4b798dee1bd410e845700d920be07586410b2d020e3928082816f202c05b456f9fa6186c4174085a2121c740428bf88adb15bc2b68080810b06fc6cc40838d7e4302040c081010a020c2c54b738f6e1b1c3c387f709f21d92540c1590c25293e11e872b03c526fe2f28bd0936b2c4c30d8b2c93071f0c4c149b38d461a842a485e893533aac2df498b8ca22cba4c1c7c10b151af62e085b683c71b1c7a8400b89e60e4c1c8817503c638840058875197a224413b86bc92fb2d2c4a58b4c826304c402548dd86e6391a43dd07d11ba19ac320811110f525be431866b10a902be2f18047015d25a62a7905291373fb41c78f6c902b378c314823d073a2e9c0dd8361090a226a267d0cf099d1f7e42182d3108d1f76101863f2172164c06284351e8d19162a790d687b30f5c610864507b220da3c8c651149d103e1bc8ac485e70bcc20744278b96109a2cac4030b150f1641b86450f2103ce18e83b106621f7c464897280872afc4e38b268027219c71187850c861914629862f106a0adc15884310f7a1eec2c583c500261f745d0896f15c2219c0218acd1c4618bc56a863f15a21e143218645106a314c15b82b108621edc56c87bb0f7a185c74888150e661cfc3a08ad7159e03cc4df8651170503ce2c590811ab6073c90581af01e63bfc4b48d56878b18bc31f854b1b52172c33690890fba06bc6ad401390ce1e1471186430c8a18bc41a8c53056e0ac421887bb0f7a1edc4b7863f0086004c17f837b06f22b9454f8ab70fba3a44399873f078a2baa009c8670f0a388c32186450c5e20d462982b7056210c43dd87bd0b161edc3d2896f075e18fc5d0836700861f7474888150e7e1d0400987330ed61384217880d06f60d4c8448931100a264c48989b9177e16543efce451619165646485948027219c3c28e230c861914317883518a60adc15884310f761ef43ee858b075e004c0628c250665004e36686cf00263b5c6ad81cf241606bc77f47dd90ce1f743ef44318ed22ddc3fc84310a8213824b7c8671c46314c3c28835056218bc3dc8c3716e61d9c3b486430d9a13824b4c5690b71004e04280830102004a4a4ce3b08561c6248fc6230eee209a41cc04504991fc64008301060621d4727889d0f661c0a3c9c5d5190d192639286bf0e31010e02183d68b17004c8e640af8a92423a021cb790f2500f64228e411d4900ce17f8555029e03dc0638f59015e244200bc2ff21d900567b686511af5004e74c8e0517aa3b1400a80170026010c4a4803d123e00cc863897d06d6162c3f8911f10d6430c2eb8d911306205c6068eb90e6632344b782030d5620e489b864906263f041b2904307d23ea2324d137002e00540098949123e00cc74c8e0512d210141f689c706ca24343248179208520e600b80150026015c41c898b150225a42aa8e0e8fe317146f8458b90d6005400b8013136a26a46fe83791d3238145ea8ec5218e25f4069836b1366447c6ac80550b16005400b8013136a2a042a78eb91d3238145ea8ec5130628043f88dd38e662fd26acc015002e004c0218e991c0a1c9c2e58dd29367005400b8013136a26a46fe8379218e25f474c8e0517aa3b14021803d0b3e26cc6ac90c320a926ce2cf9137002a005c00989b5191a015454086511366034c00a80170026010c01e8c3f08da430c4c149b380aa2a0400a8017002626d4021803d0c2e186c4d98e23208a430e2f090c293533a647028bd51d8a431c4be836b002e005400980570182217c41c898b150232344b4854f1e4a0ec44d98cb700ba242488f89d11202185c3598e231351431e1bd8bbd1bf93fbe31f8e229bfb005c00a80131bfa0c4c7f74df18abe37c2861c73f190d42e631f85969ba7374c38c50838b9211fc2de4ea38bb23a8a81fc30b2181040e0838103130200fa815c5b5037a1422797cf2f108512ae1f484aa9e6b1cbc185911d227e19e2747c049097918a61ce8485047a1c9435f8d131bc63cd4314831519f23a3c7cd4f8ba01e02247038f378d3a1a940c781d29bcf14c425d493986f2379a0bdc4c50f521d5a02dc05b032a1b340bd42a980b6065436686fb02f7141c211908300d9023e2b1844f0b36016c37d400798322fec2a78fd5104e15ec154817b09ea223443e8059115624e44d38f37000e035c1938f8b207e24c2003c007014e023a79bcbfb0a9e15ec27a892f088210dc3bf8f8b01ae029c05289310ea23cda7c5cbfb0af613d474f902b10d93dde7bb8f8a9d03175c74043b3876a0eca810d02112c542c68698e98a15b079485546e7900e15b437382431c7542ae4f280b107c53e76187918e85270a4c02b8da99b523e745844deb9bd62d3a853cb27165e1dc459550a39fa615fc850cb0508822ce284bc5471f6936a67ce8da893c71c9c4f1509386aa325a6accde50f823562844c66d0b9616e20e5c1050396039409d507d8cd61a72839c3c71de9411e7bf9047074d3d2e2e2855f1e962ee2076c55f0b3203b4058801b177246242dd4793906e1e4c62940f1821203c2838c5d7179d417e0f28e3aa0b7119c2358b5ea0af19a488243d7906a20cc1eb8c52a07f20c435c877ea0573d9c180877f0d7624c270fc3c71c3d40963978818a04703144f2501f8d8e3fe6397867887730ee42bf458f8942) (ReplayFast.packedGroup 6 0x30246c98e2d0af9004e432819d1cae0174103800b0e4e1d041278013157e2b5473d8aa6849f2b645618e7b1555004e005805d0e8221940ce8e5708821aac0098ab51536034c2bf895512023f04821401384c2002c39f805d0e8215cc432819d1cae18141278a9d10ca01741b78283040207ec4fb8a3514d61aac2cf8fc10b962b3440d83ed0026270456d82a3198e0b1c4cc89db120a48f4380884b060e195c82d42c786de01142208c09117a2f1c2bf812511a644ba151c36f008a26144c68bf31786302445e884b247a049432a865712f50a0e02289f7146a1aac2208bef1186360c4c2898d0456185c30c8bc71f7612744698acd058e253a127c4411cf6080c00b8bef153e26347dd8c090c2e2e120cec57300ba081c005873f0e4e1d041308865049e06745708b3b15962d0c30288bb04061aac1dd424f964e2afc56a8e7b1b722a9a0cecfc100161c9c02e873f0e82098443286470ca236e481b8573197a258c62b819d15ae2bac55480f385fe0dac079419d997a259c5c7894312c6313c23684410d5627b447984991782093c821405d80161c9c103846504c21d046d4854b10ca395c02e82a306ea0c2c6ba828320320f8a02ec20708ca21946d48e570fba002c39f8cfb04c232ac3a08c3710061ffc1b6820300ba2f045fb8cf280bb002c3a0820708ca30dc4328da91cae1f741b687271a060984655805d1b9e200c3ff8a0314ee2904585855b1f82172c572881b01e60fb46578013121e2424588819d170e2e3c5f587e30ee63c2c7148eca9a072ca42a78b0e99f72bec2a78af699572c9c2a78b0c986f2afc2a78aba8fbb2a8c2a78aa688cb1f742e2854b10ca098400587270e7e38ac62d80ed08ca206c5c5cf4b06a632ac4068c5120351f7643290f10bae2194401854b040e002c393874104c2206c1b38b8b0aaa2c9c55f8ad50fba2ca25c5c8030a962c6c55e8b1d0fba2b4a4f6c6ab21a92706005872704c242345ac801291932b8459d8af51596005c5a1464796362b9c5698abd002e2c72290cafd159e2b8c55c801715fd140e5868ae515762c3c00b8ad0840f002c3938865040e0152197ccab0c7e0cbc85c446590ca191c65542a395aa153c56841eb959a2b945758ab708ca2b8a005c865069e002a094c089010e1f4a005cd5110ca205c40c89c11ea243cc005837b04c221942e582930c0a042e61b8b8b1b4e1652005c865102e172c432881906f6042c432881906ce3d4441b83af21e62704281878504c235447dd876f03de07ac6d48129141e29345418ad7164e2c345758b1b1e7e27b457e82ff006603cc7c389d1121210dc5f58c3d0016097a094cda906ce1ab40948acf15ee2b8c67d88c8825336a40948d031f0107ae6a8886513823d4487985031f761e14130852100aa3f440f582a305b6325a681c6ad1a0634b46578ae49a072b542d58ad082531ab409490431e8e29ac51a89f715a22b3454e8d0308820c1418386db130a2fcc61e884b18f23f3477987af16bd042e6a8886510320d9c40b89c10a063d4441b83af21e63eec3c2826107d2490490792191c321ab42e58fd11b523f6c82183ed02162b32821cab705fe2ad27edcfdb1f032a6c55d8abd1f022ad27edc3ed159a34b45724fd190ca205c2e58e191aa2270428180031ea220dc0c390f31f761e6c3c282610a42199c02a81eb0546198c82490930c261b242714d5190ca35427d4c3ed15d132165628ab923362af2061c0c301012e5e4c18c850b152e2e5c5866f172d3d46281878504c21e746514f4785fe042e5728e7b153d00fe085803e9b9f373c58b4f3f9e7e2c9a281c865106620d40ca88170c8601b415b86930ff9098643287330f2a3d1c40c8833106a065415b806d0a0e140c6ce82611f693d1e3ca873310ca1ff440b8693106524d628b827d11ea24d403c865709d1365e39a8d969e633064497882b0bee0ebc0a383a89dff2b143b88ac09daf113c37d4ec5920226144aa8bc1065a15fa277c39909de17ea681c64d0ca2148456a4a65803a1b14532473b8e76340a288c2b505f502c6288801b0162474c7f442d5845a0bbc16a4d418d7e350271fc2fb0fed0c461878311010135b60728373068d341e4d387808f4320d441b87a118a5037e06f80808ce3127c8c1466f8cde19c2496c5711f8d246e36087831c7d22be3978d068ce319c42c544ef925a246a18dc31b010109be244910f115d040611e872b1b1243f40dd9041225a4454365871b021e0404277910f009609cc112826e89df08f4395871b21a6162c17b827109de129c6b687f69a270ddc8a54867803a1b2c71d475d9a261c6471d91cf0eb91eee3dd87bd0b150eee2b98d83169a0eec598861b169e219c6dc4d1b9c0a346a75cc1b1035e0d9274ccf31104d3a4618683aa9c83201c710c7670a5a1daa5f0c7c917c1383e40385690ace13fe3b3876d09fe1382702c56b0ad2020266ac3c719a937f640390030682165c28385989be30fdc7e84647a1b621943238fba96cb2d9487e4dbd931225644818bc1065216026ccc571231d2fb633f858a8e8b1d145f64c9d894a32725c4c63700a9038607080808f171e2c5c480809af736f48234d5b86160dd480680870376091c36a4d598a9e3f4c2bd807f01a203247ed428785220a1a6abc863210d33362b285630102201c22a8ccc991b11e422384b2990f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32a44088ae287430e8433f885f10b119fe0058aeb06ea2bcc02a8ae915ca186c4ab8fa287432bac02a8ae915ca002c579861b10be2b8c220854f15da12942bd876f0ee225545778c3d125631c43dc864d10a217d439c84bf074219fa654c6511706186c652c00b15e519d633a8d04826707f40998f66990f26346048d0c8a3f147c1648898990338146d78b8b04723aaa4abcae50c36153c4e48959189a15ec21a844115c6255c85f8e431aba2b9a4abc73f217e178457389570ca22bd233fc67d0cfe42ba63bc66d020e420a636c3f1199d310620187c5215d001e5fd80071fa530de18180cd066904ce3ff880302652fde337885297d71b243659222974f243465b4ba3807e05540614b938bb2165c80a80dc971717347284b858d560b1a3eec0250fb90f061b783c0877703441dd40b19c0a02c23c8c6b30f212dfe071922c935338144d44b65862232fa53ec36b19a905ee359817a8dcf159c37347e985ba1fa251dc315190126b60b089ac946f38147f44a138ada47b20fac30f03e927b61858d6c8ad315a4643408d80ae023246ec3131be1159618588dc862f4534071416b8ac60c5a071c31502d50206071808082b7056c040415582aa02020b0c1610101043e087808081bb037404040db81b602020b3c167010102d605a8080817702ec04043178aca02020b5c317010102f605e808081430284040401b803605aa00cc01902d5044e00c811293a72a8c5538fd51561270655f861b157526f643186a28387070c34f497b81ce190422a859c91d30c6c474494f831a060c14348d3818a03d40a041f5842a07d23e6c86110a621443e6866e919328ec525808090271a7c40986a2918f45f458748c39dc63b7c04048b7946e0464040415d82ba0202457c20f2405133e2b084df089e133a18dc319063521fe2248ba28bfb172482b44eb8bfa13ac26548678ca233447f6486581d246c242bcf3113a91f8e7d683388fbb17dc2fa8171083a2daa372c7211c311b8e62083308b6b05e41e38dda810b0dec0848085101631dc702408586f6174c7288b53090e16d40df8085101239322daca370b6902162e98b53090e39440df8e4d174e0c5418b80848b6b44242da8cf88d6b06fc37246a583ee3d6a291c5db18d90e0e3a080410bae21ac410804107060dfc29146479b6a334c326846321ed16ce75a86e28aef260c38d42258e5e0de4112456b8a7e12ea291ce8119ca18ac6e5916e80830154291838313a6148c1c180550e5e015c02085770b6615ac4f38405101236222d9c72f011608ec852871b0d9222bc24445778a46015402b80410f86260c2b5c3830e5e015c11e8465020a344c5b28bbb1949148e02a85030a46159c2adc72f06f236c4504804b044b3d6c1128ca88a47140c02a872f0a46012c1bc823d1eb632a44338225856a0892291c0550a4317845e8450393c60152256c3791f91103e2428a4287ff064415d834307bd0f8e1ff858a81e3063c7e5818f009a174c2af856b06f603c212dcb51197108c665c820781a62d420f5cae5153e2b8c55b8e7b15d506765588b15081e2c120c7cbf50e82063c334866d0b1616cc32682310abe159c2b585691c0a152c1c0800b0e4e1ccc302922f21ba0ba41038d93033a140c1f18521081e07ac12d9064831f2f4c0c744659016201c7fc418f90d6063a1ddc1250c3a2dfc45b4381870226f454e438186d60dbc55a42838c36003a0c7c00b0a9608c42af85cb10360de440b8569070216f4088818f0e6618142c583670ace381440588070776019c1138dff2022081c6c9819d0a0614841f181eb081e096c141920c881f2b7c5648e7b16710f8e2a583e3153d0eee0e98a110d4a151c325418f8b96063c7a6425b8c36282c5248a7f15aa2cc44128ae8831f172c0c781d304b5063e0c7825a8703122c29180891e6d08c6702823110be09848d5419d961e067457f42618cfa2e42118c2310cfa3f5a118cfd70cfe231c2c542079c0a439c70740f382ae0eb202ed1ab090e33f2019c4c521b1004e36382e11da63a2c1c0400b90ca00cc62f8fc110ca00cc72b801300ba002c39f87270e82098428185c50abe206c5c580ec80673f04009805d040e002c393874104c22194079803315d62adc5748aed15ca2b9c3558e2b153e08c482883bb021623221ddc04508da27ec51c8a6f0ca21e44676855715de1e94470893d0f0a385435a849a8463219400990f115c900ce009805d00161c9c3a0826100662e84281403380ba081c00587270e8209841dd8033164e2afc594801715a900ce07983bb10ca38ac02e800b0e4e1d041308647081e284c5998a5115862aac9268ad9008a080c1b6890f12260ec417f8c27100a00cc8bc8e150d623a4c1778230881f2194085826100161d04393805d01e60eec323846d10ca2324328863f0bae388c40d8d9319da1e443cf8a7d002e103a1f1caa91536005c54e43bb90ca43c2163c46d1f3232f2151c87f15350a0e6c98577211a3f0c3cf844105fe02fa009c013001621946d3828310ae2e4c2ca428380262194127cda70cdd067656c8b3315862bb41b484ac81e7002c393873f00ba1d0413080f28027002c39f80130e4e01743a082611f8203ce5d0852080272e842b9805d00161cfc393874104c221940ce8e5700262b5c5608aa906d23f0406981eb05fe03cc48489111202) (ReplayFast.packedGroup 6 0x2ba477f845f08da364c382899b11d63c7c18e8d1f1332241c4c98c5718320f1c63a818f058e3bcc401855906620ccc0ff817d1971291e06e81408cfb19f45f645258ef236d47fb8f5f19a5117e0608a4683d7218c6a740c1904603045d2418f8ef61ddc59a40c190462f5c5748eff018237ac5dc8b1b031e117c249876f13c61c9c57583c714ae1494364906f0b16302c09a83ed05fe21ac49487f516d60bb42a68ea518b207ac492820312061d2c59a4c0b94ae1c9c0c7845f09262ee458d8bd70a4a1b24521842b1a411496393848919fa1c5438d8525048a04d4620858a94af1c9c0c7876f10d6295a5ebc18f00c620243648c0b13c60de408040c18ede208c0608ba48e3b33f4087835b0d921c725e7c6690cda162a5dcc82317a62e921f9c72b047a1c6a0c7c823174a260c1f98b1b0222117c249808513c6063c84443f39816278c57588230f7e37ac2cf89830f4a117c435892916d615341e381eb06f240920f5c493009a07ac08285e506f6073c0a141eb96d63bfc249882315ce39ec1f981eb02d2429c79f861b1295117e4118ba508be2bd423e8bcf17ad117e57a8bcf08be11e45dc4bd7a1862f5c0244c0b90462e925dccc0b177131061fc89ac97bf260c5fc871a88bf2bd44118bdf08bd302e4118bdf974a2f5e4358e2488bf2bd45e780490ede208c2a48bd7174a320c2f0886b1252162c7ca81b322e2117a5ebcbcf0092208c5d285490bc221ac4948f9519321a725dcc0491046430c5d2447f8e5211fc6648bd702222ee25ebc72908fe332470285c90b752f3e411876f177a0de45d24bbd847a434c18b87291b1243f40dd858b13060b6c1388b67094e1fda52ec7f50a4e1f4a523cb330ee22cf2292c6bf1dfe002c57486a90b3e21ac4f18929137e0d3c5758b6b15ce2bd417f83bd1a5a0fca060c72710be291c3df8a5d183e1fcc2018525018127465fd8d588f3f1794411837b13a22dac02a90a70c362ef43cf8c17236d2ef61bd8bbc8f3f208c6f5879f1296236c3268f3f07d231fa003c61b000d283e3a685f493a321ac75d43f39dfe208c5748b1b0a9a2cd43bb87791506283c5268f25077a0bfc8538ef713a2015c484890d0c4a37ac447811d07e63cca5dcc983081e043a081c485090e040a5c4cb1f166a1df450b4b1f8ef21dc47fe409d8cb6027258dcb1f0ee22c6a5b5cb110ee22c3257acb010ee22bf2574cae915ea2b241b48ba515da2b7a57aceff15d20da45d28aed15d52bbe4358e2a95db21ac2134ae995d23bfc1b78ae695d73e8456b4ae995920dbc5584ae7955a1dc45544ae58cde215229fc7290a7e1fca05cc0b9036a006205cc0b9036a006a571c5c1090e16da566c2f921092ade283845a953f31a43d88fce94c321a47f74a39a0820d72513c5cd16a51cbe3d88bf08dcf195c1f888468d4b0f1c7ea455b9e6a156a33cc3791029102639786790dce01ec18a830b0096089209ac40917a204d2204c5e10bca002c5798a2715ca102409a8a9f0096278c2e58acd15ce465c661895f122628e435281ea947304d44f18acd08122a7c5138ae50b962b9c66189591392257c489800b15e635c453e882d03ee12d2513c929026927ee0dd811293c3294c0404409826a102457289298bae2f42461c1e5043d1b9e18b901e881304d44f184088a4303dc064857f20660482213c5e518dd102609a8727026a14843738ae70b96109c2b480f115e6186c5748661081224a409a810f02222602373cbcf0bca14846528a9f159a0dac0258ae30a9a04d44fd8a6f1472186c312862315d2015c57a86e713c227244eb817916c631b446191ef112a223432c811d134a210c4aa8fb3185e11043bf48c396c61dbc14c802b1e1e2bac57786bf1816230a4f0cacd026a24344f086a58d4a29f2290c521026927865668959121a30bc53e843503ee2dec82849579d9a0e8209ac95700aa2ba4572813500161ccc579861b10d62fd403d88ff15ce2a7c5668fbd1985255e09a867f8bae17fe3998bce8a8b40fc5d78c9b093f1b0c0404135826a2184693866f10a6310442742078d56313c6788ff5040d0e862368555127e258c2d28bd701f20932103cc4f18ae3b1c0678f5916d504d610385d7026a2b9c57a8aed040e21ac0058af315d627ec5378a3918b638ac6c88817159a414454f8381156e1cfc542906915c61dec3b88f5715de27244eb817919723fec63683ef16ba223c31089e115d104d60058af315da2bd41038aeb13f629bc51c85c5026a2ba443590bf18b638ac6c88ae3159a414454f8381156e3d5c54290691392275c0bc877b19723d4c1f883ef21d504d610385c51886081c2e28aeb00162bcc5768af50d5604d45778fc30ee20e847f884350db6362c4c28bf308c646843268db487431dc43558617104e35244e4864d1a5e2f7c87b4135840e17141d086cd09be494c5c490cf1bf204d43dd8f4502222ee21d0c2070abe29845668edf15d62adc2e2800b15e62dfc0878bb90ce619dc7a2848b0f762a142a2876f0bfe1cfc7f885b1093e03843fb82f500d9081e33f805507422bd45768ae915ca2bac355820715c632a457385cb0882153c005886b15e6316c30d8fa3159a36f44e44207953e1784005886b15e6316c30d8fa3040e2b3242cc0d3144d19fe33f88518ba61ce64358e1c8cff0e8457a8aed00aa2b945748aeb15ce)) (q (ReplayFast.packedGroup 6 0x2d0c592846d20e21ccc59d86ab0406002c5a78a971446297c022836d078e181421a8ce516621a441988301040e264c1d0469188da243c62b8b8f0743124c1d046058e1a2fba257cacb15c20a4c83887331676080c0058b4f12522d0c2eb886b0412157c40d8367209603b421a8bef131e244c506825b095e04d2149c86b0526303434880551b9e0a4c43582090bfe36e43024691982e0a4e58b800b169e21ac1048b071596172c2f28b2505262acc3488b4300aa2cc430d88bf15c223fc1ba87331aea2cec45d81f70d56360a45fc00b169e186c2368045152e297c661895517f6357c5e183a11002124a348cacb04122c1c2f28ab3008a172c1498b25162e002c5a78a971446297c39389e315c21a441b686bf0eba2574724895f12b210d445f891313921484121867b078e049453e841b03ee07fc73286230ede20b24aecb2515c21d7461784351c91255e3d28a42920b34841898a4b02d60a444858e4112091bbe18986ee92171d9c3b5852d09c1241639688e3874a23561fc83f70b1522c607c80f716bd142e2858ea08bb74084778450b8bb6142c22a816b03ca2dea120c8071c0a1c5438b848704812186636838f18f1217e36486cb010121761f881c5228d20462318dc88f9b25ac7b6479f81ea0fa444d43b9989e2fec1dc86de835703e40d5435386ea0d4a3b0c31312ba1d823c5c0e70b391d862b08d211dbe1e2c0b388dd0c263c742c58a2f0ec11cfe3908e328cf31edc3b3455b8cf2156a01ec36905de0fbc3d7803c8e731b9c44c8fb31e810d366e59046811f023c10e8c330b320d1c2278310811f0d24047834c8e1f0364002870e8ddf242c0b444ab9f6e41ec3fb408f9012023c188449f8d8a127a133c66f04cd117e17491f287c7254429c430f909e369433740a3814621841878401080619bc2c58db90a823cda187c86110a6349c3374233861e3662118d1cf16f5028e05184010806162c33788611721028e02f80a28247186c6ac40a3826a048c3e685e10bca175c430805700160f8c0518b47167a2cac5808b11155a186c118873310320d9c79288ff15b508c659a80c120b1028e05183e310c2175c2f285e1024604d402b8b2904622b6400588c7161e2bfc5a087cd076e3534599845f088241fc416423180160bfc5a08b0f1abe2aaa051c00b026a048c41f85cb0bae0a4c2f085e500ae1bfc359823309560d9c1ba86ef05fe097c1d88909127a0ccc39c86ff10ba028c1188b048e732a9c0698b0a8463028c57b8d5f1541028e35988f9171e3b34482890711623c5c498846d197a08c47c78653014622ca377ca3513ee29ac56a8adf15a22a74567861b1ae208c45fd8c19136220b418287791ab112ae37f81230d66172c2eb85e50bc21f341198249001604d441f829300ae3f9c39984ab0dde1b541858c2b215a35d2377c19d15aa2b445678ad70182186c82c44ab8d662a1c12486ff063a0bfc12f819d1262261449e916710ba2c9c554823115f908ce00581350246179441f85cb0bae0a4c430805709561bbc0058ac915762a6c4e0873904be08ca39ccab5103235d436a830b18561ccc85644ab86ea0de455a8ac920862afc55d8d5f1535048e3e6883f0b96175c14985e10bca218402b8af916322c2455283e3163a12ac30d81230e6620641b3805f026a3c9447f8ad280bf218402f8bf68957172c0058b2287c7218460f4123824632721a9c30b087a264c4ea8cf509563fda133c3e310a508c6022899312ad0306411835315ea2e94060881115cd03064118ba501822dac4358823174a0d4c57a85db1895030608a835315ea208c5d2873f01821dbc11887390b9e21ac2a48c8310421ff43f982671bce1f4a39cc823174a21ac4118ba5018204541a98af50ede1cfc2a485e10ffa20841338f8a8463208c5d280c10ae60154853861b0462208c5d2885f06a62bd439f88ff15d517160238f650a92178c46a84bd0842036c25481408ab319a475b45138cda40f2249c70505a21c02230c3f119c10d4e41181231749095e1b98f9e831f3f8c415412382462c6c24980c104ae305c0c780f106a639447a48b5286a7095c60b81231636124c078818f018221ac12d901b08c23d2c40d83531019096e03485470a0e3dca12bc1230b962c6a0c7c739182e2bac411818f214e048c58d849301822b9c0768b6b01a6186c12d418f82462c6c060876f031e0152116c5c506f60dd4076418f97ea007e00f8ce48247048c575837508be11b42cf80c11b26063c411886b084e364462d8ae71dfe2ba42eb804516d601546d48d75214e07dc1dd82570c9e194c5c4822d173d095e30d80c11b26117c5438c7517060e7c1638b351506258c115877913a1048e6e2845f0182364c4118eff15d2048c01c822d0456144c573804504ae2cd4541886b0ab237ac02b90a70aaa0e8449882ff026a017c3378f188ab311b46698eeb13322e3c1f88bc713b23fec41c4257808a0f1c22f846d0182364c63a876f0ee2080c545820711c624fc4c982570936251417685371829144e060859f0f3e2bbc0608eff1b26208c5b580551b52368430d90a68247030418e845f08da364c3828993189e1564435812315ce38ac3cf8b6b08824662091c0c110462ba477f845f08da364c382899b11d63c7c18e8d1f13322f1c45e80451f2e048c12a851305de20e22acc0c11046) (q (ReplayFast.packedGroup 6 0xf1c20c892511ca347c15e8a8b078e0da420c892511ca246c0fb8e7e857b0f1c1b48419124a2504472806f00e201cc02780530a3a1dbc58f82091cfe07dc15e8d9c84a3111c2c94139951e0944028805300de01c4039804f0272285c0058a93163e002c54989e30a3a29aa09cca8f0e421afc00589e3152629ac2f789bf12522fd45318a7714f60f1c09c8925083117be4f1836914d5142e3918e270a161f5c76145df80162a4a28ec3c706d23f9420c42bd886a3d0a128ca8f13c60af41288e631505094653585df152614740f1822904a20f1c613892706d21062128c203012a02441b48250857b1b1c12489bb0bde089c15e86788d6b1e0c46345ef849226ec28e89f90de6231a2efc00b151d15d63b387f514660b5c17d451d8e4e2a3a158c2b118a5133e32c8655163112465978dc9164511d65a791cb1875106e3608f60872f3c2c11588f30a3a11d21c1c6c71ced0cde19b86210c3e225219bc82b104e0f2c3bd8894853f01b485a8c4883b3318c3cc923280eb1a2c35a8075169905f621a859c80eb30643458d09077a20ac27b8075054e009c1c1891705fe29641f68a21234a07640ba889510fa22344d2897702fa24c472d85de82fb0a9c36b87530efd054e2ec85cd19ad04ee3598490815304ec09f85e3009901d635a868b169a29641c18c19077a20ac68484f718ae0bfc19b802500ea1b4c0be81531e462234054876f1b0a0d9c48b83ed06d228848d28e13158e09ec0528b3f206a1cdc4368bbd102a1afc20d8e3a82a70bfc48b8c191d921ad434583ed169902a603a8c5705fe0ef419b8c19105634246c2868b0706245c1c3854b0aea02a414c8779053e0e5c2f78b4516262cb436084cf138102a6054857502fa13dc012887d11561c3a03acc5705fe0ef419b8c19105605f40128d8500ea15d405481530e1f0dac06c41a18f761d9a0a9cc19077a20ac68484f70d6a0e0c48b82ff114e22ac460887d1ed60a7c7648b3b072e0fd42f7815280eb315c17f83bd066e3064415817d1a1213dc012868b070624c403a80c714b22cdc418909480eb0bfc60c8d0901821d2462b83bd066e1a2c59b8c19077a20ac0be8d0909ee00941c1891705fe3dac7b3887d112a231445588f50e1e09fc30d8c1901320ef44158d09122e0bfc2ba80cd1262054c0d08a21234a01d474646b590c6015c34582ff0f722d1435a836b13a62abc3df89b88d6b30641de882b00ae1a2c4da8d090f7203045a286170ede315c17f8bc5066607dc0628e651e361ad24e9c863061d26e674e86b48f73218c3dc830e8d6b1ad4596497994b2286c5af46b596422cfc2aa89b08d17028c34546278c4e010c60c83bd01462cc47ea8b168d17010c1034627808628ba2d8c68b0d6901d603a815289330ef417f8333178a0c745068e5912e5010e48b8c1905fe2d8c1f68cb90ede28848d282750b621b4c0608627118e010c58780550d561264585404385fe306465c8b630ede245c1f68a2104ea16c436980c10c4e315c4e391a502ea13dc7648383008617ac4bc89f31d7925e660c804305fe158465c861718ae0ef43a085d7103a165c1b38dbe8087306465c8b630ede245c1f68a2104ea16c436980c1118e469449c86d318ae0bfc18e83870086295c4dc49398e8241c2313cc5718320ef417f8573196e3f543138055118f1b1c33c462798ae30641de88230086123c4e945b1983232e448b83ed234a05d45b184f70ede0bfc764838318ae0ef441185b117ca2f14199889503ee26943bf87490182399431385730aea015470988c68c4f30645b182ff122e0fb47648cb909ee0e0c8d2817518ae16c45f28895134a1dfc510875300b225e42efcc191972245c1f691a502ea2d8c27b82ff126217bc31345b1863a0d9c1b485b112722aec1c08ac10bbe35e249ccc1919722d8c2d8836b122e0fb48d2817509ee288417f8ec907060ef42478f4f145a2a8c55489ef127226944468eb10efe09ec7998753196a240a2d8cc57077a0bfc2d8848f1c8a297e4358dac8b630da418e8381158217942ff4383951e0e0c0518a9687070e0c53b8a8f012a024c62b8c19077a0bfc5b183ed19721dbc20a861712422fcc52f8a670b620314199836b14c6177c62145b18b6229ec7f68e8114fd297e1f6807300e201bc0298093009e01441de89c706d22a0c5e281f71236399450b84c91ca9295e35584998bde24c2248c46d0f4e221a204c94309310e0e60c8cb918ae186c53f8a8f0706034c53185e5081217fc541440998ae123c4e38a66870715cc02a807300e201bc029804f00a20ef417f8333066e0d9c2488a630bca2a647fe820314ce0e0c363840889e713d4279882c948711246fb486f861636bc4378e46945f015c103cdc5040d284e1b980b28d6315b45098e5f0c2506563588305120106462b6819503222a0426f80c2944704241b28cf9048a288c2c5460da49218341af4a238b9a381428949d181ba1662485c01d0d9e242a292c7770a492706071880c932b48f43d983ef132925ae3bd8b5b243d239e473880e92bb186c3289064917f150c22984bc9177376458447e384060da41e38cb9150a1b8c4e4877d06060c0448687e31ee91c3618d880c895f12ac3b343a1842601b2047c0e9011d0a4e5fe8e66840f21ac14985d718b608245838acb052621ac57084af040e36e455942079252) (ReplayFast.packedGroup 6 0x21ee2e0887a80df0dc40374a1781d6127c611806c942b31ec4c18a0da0de162a4fdc7351d590d461a88ae0933b17742ce46b182ce1ac22f3c6c30d8a036a282c3130a0a162a23ac21b06e2179c80242658f2e1bf209bcb4123fe11d2093c9fb026e158409384df0d9a3b54867828904ca0afc4ce49fb826e00740b289f3810e0c4c282c3f90a0918060608826826f059409b9211063606461fc8f7e826f04dc18d8561037e06f430081911da904de2b0831b01123a240df86011daa138c0348165075a26b40f68dd50ac205948b7859b037a06fc09b834106c504de2b0816522de164c2cd81bd037e35dc09b836293df2d2c6748b36832305941d38f7f09ae04ac0c8806c936b0d841af822913690e6e148839a93a71de43bb86d493a3162c5fc82e103e9146e28d85b893732b4c2aa8ad4936b0fa485949a5902a1b52153c44117821b6c15388c69323264c5c78c1913b2026c373898b8e8a1b5219bcad315aa027c567404f809e0cda4bcc04f12f100d60278f22800f00d402780068d23013c01a8690916300d402788b08a4b013c2924977806a013c7e24739806a013c39c47e3809e00d43f14033809e00d4019451f809e00d428f47dd806a013c3ee45b5809e00d42da4935806a013c49a43b3809e0eca0ffc04f006a07fa4b7c035009e416a091c035009e048a4a4c035009e3cba3f8c04f006a1fc24a0c035009e3eaa49bc035009e387a1e0c035009e0f02493c04f006a351241cc035009e20e2463c04f225122d60278f549167013c4594825806a013c41244a3809e00d425148a7806a013c922465d809e00d432e489d806a013c8f7424d809e00d41264899809e00d45cd4895806a013c7144179809e00d40bc4893806a013c7d94891809e00d4862488f806a013c705455d806a15722abc04f006a155a446c035009e264243ec035009e3d5a43cc04f1f2521d60278f5e90e300d472d486d809e00d4718483b809e3af2418c03510e1207e01a8874902b00d443647d7806a013c5ae477f806a013c44e4745809e00d444c440d806a013c206473b806a013c4494079806a013c03c470f809e21f2383c04f1129016602780588df3013c44846e5809e223a36ac04f1119173e0278e4e8a8b00d40278cb089ff11b461f4445956a1a2c1df408d8c56023220ec03510f110665e68b39162a319485086de88171f1c4b744098ff237d417d437f8bc63042129c36113f60d72090c1210b25055685a8f1a8243096c22d403b97aa1b546dc89fa80731db429584fe806f03840aa8196806b296401a8209147900d601a80391252294201ac37f148a00d401d8a41006e2934220841d0812259a01bc037145a00e4528886b0dc900de01b840b06d628d201bc37f148a290401c8a5104a6153401a803701a6048445a8c3d1e2d102e01c89e314a10dfe01c8bd314a1094e4f18a34807311145228a5900721aac6e98a4c807300e401a9029133623ac1298a4d06fe10648148253149a26645e38a590a8a1114522803500760de460d881f14823a5c51e437fa052094c5268999178e11145228a590a8a00d401d8a3508161d141bf8a3d18363a5c520440b94b228d48148253149a264c6278545088a291437f837518b61c1c60d85cf03ee29045e08a3c84a7266c4758445148a29642a286ff007200d437c8a350e7628c4205825303ee1c1e69a8375183635d2205c54514b20d9c20546f9933222f437c8a4114b215142228a45006a00dc72b8dad145a2d5451846f994b215142228c3514891bce3348b8a8daf0ddc51d45ef8df21bf440486c50d86318c06f834a8bcf1e5c6eb45df8d8635ba2a2c86b14b1147622780e289ab2ddc14889f0892f21ac360878319161fcc2a08a150ec9111628e8a490aaa111401c8035006e00ec52c84d50b52259c4a18b8f11e61c143838a4d0d521acc3d28a550f061bd421a886b0fe614dc2a484971479147652c84450dfe41c402a44458dfe00e401d8a59088a293435588f3132626646278907083a290428e8a491a22339228eca59007600e42228a4d11e6266448380370aaa16a426ac6510146081a222c73314b110762cf8ddc883345e451844178d8a1b0c4e84415883a24dc49984450ee2132a203c729192e0b6c60f4013a3521014174801286930c2c11e912506e244748208beb068d055e148828902c2055c26a806c857b0224471426780162cb212ac98b164507ae37c842116e904e63118e0c8047013c011803516e1013e547804f1b8a299a08fc8071c0a079437b4097900e252204ac86303d636ac3e2826681273334753409182b601b2039c61b1a1901c623d902d0b6e0834702405180a60142037c7370a89014e699820d02d501460748d33042e4432027ca8f0bbe01bc038805100e6013c02981391caa025404982bd14d602441b3836f14c6179c5398aef14ee015453f811f1faa27244e78941111210541f48565012d047e1b78a6306ce01bc038805100e6013c02981391caa09241d78407076e3374537811f07f62a5c4338a7b10de07946d74091857a29ac09c82490122106420b83af076e0fa4537811f861a337436a81e5048e022c16f88e281230af4492894111ca22e4535806f00e20144039804f00a604e472a80950122024c73f825503ee08a4185837517aa0d2407a80c5023e298c2f38daf10750af6124831d06d2)))) (q (q (ReplayFast.packedGroup 6 0x191459180f10a06174c0848e510c9a26d2281cb05011a2ce45a080a3169e472c12a8adf06f20f8c58a80410032153c8508ab10096034c2bf895512b61d045e18b8713d21d7c7ee4255826e2bcc1bc808d18ca2d1c1f18b150146010400c854f21422ce45a789e31682472c1dc899313aa27a411482339ec6338a09bc08d18ca01041f18b15160a028c5a782331646095409b89e31682472c65d413787c62c5411980a3169e010412a81371592023463280190a9e428456f8e1b04be258c4aa922122be17942564233826e2b241f18b150146010400c854f011a2d3c1198adf01e20bfc28180850ba62d4c8e5863908c6235a281c08d07c62c548508ab10ab6034c24d4233826e2b242e58914826f023459c8249026e140411984978a062c8a119cb4707c62c5405180410032153c5828b4f149a278c5a04137811a2ce412480a300822d1c1f18b150032153c8508419130a26345e18c09092e0bf417f8adf06ea140c09b8233204615fa281c5cb182d125e04683e3162a028c02080190a9e125a020c3e3162a023459c805502d204d42818adf05fe010456485010c0a2d1c20c898f122618d40428ab106da33ca31ad1d5092d18160468b3901460f8c0208ac90a0614040b4813515be0bfc02a8b1521422d3c363921306d20ec44e38f75121e24645c383911cc209d43b786788083015452780408a070f8c281449796722d1c6328f210831072624b81c88937028c1f18b15011a2ce45a080550d562df400c43e3811a2ce44948b410d56028c5778ab1169e287c4358a41069e364456f8501160a2b240228635164647fc3028435087210fc672801904aa15542ab8d2319da24f418083030f62126c41883e28c6b21ac6c88ac9011a2ce4494834f1482140456f85d715de2d042af80ed086a096c5f7901b131e244c4e38d2115e5163644986d4892f1cec468449180b2254a046c67f1216374c591808d0d7e1c840518b4f13c626fc24883e924261634377875d0032090c724867b086a1084492915e892302344df89e310d6242c6e980a30d7e1c845a78dad0eba090c724867b086a10848af8e3912aa1e9443b408d8cfe18d40518b4f011a484c4858dd3168247fc02a8491189a275c3998d63092d18d60518b4f1682374c591890b160a2d1c8e586b30cfe475402a825519d902366e980a3011a2d3c12a8634811b0154672808d0ac2113c3b08edb0d6118d631a89d71682028c5a78db5168e19fc02a88430f4a1ccc24b46359ba62c8c4858b05189a19fc31a49259c7225543d28bf31439242e2f085fe91ff2ebc80648d7932630ea3dec1e5048d108e36184230de91c363cb88d68ceb1e0c33a46b791de1f5a2e2c0cd01aa269220dc789083515ae46e858a882f11546aa8807082d14ee403859689ab0ddc2548360899f0fb480b44b988fa15aa1ffc04706ee0ffc03684b9088e424411a84a9148d0ffe228853b09790d4e1bb814484cf1d0c2e241b58e521efc203912a830b1b3c26a40b98146006600c8135040e371455f84cf164e282c1338b2f1f5202e456a820305fe0da42da40b98172290458540b993c62ca4435820915f602e42678b270ae6316c18583750b9636a460740b984ce00646e284cf07c20c2c1ba80b907fe0aec4f2833b10d6316c2e5803a8173371400dc37510d6278c52084271ae900666e28abf099e2c9c1338b2f06a6006456a818510d62a143b7801b07f20fdc3dd858b0a821adc204401b84ce2cbc2678b2700322b546e28abf150a1dbc4358313030a1cb41a981b500361c3403682891efe10c448580b90f7a3f7a386c267165e081c1a98dc5157e133c593801915aa21ac542876f030a06d400d8b29132a1dec3be820915f60da41018a0b02de061c372812b11ba091c671837b154e011443e89251392217465c87d7107611ac2208604836b0c4c15b900707ce061c46e418590d6371455f84cf164e006456a820306a6099c5978a0b04120da41e38afb150a1dbc0c283e907f20fdc3dd858b0a821fe41768411124a36e443e8aa6830b0c4c4358db3074a0e9c144828f1df2006c1238365036a1eec61c858a80371c9c3db87f480330dd47f984cf1b8a0d4c186801913ca294c60985708033133c6e2835300320f4c1a18aed201202dc38686c71ae900661868347068a2a5474882bd0166061400c801b01b50d4e47f8ad51656099c597820706a6278c59448ff84ce133c8538b2b165e371455f8b2716da459a1a9c4cf06a62c9a474c3cb0dc922e651689c0899f21ac2678a54903302f447444cf8146081c6d68abf14161ccc40c8e1911fe0d9c5538ad5078e082433f8bf515f62c2c6d48b19008a21844128135099e27244ac88b9121a30bc03f81251eb229f421b81fe899f028c1038b191b522c2c56a8abf14162d8c65c809b09ee24b401e89d314ae133c3a2492d8da6282c595803512360a64496821e94af00f44e988931a2e1d1252ac267165d25b64b6877e94a31afc82f86f691173a544458bd90e521f048154a4d88da1e42524c79b107929162e782c6806709e413b80329483175c60b4253862a094a51ec0e3021e403251dc16b0b3528d610d8fae84af0c2c12b437d86fa458a518c0810b2d023e074808f1d0605aa517c4870aed014e4058052945b05ac2af8a218486025a132c45704c916560338e35056a2eda200c4010b29) (q (ReplayFast.packedGroup 6 0xc042fb85f5129605c428c812088cb0c04181890d1eea24ac3ee8338888b0c2c5c044178bba105a21bcc091fa509861308dab0b1619f45cc443186e2091a213cb130a9e26c220cc6bf0d6a1edc25543e3802204da1dfc73508aa17542a48093097a086402440938e6a11542ea8549216a024c7474379898218642fa42d18dae3812090ccb9138624ac42383f10fbe0f1c020877f185a15742fb80a51f7e0c0c0a84039921a05e2008c37905a200442eb80a3040e0c744118dc510d6082440b881b06ce0ee41df83e3026a0c4c5258121100e05ac482829119b61f543f280390c82253c40941218626292c1dc886b1b72175c69081210c7a190485a901b19b60a242cc8dcb075a0eac1fc82b70f7610c21f1c0b907da1a2c17f89d51bda3fb479f8abd140e080c2da43bf90d600446dc85d7102e0824051820705a20c742af80ed04b6406c7948d2119fe04d4326868b1c2d0e3e1c78dc8877318ac6728e810ac21d8492843798022175c62183790146081c16880c116c6270c5f989c91a5e26240088209077234dc562864719090ee659a864723390de616880c116c627245998dc51ef22b0a168c67f00210abe0e283f1099101ee1e389c913ae32e4414833b0c42274a008c01b00aa2c3c0088dc50e66006c55d8b0b0146081c03d8aa317ea08245848da911762bdc4308c55013e11b40228967120e276c4a188490499004600d8b0f00aa2c34157848f1546092443586ab0146081c00885e10b962bdc5848da91176218462a846d170a33b469182d103be25b2157c01b01462c3402a8b0b055e187c3108207161e0f1c501831d157625cc1048369132a41a457b870f0daa22ac19d89d7121a21f47c1433b8dce3d4c3a242af8146081c00d8b0f00aa2c2c1e38a03063a32e44e489c3131231346978bf30dce3d4c19d886b04122bdc1578011157625cc1b486e31fea1fc219dc01b161a0cec4858af68677006c5868cb9139231345878055161617fc157c0a3040e172c04f8b0882c7058c74541318d961b2406d82ae803704c44358d4d003500ee403917480370cec098886b084e16bc4f1857306f2172c00d830b06ea1ef45ea803b21550e6e035909686f3305c098433b826221ac62f8087011604c443584270b5e15cc18583751f1a044c85541ef8ece41ec3fc419d839e04140a141318412208c0ce904b03de02e42a7861b067604c455480d31f7a428a098c33b03de02e430d854f10d63644825820906f227244c48959121a04c4101839b14fa2a821cdc2031cf90de635280b8867707bc05c861b0a9e21ac6c8904b033a08244fb8ad7159e2a7455a8441008a15ec4ad895912862724733880f1faa13c43be849d11d225420f7c86b1b22412c0ce82090ae601540b48bd10e4e26ac09a85cb06ce0cec6b880c103de2a344e48989121a0de456b8acf0703110452d43798ae60bfc24c8e4486771b1c3db81e31b0228cc6db9061176106763998bf500f6297c0ce80b90c36153c10480a3040e0e0419d89f7159e2ad45698a9d008a194443083bb20ca0de4064839b12aa270c6868827086a10dc3b7873f0dea2b643548c5514890e6e3288bf31256047402085f7185a05421bcc6510a9e13fc61f857d15b2118c492433b8172082405182070c36153c35289c9138625646268bf30dce330430d854f154a2a8475f8fcd1eda3a7c1f788b2833b08242b980a3040e01540b4819d0e421afc09a8dc51ae201ec19d875d0486392433d84211c721e9422283790c4e0efa1bcc9f7159e2b6c5698a9d07da258490690770a9a21844eb89dd0c461de462688891f9a0f0219dc57300aa1c845fa432585fe20941b580291f0e281a179c7d10cf9017602e84871c0a1c742df42a3912a107212ac40110a508ce36087830c75067602a86bf02d20672052c0a502e20542112c9631de106763c1867523d21cfa09bc00b003104c61518ab881e32ea448087570eb20c14046c4c7098209dc4d2401984120062042c963189a2fec4eb8d0d0afa10ec4a440418dce1f7c3eb401981e204dc042808d16720134280885116462c141f18b15010a0dec0518041003202348508b4f0bca21ac09888210e4e3f72098c54f130a04c44c64137891e021604283e3162a028c02080190a9e02348508b0516722d3c50f8ab1009603c456f819d1cf6034c2bf895512b6257c5e18b87111204dc5a0849b1fba1aac180830303ee08141928321044a08a4479870308ce1ecc418896f11fa07141f882f2844b0de47f54141846a0e6a09bd01f062a0892078c9e30146010400c8b4f160a0f8c58a8b41011a2ce41ba90a10a9e1aac1dc8963013e125a042c3e3162a028c02080190a9e02348508b0516722d3c5a38c65026e2bcc18980f1010a2d040a0819d06ea0ee46078d7513aa0f4419d823282830f8c58a808d18ca028c0208019160a03c40428b41169e472c3228b23009a04dc579831306f6174c0848e471a8640341b0814107ee062c3de801b14f1021607883e3162a028c02080190a9e02344f1819d04aa0214591425587c62c541bd808d167203c40268b470146010400c854f21422d3c2808419130a26342f28131987a30247b688d30afd03c609b8af3062602341bc825501e212b423290fd231e04c411240f184aa0de409b8af30626023463280a30082006458283e3162a2ce45a78b412396) (ReplayFast.packedGroup 6 0x19d233cc6c30d8a043a33ac10f06c9199616d83648017002c759450180161402213c00b084d189e00589ee8c33002c4bc41538016054a304c00b1dc117fe005904e8bd3002c4d945d7801625f22e5c00b193d168e00586648ae3002c5d24523801632b2260c00b1a31123e0059034870b002c1c243fb80162b1a1f1c00b14350ee60058b448717002c5a5437b80162c0a1bac00b16410d3e00585e8866f002c589430f80162b72177c00b155d0b7e0058b3e8547002c59b429580161d1a0d1c5f50bf6068c83c425b82d602042478ab70b31058e0b18714845b155482942098e86339a103c743008e178c80741f982921b520f8c00b1f21079e0058b4b168a220c59b41378d86109437d40918ece02443b24135851e0fdc3044131a10e100208bc7bf061d031e05684c709820a8a051c00b14362bc45a2814f0292189a030c23d062e1afc51c405f8abe3484189805f018605842c583f706be0d948a982df11c6002c2e08dfd0709017e18981f121ba0d9202bc9631979015602b80b880671d6401987568087202409840419bda01d44ea401f8ef61df44eb89d51076313448b8175119a32f200dc463110d00460a683948017371409b801b0022007c56883e3001626fc551400b826e006c008800b026a2aec00f8ad10146081c021892304122bdc1f683b706d21044177841313aa258c17f83e3140621745e98b09188e16d449b877f03f2031c08b8f5d103d007e00881370082278c00881370036412c1ba8b090146002c09a820707da015430c80b901ea226a008ca410bae21ac40d8367069e205c09b89290022028c103800b026a35c456c83ed003e2a3483b8173139242343268c4d00be018419b401f801604d40518207026e24a400883ed15b221ac1a78acf0cfe175c40d8367102e1dbc060801f00be02e4569812788da0e3a02fc00b026a04dc05182070b9624a45fa90bf0cfe21ac49c801118360ee41168e5718b602e412d8f29153a2b645ac8ad71ae22ad44fb8acf19fe41a41f6864d108e41944cb89dd0c3e222481383c08033079c14a400f8d6e09f2005c01900160c4c007805f06f60dd4093834d1d01049e02f837500320dec007812707ee162c1c58dcb1d010e2e3158f1c80bf003c291800f00320c4c2b0880d0bae33943e5881c8033017c00c813683371b3c1c540f78abe0c4c5258edd021d03b61898b808033003c494800f0bae17fc00780110032290456b4019801e24a400c80ed040e1b4c05c83e301ee2b6455a89b915a62d644358209132a19446dc8acf153a0cdc236899712ce21840b4c943107103de520800e81db24e400740198da6003c2af8d210bae2904494886b041236e4076825b2035003e005801900360fec00785a315a1003e1fd819b02d2003c07b85711b8a0c4c1ba8d5b0c32427440c90aa8b47004400c43fb801600640b4800f01ee15c400d8dc515761b1c4f187b7110a1c9c568906f0e2a087c17d891b16e62c3485487650ede2a120cdc9bf06f6002c00c8169001e03dc2b8801b1b8a2aec189900d020a12a4366880d085e10943dd888519161d9458682210ede1e1c5428f1315a103de00580410031003e007805f87f6017a007c00b0032003c020c5cb003621ac5e88c5b00222b42007c1691b8a002c00c801b1612081c45d800f0cea2b42007c1690172371400580191b52081c00d88bb001e2c2458881690172002c00c86211b8a006c55d8a0310d60d3c6dc8af7154601141b680410f9a226c7b6819b12c6306452b8b62808305a405c80190c42187c6e2801b1576280c07b80f914ae2d8c4e489c3121a31345f9811d1de62244020400f80362c241038b111576280c435834f1b722bdc551836f0cea2b4401e8cb91392270c6268bf31256047477985a3001e07e4458467590d636e41a78af71622278c1ba8619161e3ffc07a8d6a8ae315c476f438f871e3fb2323cdd100d918ee7a980408c7304d45784635840e2d32313c4c70982269230cc30b06c229c480646059c060c3469c878306861d940488c308bcf1b3c54445e5862634845c086cb0d9226b40878e6d06c9178639a87f68ba7090c4f28e05183a036a2d7c49f0dda1c2a2c3c6c50d7e179c254837311fd156e3618ed68a330c0c40f450b9c0a0a4472040b981722cb2168c2d11715140e0608a8c892f15242e48f368687400c22b86fb042a0d0c51d408f8bb20dcc047425182d6094424b41b58a92218c0da450181ba02041c244f982d60944247406980d601a42ec90b50d3e13e46108eaf02d513fe17481bf0a66162a268ca9f0cb9055e2a487350fe50246147828902ae162c2688e73012113263bd86e4895b33f438e89a8889705ac225848e859f0b3c4b6432b8dba0cac41443a39afa3ed2085c85b02150e2e18c83a2862b1afc18a838b062e203218ac7230d7e1154256830b062a392a256c6bf07162032255c98318890e2e1c58ccd08aa28fc39184ab101612b428584c9216a1672264c5dd07090e2e6668455147e1c8c5bd84ab11863a8435f838b0b0e115463187d901ce3a3a256c7230d7e28e422a8a3f0e462dec11e8243118605ac68e435b86b64102255c45502d608545bd449b8f6e1fda24cc1bd177d125e0b585930b2e1144070806c891f05ac51841718d5623cc249896c82430c0c07b80c71455003e65c8be7078e1b8c00783391006))) (q (ReplayFast.packedGroup 6 0x141e2a7899313221954798440387c61cd4380837b132219544cb401b8d660b0c19b83e3045208e411f83fb1c0a006c34a85b708c61c0487286551321006e16c82e705de055c3fc837b0a6e1a4c022801b0b6d07061b2823f05ce0b6470285b90d2a1a4c3fc405d8ede1af437e88090716185c1dc8087022201740e086130a0e095416f838b077218d400585ff062623541b2835f0452100c41589c91a5e468a201c3af098236ec1b887bd0df507060cc861707c605bc0e6818913a6070446a84030c7218d4449920c80bb04440cc86bd0ede0e2c30b83b907c61c340b781cd0312274c0e083e911aa017431c8635076e224c46d470d8e3e1afc37e88090e1a184a37ec61700d6019c6538613102e044428985bf0d2a1a4c2e4881b0e3e12143fe8ca1056a1bf240dc0550c6a04a4005916b0ff217fc15b83130579205e02a86350716167c1dc858b05861f0c16f800b0d6617fc18988d505020e941d7894b11b620ac1f889c90cba34bc7e747c38d7e206a35ec6170ede18ac31f86410c7a42d42b880930f86394c65385c10b721af42898679102e206e38f8a14902f122c635855b0b320874534440b8802102a3e1c093102e1f0a40cc65112951f0e1ba837b0716095431a86511086275c4ea8c4d1832027c65c82df0f860c3a12ac86304a9205e3d28813001618d4200911a902735048e78de48d7b18f4320863f194e1af2404c62d0c6201b23f8c4bb0a62403a3f2c5410a661fca3eed1e920151f562a086630d451db60b28667074e202c307475582460dea3a8c0d5180105660ac84fe885310a477645fb8c9a183a1ccc54f0eda18740a484ef123225c41cc87550bf513be2a78e7512061aec3a98751112a13ba3e8c91913ae0e4c1c8814d02921d3c13c86d5109619543a2450181c6140492747cf807e0d923e1c21d1cc913f6216860f09fa3f823c8c31b0b1626047db87908cef26dc33b8a148ce73c9417742f78ce6183a11dc7250d7e1f0c11d82f70e361fdc30a86f48c071cdc3e645058ace0c4c6908fc70c0609a42828673050a10b423d829c8f9b1b1446f400f859a003a3e5c6c3089e1bd22d7c7370b5d1eae1b7806f07f51ea62b08d208f4722747fb45af84362f2c2d786fc8f37059c061479982ce02e23c8c16707591e3e04a86388edb016468345df9a3a177c51e47618eb61d7e25f860a8ebb24ac507460382ce180c361880c8e8f021c00c82bc8e830c4c7d283f7048a0e141ae46d791262112345c27904f6186222fd125223a1cac11e91a90222117c4c086d7021d19ce33b86730b15174e18583730aca0b946d781091776174a0b6c1b902d917e6187836706d204041fd45db8f5a1ebc3a685f9029a05244c540118e9e004444942f3925e0bcc26385f4882f11c421d85da85e724bc4988f3b060a225202ec4010f9e0bcc02e40438d961b241858373095243f4021411790c6045a162c6b3058a1eaa1dfc6b30f522fc2049c0930d16318c20b4093877e024c3cc89fa8957153c7d38fd487bb2fe4255434785fe361a021c6bf00850186394830b06920d841ae90d306ae06ec35f86c917d6162c5b2834707ee2ef4030879b1ddd0d263658243147101861b88a4f00c22ef485d806d0f460f741a4473f8e5608f451740718b922f3c038858a85cb36bc17285648e6717642b0832e800b1c14249896d000a22ca398cbcf05a1021632880848c0b1b0430241a39006068a20cc71f08311ac674e887a86b3153c85141ab838a06aa048c5e701210d5e1ab835883970dcc0e543198d860c62340c6690d61192e033878e8bd717ac34046138bd6192a273c5eb09cd13962f584e489c317ac270416d8bd605b205cc6130171182e30580b88c1f183c05c4727a2ae02e20b3c167017105760ae80b889b3136405c46338c6602e231bc637017105660ac80b882bf057c05c416582ca02e2301c6030171134e26980b88cef19dc05c46678cce02e2331c6630171198633080b88c6318c405c462f8c5e02e2316c62d017118ae31580b889bb137405c46738ce602e226fc4df0171135e26b80b88adb15b405c45678ace02e22b0c561017102162aa8084872f00241cb44198f061062192c3b10649177600e8a508777153c1dd43ff8bba0ffa0d5c65303551c8e2aa8a4c8e430dac42e45218aa61482197c869065d17162aa87908b1f10842c7429f8baa0a7a1bcc7371b990d6e2a7837886b30d641ad4025804a171226ac0e309a911d639a84748e3b038c5d1441589ea10521bfc37310dd099e1bf84b28003000445841ff86e6099a013c02703fd00a601489408e17009c46346ef80d62d222c3cbcf1e090c66188858682830c640a044b98e5212e2376c6c513a11b5e36491428d6f0c4c47146b18abe2b8a29fc7c10a7d1aa636b8c808d1717744bd467f8e4621fa33ec6c5115d19ee3e090388ce31b1c5f044b78e4612da2b1c5631d450d8e1bb836283eb1b140fa4615884219c218bc1b12241067602385e3033a0c5a308c98302010c5e11e8047062d0d8e08486d71c0a0d8a27fc61101710c5e18b873121fa09c48584363847a43f41b1880901c612148a184ff0b7d10b630a80b885c308d41b141a782121b5c7028b8b144e2f3c11c81a70cf60b84174880901c610a43b641018e5608f41f9916113ce10b440481008cf704241bb83608ceb202436582450d92) (q (ReplayFast.packedGroup 6 0x6c2a78903085611d417d87f70a6212ec259804908a612361b98d7288570e2c31a920d061e130465c83030602175c46d89cb0cae0fbc4d1800f0c32131c3ad42818d660e2c3bb87790c6a1504287808b0112185c1f1876f05020cdc2ff8313081234bc2158375128a0dec39a81570a4e14c4246801b10323ed423a84c0891b1cd430b8809159a0ab415b900704ce0eac1f4844902ce236c3628d7d098110ae30b80890a8218d414085ff08660dec2158567091a1b0c362828502ce14a4216448d8bfe12062b38d20886702242fe8109092d10ae1f1850f07161de43bb8337081210ac4ea82eb000d10ae1f1838b0ef21ddc19b84090dce3fdc1f483ef0e8a274c4ac83e305d63f4c17780d50aca0c3a204c9c913ae1e8a175c54f0d66256469789030246077c67a42818c56024c12a8e530b823cda12ac37b06ea02c62aa8a1d0ca22592008c00d0a82022c3b7805510c6042c33787c50ae22b943fc87f302ae1c7c39b840900d6006c15a86b10ab612342738534801b185c3b780110d0e1a0c342800d0c5618fc31e90b50ae21394049837b01620a0412a8b950cdd09561ba864d04a90a0638f89ff1cc9095631a83b905be07d60058d6881630e2c32683b90cd62f3c336855f0c6a0bd43e187f905be002c17182e70d6636d44eb89d51a5e30643808cb908c60c3c71b85bb03ea043a006c0110d0a1a0c343864d0c2e0ee41f1876f066e0a04330866b179e19b42a786351bea0bac629864305320bd43fc87fd0f4a260c17182e705be1acc20182fd06ca0d74084800d05461dcc12a400d8e6e1cd433e838501620032175c76f1bea18d41dc857107161f0c16f800b1b6a17fc4ea8f3105c645aa140c01105020bac085866f0f7e352c2b842eb8772004432682eb05020cdc1ba854d0d0a1a1c30b83e30ede18d42f5819907b2314c0fc8299054618243b984031f8218e41f68307060a0bcc4b189d510961e943d787ad0fe61864394840b9de60dea1ecc3b9066e0f641c542eb8c2e0baa140c0110d0a1a1c326861705020bae02a862f10120bac31a428187720b7c359833706ea153432683e30ede015c31a85eb001604a43f9864506f61cd42b882a30ee61dd412acfc10c720fb4179906a80af0ee435983370a9a19341f1876f021602543378571071618e43e387790eee055c179805706f5004600882550c69006e03580670c25004635e801b002207e41c58375066e185c1dc83d90c5a20241408cb9105630a418783af061618e410e88d5226a0d145098f7e85030ee41c583d905d6196432d883f0a9a27244e18959050218e42ff874b0016097c35f871f1afa0c3a140c3e3062623547bf81650b160b0c14087450d6e274c8018ee5061d0bae1c5883f20ca18e418988d51efe05942c5828105ea1adc1d785d70f4a0bac00543d98a9a0f8c32890650c7223541d9830f07320ebc1e589d307b2275449785f7028e30c21ecc7df0e710e663288819073220aa1d9c651078e32e440c83998eba270a0fcc6d3066e0dd42a6861707720f8c411810b10d218bc62983d90c6a0a6431c865107da2e8418783b105fe0e64201835b0ea625d448e839080231af419b801b06ea153430b83b907c615c41518609021618bc62987730eea18d432884031f8218e41f682f305fe0c1c18289d510961d3c3d787ad0bb625c44ba8959123a0ecc1ca801103f10ece2a683b507661be401487d7115216040d580d68807240c4b885f70bea051c3a6906d07d20fb46f0863880371af419b861707720f8c3b7801b0ae20a8c08588690c5e1dcc3ba86351f822e8441a8639061e0ebc1f682ff09de1f420e0c3370c5e153c62988690c2e11fc1bd85a30de20174071840317160704177858b130615ec17a895b0ff21fd44a185370e56399c1fd4403900e381441a8243057638020e0c11108fe0dec19b86171716144c2df82ef0d26118c2bd895b12863b641fd82f91911017600e86c9090a3814219401b8d7a1dbc00d805d03821c7c23f8d41136e32820e0c58b0222314c434810b0fa6055c0e087f90d26144c149c5bd0856122a0e0c2b70f410176085863510d20f6431c83ed18a60a6419b862f0a9e0ee432188230da6185c3b7808705860bd43e182df00161acc0e086930b92173402e87fd06f60bbc42587370caa195c1fd840d134e1e0427884f5052615ea0e0c10b010e1f0c16f82c30c6a190c629862f10d2185c3b78403171604244058e05038216f463086151be9100e43483d90c720fb414c83370a9e208c36983e31e6e15241bd805d1096195432b840d134e1e0427684f5017e15ec183830512b625bc20f861880bb0cdc4eb89d512b2240c70d857d05fa0c3c062800d801a33da00dc6bd066e185c1dc876f07161de43bb86fd101201742c587c30586102c16f86350d66002c2ff831311aa0704084867905de006c1ae84810a0e0b8c16b85250b6e118c20186070d2e1fd2292c6950d2645aa283c3670eee1de41f185070be6118c2db85c906f61c34187837107f6011478583bb02463174292470d90b201ea33ec1f50cfa0e12240c58b1c0a0a2c8088c050d6e07d424046078d660b0c3bb8779066e0f8c3b784030be60b8c30345f3a41a1acc2a787770ef2141c38485f310ae210a2f9c7790caa195c03c874511ea274c7be83cb013603440e389cb139a225c4d185f30eb5) (ReplayFast.packedGroup 6 0x201c1f488d5108a18e44ea81ad00ea0dec18785490e6a084e5e58d7d1c7d04be434838b017e18d416f86b3025e0fdc16d82e90c7206b41bd85490bc104be434838b017e18d416f80bd8d660f8c05e821306f502f640588070a921cd437a8425047e1fdc16b82d906ca0d7405e867d0bc60424097900e847f202c17182e706ca0d7405e867d0bc6042409787f0823f00dc05f863500160b7c00683b90ede20cc1c587790eee047c09d823f06f6152439a8e7102ad08fe35983e3042706b431c821306ea25145c78d2f13b228747fd856108120cda109c80b1c0a0a2c912823f1d9e042433e41ad876e25844eb89d51a5e30644a2837520ea159c7ea83368277021c05f863507d20fdc6fa88450c7215244eb89d500ea0dec697830f1a7e1bb47028374823f02fc419838b0c6a002c1dc880705be1acc1f1858b0fa606640ab837b023e0fa446a88450c72275c4ea80751a5e0c3c5e583fb128a3bac7668f0b06ea41d44b78567060e109a08fc0bf10660e2c31a800b1016201c16f83b9023e1cdc1fd813b04521ef41238cf50df607b44c98b8f183227644b08639057a0eb41d781ad02ca3f543508585066d04ee75c83650d460444082853706ea0bbc022813a823f202c4038a5d0dee1bd415a82fb084a096410787ce817f218c6ab8da708022fda01bc3b90ede00442b8838b0d7e1c7c15b803700d635f410c8213098202fc2a5816b0ada38146a0833706ea109430d839908b206d431a40bf802215c43b780bf0d7e0f6c6a040bf802215c415b86bf0e3e1dbc179808701120e2c6f287bf0c6a047c19b80bf179e0ab433340bf8ede003400885710e3e0adc35f82f3006e35f410c838b017e021c00c80891a82363408f833707f60c3c1b481f70d6e182c1418638823f1afc3e589c0806f0adc3b780110ae21afc38f82f3017e00346a0811f0126377c516806d07b607346648036823f1dbc00885710d7e1c7c15b82f3067e1efc6a082550c6a022400684031016047c3898eb90842473c6cb84a1050216c434f44218cda16b434f411f866e1dbc00885710d7e1c7c15b82f301120e2c38c8cc9023e0ab42b644038ede00442b886bf0e3e0adc6a083db073a1c6468e88c287b710844e0425580221dbc2b882b70d7e1c7c17980bf001a151c03681cd04aa08f4324820f006e0f6630a8d4084ab1dbc00885710d7e1c7c15b82f30a8e01b40e6833f0fc215243df8635011202fc1c5800d1a820eac1ba85dd043e27b401b83370bd2095433340378f9600da1d5c089022219b481785bf0b1e1a8219fc6bf0e3e0bcc043808900c60bec3fa87f70a92151c34d8d41102640bc28942f39306018c837858b0a8214443fb42b7802212d42b842ad84aa0dd205fc0110ae21dbc05f8e648503108430a871308b20d94250849883f31c7c35f89831bca41bc5148f3c817f00442b8876f057607e405f81231a8102fe3b780110ae207e41ba82bb017e0cdc1c58089010e00640798d1d042a045c2b6863504ab186c1ec40f381120f841f3831301e507e605f871f0d7e11fc63d87c30cda07e46a040f391aa03ca0fcc11103f211648178c1c83f33bbc396844d11aa29944d6414f867e0d7a091c71f0d7e260c0318de520de28a48e78483192902fe38f86bf01261f2c45c401b8b16260c76940118ede33ac006c76f0c2e00342a0801b10d218fc3178c53066e153c00887c1024614fc3fc82a30c120dec17c83fb1b4201f65d0830e8023006c317863f066e153c62988690772004431a800d0a1e185c16f800b0d6601f40fc86510cae0dd4219837b1f8218e41f680bf075e0f6c18782ff1c36240c4c989190e023b2c1c88467029e1a2a05fc00d00360b7c1dc86b300fa004431a862f0c2e314c31f8337001607e4328837510d210cc7e086390cae153c05f87a1054502fe1bd83370a1e0f8c2208d9f0af602fc0fb895505fe0c1c5e1830f0e021c0c68784670b9e0fea0fcc6b305320f8c0f98fc10c7107ce2a783ed10962754497835b05e501f61dc82df0d66004431a800b003618bc31f83370a9e314c14c8869001a185c3b7864d03e619a420182ad056e07e417e82a30ee601f44ea884b07d20fb41d2863880fb153c1f1892f05e63cec31c81470755006e0088635001a15043b7857102460b7c005807d0d121a0c331866900360952091c08b0f821afc38f8de30fee165417d407d802215c431a800d011602241dc82df00160a0434a8699003601f431586410c7a09546538edb0b0d01f61dc800d002215c416f863500160a0434a869900360dec359838b0eee1de4287808b0c2e0f8c19b840912b23134697807d0a9e240c215835306ea125c09182ef0e620dcc0849106892f07540ef8e051b821c221a9c651073d01f61f183b9001a143c008863507161de43bb82df066e102469789590c2e002c2ff8571101201f41e885051a7e0dd203ec38b0c6a0f8c18784c10bae236c1f783f10cba1d1477289d280370ee416f86b3002218d4005838b0eee1de42b8800d0a82143c30b83e30ede024c39a83370bfe10241898959003618b44048497061e13042eb88db07d20fc46bd807d07de19741a98cc305dd01f6287808b07c61dbc1fd803d200e19743a287f70a9a274c29880d500fa12ca24bc617043a0f4428285ef226a0dd421a80c50a9a160200dc6170bfe0cdc39a850f0116))))) (q (q (q (ReplayFast.packedGroup 6 0x36d44eb89d51a5e30644978057066e109c2a7861b0d4a3cec2fa80c703be468a02bc6690126170478d8593202a31ac76d8a36804f00dc0088067004e0cdc02b863510c6093a02bc37505be024c1bd864d03ea0ee2013c057004e18d202bc57300ce00dc1ba876f001a33ac1c582df00aa218c30d8056804f0dd42a6876f001a00dc0088ceb0716019c32683b90eee1de416f83e3107e002c71e81ad1b6a275c4ea8c4d1832267c1cf809b06f6274c45a85490e6a23644a3806f004e1a340ab87fd0fca03ba037c3750d660f8c67a8a910712077c117881f059602ac00a8cca804f0dd416f8db513ae31341cf837b0e6a15240798efd0c7209246da89d7189a0e7c1bd89d51832026c486854d1c7a1ddc3bc83e304ce12ec2298049022a01bc238848d061e13041b48301004a0c0c013833880df36d44ea8c190136274c45689d7189a153471e85a91dd602ac1f880fc80cf00dc1dc876f001a00640088ceb07161ddc3bc82df00ce218c31a800b00de03cc31c8313023e04a419b411f8c720dd4049837b08da047c0a741298c6a0dd41c587770ef20b7c35983e3035a04a409dc94506f504a61c5863507f603cc31c83750eee1de416f86b307c61dbc2a487350276118c238847304ce102421a844912b2148c0948ff713aa306404d88b5037e207c18180a1061e1b1478041bf8a9a07548318130825318e431a838b0eee1de41f183ef07e222743a289c313a62fcc0948a1d03aa04c209dc3e305be0e2c3bc877706ea18d40d68709045604ec77541ad971e34bc4ec8ffb081104ee31a83f107de15341c587790d660f8c09489d318aa1d12094c63507e20e2c31283cb013620642eb89cb0cb2268c305800f23f503ce1ba82df0d660f8c4b089d713aa34bc60c894506f6024c19b852301360c1c18289d307122052037c63506ea0e2c1f1876f00de024c19b854d025218e42ff83ed01e61894709847113a60c1c182881482531cdc1ba8475098204dc30587cd084604c2037c37507160dec23680f30c721cdc1ba838b0f9a01bc26080b10f96108c19b81370c1502c61bd8375016204c2037c7370f9a3dec0378cef0d860cdc1d78137026103ce39b896113ae275469780750e120c3c1148f7b175e1f347354067806e0ee43b7800d00320044675838b0eee1de4079813b0c72019c097863480cf0dd41dc82df0d6620fc005896113ae27546978075061e33bc4a2837b0a921cd40ab807b0d463ed4094831900ce074a09dc0f306ea33ac1c583b905be025431a800b02760dd41bd846d0626053e35987011dd617144c983e9133e0e940eb860a827718d400580930a921cd40ab83370d461a743fe81290bc60b7490581d30b16019c2968fb509fe11d4260813681e70dd467582df01e618e404a8635001604ec236837b0a92055c351869d0252178c890413b86ea0e2c08f83b8826f186c40c413182ce183a08fc6390d660f8c3808eeb13262e3c69783ef07e2267c4ec8ffb143a10243eb860b0c1e0cdc47784bf030e1d6c13e81d502ce134c63e855a81e70dd467583b905be1acc1c383e101e60cdc049806f247e0dec1fd82ef08da1eac022811f00aa155409888550f4a251464889991336194c3278bc711d6093413c86e905a904c620083170a8226f2097c13110a5047e31a83ed1dd503ce675838707c215cc6b7830b0d8a0c642f49121062e021c0d78eb9086238ba03dcbcb0a921cd41d140739716144c89086a0802300442b84019801a1dbc675857107721dbc0068ceb07161ddc3bc8037017e18d40058073003204bc079401980e61dbc00680bf077233ac1c587770ef200dc31a800b100e0b7c359854100321bdc37d87db0e6a0dec03d855f0ac202f61ba8a1d1a62251203dc37b0a1e022c35983e3066e47a42048d2f0e0234fc2318375179e14d200cc76f001a00dc1dc8ceb07161de43bb808b017e18d4005854b05be006403d816b0ada381419b861b06ea0ecc2ff88190ca2287418783af13aa3a444978d3c80f707dc05f86350d660f8c0ea820f042a0fec18784c106d200f405e83370126157c2b0837b06ea04b403d40bd8a1e1acc1f18409121a34bc19c8a7d0e020094177847108ce0dd41bd81090bf901ce3b7800d017e0ee4675838b0eee1de401b863500160b7c05e80f30a82143c05f8ceb071618d440386b307c6047c351869d026e0dec04987350866055c2f183370dea0dd4296920b081210d427f895900e504de35983e3026e0dd4391846d128a15847758993066e306444e413787c6159c2af85cd066e0bbc1758408823f193429986691086055c1ba89d7025a0dea079c0bf0c6a202c01b82df0772047c07940bd817e18d416f808b027602f208fc64d0b1606fc0de836504524392079c037017e18d400583b910160b7c359800d07c61dbc08f886907161de43bb812f0b161f4c11f80f30fda1cd439b837b07f606b431c814f061e00f409b917f075a0d940b2822907aa01ea09bc80b100e006409b86fb135a07b41b281050425053e405880707720ff40a78019026e1bec10981ed1359084e4058eb906ca1a7c0888585069d053e177837b0c6a0f8c15e83ad075e0d0c0b283371faa0bac4e440f3871602fc31a880b100e0ee435986f70032084c31c874722fe0aec0a780f28427201c4b081ad13aa0dec03a854904260c3a11fc0bf0c6a) (q (ReplayFast.packedGroup 6 0xdd4328822f05461e546948d41107a0aec21a833f0f4a00cc42586bb0d72275c4ea8959122e24bc2bf839106b609dc012422f85fe18d41f686ad0806358483682d707f5000e31c8635077200dc434822f10d218d41dc803713fa0a8c3048ba1061e09f419b83750006153470883fa88071ab4708423f862608fa105cc4f17f624c410586e080e718bc2b3866100e620f2154c78510d20aa2200c3030052082c36f439ba2661b92137c2950735000e11e872b0c5e21a441980030a921f643f580630e361b2413742a990660aa431741a18cce0682158c65106a6212c1bd87a50a921d0c3f942a997421e144348fc10d8224ec41982b118a20aa462943c58f0a1edc3638767056321a471182b1078908be2b38661045d0fd66288a4885530aec710876b055213821edc8690c5e388a001c8690c5e20dc4198003031a1f543518667172d0f5e0b286670c1d0f56263861885a3198416843b3862643341fb87308673150c229833887470dac1b482ef034e0fea1cfc6550a2a17d21ccc5670cc216da1acc6cd09a90b6e19b83750a9a0b6a1a1c8790fae02b449984ea8673135c28643338ace2d82197c30112d90cae0078ff6862f0bbc069836b1f090bae1fb88d50f92121c256867085d3313c5fd893104162f02173c6670b150b8e330862f05bb159c30542db98f20bba098c56d02610b5e3d2846307e50b560a385fa85970c0428c42bf8abe34820a6c14d0cbd0af623784c311950ade7938bb2856b223c3d68756855b01e43da428b9a421b2c69085e50d920fdc1fc810f224616fa05cc4d7017207b60f681650f750a0613c859284fb042c13e8b69174229847e08281055a1cca140c28116d20a2a140c8690c7e1754140428b97423f04530828b0ac20ab631a830f06ea18e430482ff099d0a2e5d08fc114c218fc31a830f06ea18e430482ff07620fb414590170b363c1c7e0863f174202e479c8a05030e1e741ef428b861e03141778dcb06d60ccc4848bf31fda17ec42342558abe17043358254850b1984141c5611e12182a140c5491ee61a9c0c68f3884fb157c2e0832e84f7166c13cc0b91cbe183a02ec05d090a13942958cfe849f217c40640ef89b203ba0b6c0e9049d017e18585c3149627845bf810f08f6017c061816d0b7109b6225806c84b3292c4f0834a84ab16e482685b682330c2c106811884a70fb444d424f88a22672123c55f02d6014c11a8252823308d408c836104d606ec16d840483e7002c6a982de811b1d2400683e30eae02343ac4033866e153c3a4800d07c623e4481906d134625c41fa8759006618742a241c187da212c0f989d504ee267c08d40a3866e12941bd40378e92003430b862f0c7e0cdc2a780a305be093c15180370e520dec2d18cb3070100de3a4824f01460b7c12a8749049e1824123863901460b7c629879d053218fc19b86430c5e185c43487fd0fe61e943e084e5006e0bd45e781c0806f0f8c01b837484ab314c3ce863f0c8618bc30b86850a92150411684e503820dd2127c0a305be314c3ce864310d21afc38f8c72848f314c3ce886907ad08fe37988d51445028e3d386b30c5e18fc19b854f18a60a6430b8749001a0f8c11f8903123226843ab811b098e3f0431c83ed03e609ec32b80a2847f314c3ce88691f82314c31c82ff13be0c3a117c833106e0afc305860f173a2e32116c00d07720dec15183370b46321c1c040a38c720ee4006875904f21d5c1f18033098a028c1da8f0d0c3108ae30d8d4706b1084e135826d0e86012a107c4d70ed507d630d896883db057c0ef8dfb02cd077e26f86cd0ec907763658d6683af083c11b819a837f17345e78e050156146a0d6c4dd0c963abc07e41298d8e1f2409441578eca221426b806c829f08b41ba40cb87c61d1430c80cb0da905166278c19065504be023873d0a7a178c0a28e071b8d04a626e8764823f1afc63d40fd901215b4079c4dd01df198c30540c79842039c0aa40ab8b9a15a2037c15f0171019e2388814806f19440f940278d7e0e7439291cf0de900669248f9b06bd00361dc876f001a00dc00c801119d60e2c3bc802700ce01dc19b806f10c604ba03bcb8b0126170478d8513202a16dc84d848b0a821a7a037c0370c6a002c3b7800d00320044675802707720e2c3bc806717160bbc3bb82df00de01dc69780c723460f8c07789a301560edc1f68961104a2774187888919a6118c1428bcb07f60dbc15783c081df272c4ec889d108902ae30584bf0d660f8c055875b11ea23c416581dd0e0e2f8c03c822f07960dbc15740c78772003401b82df003200443b78ceb0716009c3bc806717160bbc31a800b00de01dc6978cd308c611ac2db85c906f502ae7be876080ef1ddc3bc86b307c626844e489d70812026c4b088451086143c03b851713a618e443a875b11da09d47be827d0c1e1adc38481d503c20ebc4c9816718ae1b0c65b9013061d01be31a8b8b05de0e2c3bb877907c601bc05589d71ea61022055c54f17160bbc35983e312b234bc48180ab0a2616dc24b858b08f61d52055c3e30b920bac1bd406f871618d43bb877907c60b0c03786570caa10243a2895913a603447e9406f8716186c2ff83f70a9e18d41f18db51c7a175c4eb89d5078e1304697892f223217d479d83fb1e16031a033cceb07160b7c1dc83e30c9a19ac33086350016) (ReplayFast.packedGroup 6 0x3742ce40d58f6e1b1c2a48729095d03360bf86dd16de0a9441d40998c1200a4480403d80060e2c75a86e0804b0a8c01e82df0d560cdc187802506f6168c04c80d5019a3b142a5854d0a9e0dd43308b8b01fd0356001838b00aa1ee42a7861b001a1292066c00305be1aac1c583e30c6a03342a9855101aa054c0fe881f02f2081409986230df105e61e786251101054e72e8bc081ab000c1f1838b0c6a03342a7854d06ea19842a580d305de054c72840cd8d560ba46ca820b12023dc4796893f1326188c4c2877d019a1cbc5e081fd03390266355833701aa0264014863481ab200c1908323180d026600186ab066e200c17489930e5e24fc1c583e30132261c2bf877d0ef62564453409980060c0c18088030d560cdc1c583e301aa0ca41938d9f1eea188c4e48f690339009600182a3007a0b7c3558337061e0e2c01280550f72218c30d800d0052025431c83bd0ade20b406989c905de3a74291402985fe1e3a012c03d05be0cdc18782a3004a00a404c854b0a9a153c1ba85c90cc2394407fc36b05dd0266001838b066e1aac48089091386261418780991e5a130436c88288133000c355838b065a1b7c2bc8cb880530b7c001831f06460c84181830110061aac19b838b180e0264014877d1d6a128a04cc00310060c8c1c586250afa25644e48098804b00f419b863505be0a8c01280fe8267154c43880290daa160c601921e81ff000c187838b01fe000c1c586ab03da0c3c0d383e3098205e42a985510df2207c09981fd132627541988a9f121a229a0f6c62312d505e635589311202240c4c989d5130a270c0bc8a9f243e22720d3c3cf0c4a03547df402580060c3c151838b004a03fe3be80a5879a08147bb402580060a8c16f86ab07160c3c40181a713aa18d44c98a9f06060c040f683e3014a10ec2218029004a229c31288f6814b000c151830f05be1aac180838b07c602944b58cb901fe2262052c6170c361984052806484170f3c312875083db000c1ba854d0c6a0b7c355838b07c631540d389631326275404e8a6d0e8a07b42918901139226147b58099243e1b520f6c54d0d560f8c180830310f218642d28171087622cc10189c5185d069e6278bfb183204cc4988f6b013210020cec0590daa254c40a85390872119c24a410b80060e2a042c15f19b607b2032c5670cc217242a4869f2416183a01ec00300ca0e2c1878337007a01543dc809504ee186c2a7800d0c72168c1de8d7f105900f619b830f0546019401e80030b9a0e2c1f1836302120fec115861b0fc500f619b830f054600f404287b7149e0fec001838b07c62a143f1876f0c3604a2042c003007a0dd431a833705460e2c120824f0c36021201ec33706ea153418782a300ca0034304803d033a0dec0d3810a833b0d9c0ce836907f500f630483b9001a0cdc1ba854d0c6a0c3c1518065007a168c10589d504fa0fec080c377047a18440808d130f4a40c213ec00306f618241dc800d066e1534151838b070228040858b87064e29d201ec1f906ea0fec31a827d12c6275400182030a9a0e2c04e803d16c627244e18989121a3dbc08e86e1186e10ec30c427d8006337c1c5427790c61efc3dc87290bc6152420387fb0fe619bc15c8ca30d39093e3db86c7048220446f9422f8cc2159c5c541298252077c24480e319fa08ba120c7b70d8e1ca46f981e308f2090c071822f8ada2e02115c6610ace16e20fcc3770339066e63b87291d0a260c12040658006019402a830f0f7202541c5833705de003431c861b01a60ef45a8882c80cb019419b82ef03f2000c1c1837b061e0a8c1c58a4f03360fec31c836d1cf60bfc1de87ff1a5907e600681f8844f26040b341f985de0cdc187806506d611fc18780d300060e2c11585cb0cc2159c14541c18cc20cca0cdc7b70d8e293c07688851c0a089c121819a80cb000c1f1838b05460c3c19b82ef0c6a0dd41e3882506d6034c31c80650ede003452787b701da0fec2f38d150ada10dc488406581a60dac1e38b631dea2724180830312b224346618c2f00ca189401441a78646261a085c2a3066e168c14b40f18baa12f2052c5670ba10236214806e81070b943de8dae80fb157c127407389f61382001c10b000500de18583710105005e2a78bfb002d00ce11c8360802f24bc2be80a51e75000e13e88690c6a0cdc001878505522e84151830f078a0b7c3558fc10c720bfc1d88033006e153c00b880507f6244c0d38cb705dd00de317807305c619842b3883d0b920a7430791c30b7d00ce5d0830f0c720bfc1f682df0d561e1443483750a4615344eb8e1b002e258c1fd82b107b5000e31a83b9006e003413e833707c621a47e0863900060b7c005803300fa1934328837523ca0dec04690e1054502362a786b30b56110425286db060e1874078898480fb153c1dc86b307da00341f181c120da212c30e8305060e27544cf808c80670ee416f86b3001600dc0068ba1061e0bfc1d8803305c619842b384bf17161d5c1778ba7134100ce17f82df0d660fb41ba85230a9a24644d0906d1d961d5c3268147097e13fa001cfc10c7218d41dc803704fa0cdc43480030a9e01f418e83f5006611fc11782a30f2a34a46a081f9107a0aec1d581cd07bd08be23f837b07620bfc201844107f60d8c18b403387620bfc13e83370a9e18d41f6803710d2))) (q (ReplayFast.packedGroup 6 0xc049810b0c6a0b7c1bd84c1014a06740bf83750772003400586b3105204b44e440a582161304001809306f60b7c18783e30c56158431c827d05fe0fb403a8937124624fc4ea80c51d4a11844b08597059225dc00585d908da032c05240cf83b2180c5c940cb8e6e18ac2b086c10f0627e430187cb08ae0de4070815d02a6165a052c7830d820fec049837b0c5615841778ed9086a166c37d8dcb13760684307409982ca27cc00e84fc80771ad44dd8e6280732fec30d8cc3000d00a6189855f1a423f1c36186790a021e6a00cc63700d9000e001811700061e3c085830f00ea264c151800310c61ee4304801105be00641fd84c1077200a402a802500720dec1df803b06ea155423680991ee20d1c4028e870926270c2798439123a08140fe814d019500ee431825480731ee4008886300aa042c3a185490baa368c358866f06ea1a742aa86170132270c41640198052015408582031b1e3a1c1de85550c7209841ba400380061bfc1f1810b05460c3c31a84c1024218e4012831300320dd401d83fb04062a143b7800d0ee21b1c3db817f0eca221404880d51e4e3c1c85a837b13ea08a401c859d0bb2027417788e11ac900e606282971a2a0fa401c403b804a0f8c08582a3061e18d426081210c72000c00c83750ae6293c00683b90c122d8c7bb89271392272c4e181fd1246275448689a31256118408082ef219605e432885551fda28743ef87ad07aa0ad200cc3130abe1704340823f0a26235400c858b0cea3e941c240038c6a0f8c08582a3061e1304090800300760dd416f86ab0c7200942b9817f0ca215540678161014a0fec1018a85132a41a43bd818b0c42077437c863b1152275c4ee890d1a5e240c4448d1515220c0c06c87210fad02961ba802507c6042c151830f0982048431c800302fe155432882df0d56092416980a482c318e431a810b0c2e42d441582a50f120a244e489c30f4a1ec43d9876912062fcc49584bf0606223c42340a584920dd401283e302160a8c18784c1024218e4001817f0aaa194418982df0d560294177817d02c20dec236899719da348c1638861058905f65b1817313920fa44c482b902fa1b6a0b0c54902fe0c4c3b781b301120fe424c82b90b3a111c22884e11d5e05ac0b080c283671d0c2a4876f0f76179c3fb82f904a1029601283e302160a8c18784c1024218e4001817f05be1aac0c1837b026a1dbc66d8b63014a05bc0f889c8826b0ddc1898025026a0fe408281cf1c5e3b0414b81b90122061e3f0869e826b1eec09a85e70b16061c3b281b31e0e1e2a0c3c6cd030d06ce4428646830715243a1804704120ffc7038a18819f00ec1ba802507c6042c151830f0c6a13040908639000605fc2aa865105be1aac0c683fb04062a14834877b0316185c0c185d90baa033a0c5c82b0dc6272423289c283070a8c187810b004a0f8c31a84c1024218e416f86ab0076000c0c683fb150a1dbc0bf825d019e15247d88f730d4e060c0d9818b11ba1eec29d81ee84bb00940bf825d04de0a5416b87bb0bce15d40b5901c84bb15247d886a7039e1eec2f587f9011614ac69d82fa831b0dd40bf85550c6a194416f810b09820c3c124825d031a0b4e2ec85d518aa0bbc1bd886108da33b41638d23058b1ecc197425d8c2e42d431e82a505f21e2414487a50ff21da43b385410d9a13820c6c24906ea05fc2aa865106260b7c08584c1061e0974177818d06f611b44cb8ced10c20b1c691838f05a60cba0c6c5490e863ec47b986a7030606340d983a70f760fa43f9876f02e5097616282d7026a162c12e85411f12336a16bc31307f204140e78ec10d4206e414b425d8f76162c2f385410d4e1fe434e87f303a2097429583591bf10b162a480af1f6214bc104417f8ac218ac07b400385be042c260830f05460f8c0128573001a0ee40058003014a3ddc4938bad03ce07f4491899313aa0b1416b40f787ae0214079856a80770f8c08582a3061e18d426081210c7200942af85c105d20fec542800d02fe348407b803a85d30f8c08582a3024218e40ce82df0ae60ecc17782e9001a0ee400580a51eee249c1578bad03ce07f44ea84c506550ba62e0855f0a261eec09a8bcf1e22162c67f8529176506762e0855f0c5619841cc8b8b0c16019414e412185fe01d41f6892313aa211c75288450b6a118428f82c90406081447d40cf86ea0dec23685550ca2080c355810b07c60bbc0228ced0aae348c34881210f62261449e8301019e3b1c678819c85c7027c1bd42d7926a36d20f8c98919e21b7436d86f903fa10e42ae82cb1205000e00181f083cf000c0f342b980060d320c2c00303090ac60018626855b000c85e42a9800617fa152c0030bad0a5e0019046851f000c4f8428b80063bba141c003194d0a060018b4e84fb000c1f0427780060f9a127c00307c9088e6da90e513aa3df442641dd8efa13220cbc5610c56182a0c3c0dd0a7502e63198787017104d63dd813482ff000c2e083130a2615643dd858b11ba0fdc14783a501ee292c3968187045613841114179804a158431583d7130605fc0bc806282ff293c39585d50a9232342b0862b07ae260c0ee81670501018e395806307e607743648f270f3105e633085c10c560a0a0a9c1970d1e183a04ecc3d17e615543288a1d023a02743ef82ac81e31ca42a480f08267) (q (ReplayFast.packedGroup 6 0x9c32081cd06ca06f40164091800601a435f805700ee01bc3a0871f062a28b407683131bbe003c4c1858b0e2e378c6f285410486120c2ca8e4b1f7201b4091815b01c21dbc06180f506ae0ea41d7863502160dd44148dc31ed901be0018069062a015c38f8a2d1bbe1afc037837913ce0e7432087a50f82260c01391cf039a20343b7802d0b362dec17e864d018a07dc04889d706a2210c83982808123243419a830e80df1c7c03740778e3e0c5451686bf0bb207643e58e650bba12a417980dd039e3b02037c3150d7e28b476d880d0a3a392a02bc00300d21c7c02b80770cda02440378099136e0e1418d802187f2008204cc06f000601a402b807707f218a2037c00300d2003c02b807701220c3c0378638812319b4043871f0d7e066c2e681cf020e06fc2de8ee703d601340f2813d188a29e40c981870d4101de001871f023e1afc4c1858b0a122604439840f1f4a0d54001871f0d7e01dc3cb84591c9501de001871f07b21fda02bc71f0d7e157c2e0856900ee19b42dc81af021a07a438f86bf1cca015c3f340778e3e047c4c08d1b0e3e047c4c089830b8215a42af86bf016a02ec0aa8f1b0b721a142ca4069801e000c03b810b061e18d416f84c101de1b043c180d306ea19442aa8069066e186c09b86a50f4a270c3b2892b227501a6085830f0c6a0dd42aa86510f061b04260838701260dec236809900d20bbc04f8c55071e258c62683ef18ae24bc4eb90cb143a223c3d28ed080d30fe404483130d82042c26085d9039e041476080e7052e06e404880690f4a01b4152864b0c2e158c270409986ea024c1bd846d0aaa194436087831d360e1c04c87bb0b1642d42f387650a1e05ac25f84db0a560284058809f071e1ecc4b1892f111d034e36087831d36042c5e782bf066e1a944e489590202040c04685cd1fa6034c17741039d361eec2c585e70eca142c14e84db1a15040636087830e6a27e46cb8d210892381428584e11d5d03be16f83e302160ee4006800b0d662d8c4e589c313462fcc08d817b0eae1b9c6da8ff7059a131c2f6877f059617c2057c8e71085011e39a85490bc6054c057804706ee14c445f827300da074409740a58626144c08883f91a4a381204cc6c10f762212046c0890cda144c088829280ef003c001810b07c60c3c31a82df0c720bfc03a83bd1246275413e810107da37b43738961066e3fb449b85b5228e1044150800b06ea03140fb817705da147c36a878302aa0b0430f82751e5501be19b86730215015e3208bb68077157c02b8076801f000c00786bf0e3e0294096803b0112199c0b283130256235404c8f7f011a202403740a5801e042c187863900ea18d405282ef0242040c00180ef0112275417f83e30e3e1afc1f689610b6a1e940fb82310e29040e085830f0c720f8c08185c1104a0cda081c5670a250296001800f061e04840cc810b0c7201d44ea892305fe18d438f86bf022a02940818375066e153410583ed1d4a37b40ab896081df042c31c8075124618d438f854901de185c40482a907da3a943d282ed1c6903be18a8337038218d408580ef064a0bba090c10b061e18e403a89d512460ef417f863507c6000c0078121029a185c31583370552069c1f684611d4a37b44128157a28e147c467414d801e260c001871f0d7e41bc2c580030e3e1afc2a08c7b0cc61c5c6f181630e2a090c27f848302ba165410f8bb68243260c38f86bf222103be2a4810b00ea275449186350bc60fb46f691470c9a070a037c1650cce1c7c35f83d709fe15b42178d971fc21e0c0eb80d480770484096871f130600ec046806f0c5618c44048c63033a06cc2c5408d8e3e05f2037c03b1306068438f86bf0a82198c0ab860f1bbe057c2ca806c8077260c38f86bf0a9201bc0c5803a80df19ec0d6403b8a92260c38f86bf011a012425b8d9700761654036815f00de0534307408d862a260c077858b04762d9c3c18c630f2e0232077d0d30cc603bc11b8130824304b438f86bf020604843338165032205f41eb842d0c621f720c8c1cf02ca199c2a485e30cfe1a7c18d8191101104860818983024206740d041b385ea1fd434b87f6835b26042b641a193061afc38f8a0c833b04b438f86bf0a82198c0be815703171654404417d944215b20abc6bf0c1e182c0af87dc824315242f1867f0241053633184e282431afc33d8120825b1c7c35f86610ace31ec33b812102ca0f5c27e86310f6e1e0c0ab41218e3e1afc1ee87908207377c2b0862b0bb207642cb8e651726039c1d040a58ace173461281030455003e00180a5025a0e1c085830f0c6a0b7c19b812106ea0c4c09583b9001a002c3598b631392272c4e1852313462fcc180811b18da3fec422800f04ea0fa414c83a5075a057c13b412b86261b043c18085035a3a6c46a858b1efe04ac404856d07ad048608584c105be18d4187812d0006167c3308567029a0ee4006800b0d662d8c0bc89cb124627544d18461108a210c3ab83ef024105e660c899f104e1d5c30b875e82a71524103414d8f06021436086610ace183c21686311012137c0ab828906360a343dd412d8c6a029418782df066e040431c41218a2e1972080c10b00ea275449183bd05fe0f8c0d3882507da25842308413188e1ecc0e440d98c2e032e2b3866101e6182c14e84df0b7e04445ab810e814b) (ReplayFast.packedGroup 6 0xa104cc8f0005081e2d78002840b28d40014203942e000a02fc05f000507fe12c800283fb177c00141198232000a0f8c5d3000507be17280028087010c00141eb84b6000a0f4c8c900050796302800283c7228c00141d990be000a0ebc37d0005011e02382a683ab11d4001405180a2000a0e6c0470839072e1bf80028393106c001405380a6000a0e1c49f000506fe12b8002837b1aa400140df81be000a0ddc8650005036e06d80028373159400141b3905e000a0d8cb79000506be5328002835b072c00141a9808e1c2a0d3c3fd000506964d7800283433364001419d8dde000a0cdc43d0005065e25880028327426400141918ec6000a0c6d23f0005062e89a8002831344740014187a24a000a0c1d003000505f6802800282f7011c4504177808e22920b9c047061103ae075800281d303a4001416d8616000a0b1c345000505861a0800282b70d2c0014159861a000a06bc04701ad055e1e8800282ab08740014153842a000a0a6c2170005052610d8002828b0834001414186e2000a09fc3730005031e00185cd01d2171c2af80c708ae40ea09ec0030f061b0474d841b1c7d04d600183191b2e1232050c0030c56158491f402180060dcc1868daf1c8e042401080a081c3000c432825705760f4c07040c18ede03540604121826a000a07bc1210ada03da09ac729008600b41fc83fc826707fc001412f8a8e1a7a096c66105b9018e1eb898300c5048600180850241048e001820d0281048614882870d9e400c3c3820e816b000c18580b4823f157c2e08c208237000c08280db027d040e001830b2352198c26e835d0566040a078c00306161cac030823d224a44748d4904103762f7c021909e816b391c1728daf23522eec1218e0502123074078408f88be000a043c003061603a412b88650bb2023c4f2828b05760ab40f2910d00da02d42b081d10a920d7434f808717750396001830b01060b942b281090b9a46c41a28bcf080a06c42d385b90b7a0394145808d094e0a0c2104005971e0012087c003048e0c2c02885d509f220bc11a820d053e0be4109410d8006091c18580510b82144c4178057068a093c17c8213046a08e42c341078cc60b9a038c00300e217f2081c42d0c1606246fc41018daa21b436b40fd81fa000a01bc037000503f638f8a6501f903fe60c81a881fb15b4048c6bf013100660018561176a285c00c859a80bb000c2af8f9d0b82164c12d863d00b90106310861f0daa0244020401b8006157c3db86c70b821a04417851319b6006c2428d2b04b503c600185651b5e090c5fc80db235903be2b080e7888a000a05bc0030ada083405b408b80061afc6be40878116021c2f540e1800642d40b6806c81bb20243338158819f000c030830b0a921ca42ea80cf009203c43c984b901a642d42c48591135e336440687110fed034e00185d506161524394806f0d96090c4c08eb909321a7c2d88cf880c3000c11e837100c1020600185490e521754646830b0d8e078c016824300de05ac040871d216a336c4d7849a819f000c18a830b0e5207e4074837306922792062d141111502ee0a4861d076a289205ac0030bb203a412b923f0b3a0a2c212845a8163000c360830b0e6a15244fc841b0dee1fdc224821505f60b640878664814317f45fc407b87d6409a01fc0030f061b040ef8765062220342b68215191e478437b40278006152439a86c10f0600fc4fc841b00f61bdc224806d042a037c2b680fd0e3a162c3f48026813f159c36080999ade000a04ac0030ac218ac0cb84df09ae278485b4091860e205203bc003247e01bc2a485d5053e1b3c1088f73201e1f6c147407589ee00d2037c0030baa13e2034c22f00d201943188cda80d3159c2e48513073208ac3dd847b08ee37a408740578006085c10690b504d9011e18e80028083187c31086d5112a23b413f403f8c5a1e3419c40398c9a05e2012cf151b35000e00180250dfe042c18785f906d20dac3d287b70f7e260c1fd848f05de003431a8d1307f241dc31c40258006009402a87b9061e0254431810b05be0ee4006863906d61acc1778e9d06ea155412f89c316c50096001830f01fe00fc1ba82df0c6a0c3c085800306d213041fd8025008e0dec2368041066e153462a8039077200343598b631392270c6268d2f0a462fcc0d2870906020b3c7fb4039866e0dec39b803912c60d4c095823280730f8c0858075007204ac31c4041808203bc2b0862b019d010639b87830d821f2c30186f702d6037410c910c804b0c3c001836907f600fc1ba863507c6042c01282a30ae6015c1bd8041077207cc493899280830b7c01f837500060c3c1b483fb004a015c1bd846d05461aac2ec810b098218d40208639031a05fc2aa865102c2265c09a876f16c605140b989c913260fbc1f88f6f12da23ca020c6ab0bb20fb417f80750082405c4c9864d0cb61964315819702e23c1c26f81d50265015e2ec81530e860ffc3208182807f000c085830f0c6a0da426083a307f60dac07782d105dd009e3c187bb0fed003e43187bf183e16c44274003817e01a40138057001e18d4001810b061e130419b83750d4a04dc4e487a5189a20446f2402d93064442013c00300ae01a438f86bf00ee01bc189809107f2009c1c2834906be392c227803e804f022418a8ddf0e3e1afc1bc89e7047a)))) (q (q (ReplayFast.packedGroup 6 0x5e43078993241607cc845837a805f36d411189d711ea34bc5e480788043000c1ba800502b20b7c1518635010a18ac1dc800b02160504087837b1aa6066c4c94003800a0e1c16f82a30c6a167c00182ef004200bc1fd8041066e0f8c08586ab0a9e186c02f81ed06de2654834807100ce1b9436a86f90fae23044a3833b0cae275c4ea8903183224bc79d81a3015a05ec004833d099501c61f1810b20d21aac1f8889d0fae1dfc4e489cf0dca0e344ac8d2f12060f2c0e380d1030239e4056839702f5017e7a987b113ae2754697892f073e1c0202bc3e302160fc430d854f113a1f5c4e489c303ba256449580d10b0217d473c84148083042c151863505be00bc1fd899520d2008400180050b82157c0d9810b07c6157c1c382df05461aac31a804107720034005805f0c42187c02b86d50cae23b4111405f82160ee4151863505be18040d389c90c9a34bc921405782160f8c310861f0dca1b543eb88ed0caa088a020c55f00bd00be0108003000a0b7c01785c10abe06cc02b8141014a064c77d817d03a642d45e7812e805f0924020802e80cf042c1e581d6808317240ac8141014a3bec038402f82160cdc30d854f05461aac1bd85a3014606c47818d9f0efa1dec4ac81db1392026c0d440218216167c00282df05461aac31a86610ace021401783b9001a002c1f883ef02f2264c4ea84d11b69000e0028635037a17340ac82df004204fc0f781090372072c001804d179e050c2de83e91926058c0e88463030a3bac1dc402f82160b7c3308567010a0ee4006800b003f3fdc0bc89d4800b042c1f182df05461aac31a863907da00141fd9069132a0254177802f06ea007c3288fed20ce41944eb89dd0ef6188469781ab0dca2a443eb401f805e001404a804907f618e40e182a30c6a0b7c03383370ac218ac00f80f30a92175480781b319b63dcc3f78076805f042c1f1809505de0a8c31a82df000a0fec834863903860fb41db86ab00820cdc0f6802f0c363f541549065139e1ec432b806991120f02017c10b05be18e40e1800507f60254020859f05de0dbc1518635132a0fb41db86ab00d2168c032876f0196185c154802f20c90196085924b1519010608583e305de0dbc1518635132a1d2431c83ed076e1aac2e0855f00ca010415490651852063c3d8864d0cae27244e781c719fe1f5c4c48d2f1112077423184110dba092c382404187c6042c1b7899520d20fb41db86ab0c2e188430f85930daa1be421a833b13ae27544ed89dd1312245c4448bef00f607ec1e0855d057a010204ac10b000a0fec31c82a30c6a04fc0198375010e0cdc4ae806782160f8c1ba854d05be1aac31a81ed132a18e40e1874900ce0aa48328c290f62196c4e489cb138610342918195129a0c1c43c8619099a10ec20f406782160f8c16f86ab0c6a07b41ba899520d218943728067008f196c32c87d6806704fc072402f831e1ec40e2865c800b042c16f82a3012a001402383370c72070c0a080b701b20dd4033864d0066168c025834f005e185c754402f828203cc305860f09be482c0178a1101fe09c42c540338a921d0c019861710120aa43c482f9198900ce0a080b702da03cc305860f09be00bc07f80330b1503fe0a081b705c21c9a033c10b07c60dd416f86ab0c6a37b4833906513ae1df43bd8625189a148c36a8ef1060e0c1403340d98282001404a82df0546011c05b8639038618d42cf80690096046406c80ff0c2e20241548789029a0be43d287b10f6609ac0ef865d047222dc0cc840481ff01a4330812d0196183c26f815d19b5036608582df054602540238639038601a431a906720ca1dbc06c404782160cdc31a8639076e1aac255861b0a9e3f541838305055241944e487b10f66195c4ac8fd90c31001604a83370c6a18e416f81bd06ea042c2a6811504920a8c355813306f611b40f68c55021a196c002830502e2011c07f8992800b0a8c35588f9000a3e3a023c3e305461aac0238be902e104366688dec812b0f8c085863903861d2431a83ed076e0b7c15186ab012a04341ba8651202e3fb48339065060a275c4ea877d0c2e05046268917021e102c02041d7838e063a086c1410219025631c81c300b618d416f862b003e0504087401f80ca0dd42b982a306f6007c3268094803f042c1f183ed076e37b4833801f20c9019631585c100c9016e074805300a217640c6910d01c6166402d81d68387042c31a800d001641da0d8c3371b2a0dea0d3c10b0c6a0ee40058d4883171b0c52141618ac2069a075c0eb0386318c0d8407180e2162a06fc0370d7e1c7c3db841913f2185438a40c382b2159c2408fc70d8619e40b380c301be318c0c581fd02c2141413482f6831707541028ca104f101ce3c18072823f157c2e081b3023d05260a48737040e099463180eb0315080e2e081b30076318c08f863d02aa062c704820280e71b0404f8d211c0a142c00e820900e63aba0d3c1a70b35082e03e8f1a83ff39bc3ab41e98ac2026450481d90d92059c13d40f782b203dc36381e9056e33f20b2c1650e52434c2bb845d08f2059a07bc6c70abe28240f44039807236d2032c0650509021604280f71012055c14491f6817305642b080b9010a060c8fb8a9503fd017e0ac8edf00be292c0f541a78c6618dc0c5815500d9020e1fc81a68007020c001407d80fa) (q (ReplayFast.packedGroup 6 0x23c0784005817e0a8c002810b0bb203a400180e1037e06ec04183af030607dc4c1863d01ee167400684350b6500160028003027e07c404340058216000c39580530142016c028818d001a182417e80e30c2e02ac0a74003817e042c16f86350006001400b8009066e002c1ba86510032042c1f1854f03c60fec00f837b06a611b44338c5512c6259c1f883ef02d2001a00fc10b07c6078c36087490ca2186c2a786d30e6a15246cb81c9027a01b43d2816f026e287405783c913aa00d449784ed0be9002e085800500120cdc30d8017070e18d416f801f0772003400586b3015e203c63381f50cae19544e489cb07d20fbc4ac89a303721cec3ac82ef03c205cc0648fd2803f005c03980028033003400580ae80130014001863505be00241dc800b0d66024c1bd80bd0006024c00b80c70abe080a004c0170006001431a82df0d821e0c6aa837b00120dd4328846d00321e94012401986ea1b0444290b503ca0fa41c7401782160f8c00280030c6a0b7c31c8017066e153c30d82a907da070c61490650f4a1ec43d9878303c627244e786570ca21f5c1fd895911ca22241ba803301620bbc1bd836f008a02ec03f839a802f18e4001863505be00641f6896113ae27546978c19122e070c00b83750013000c36087831aaa1704004808d0f75006631c8005000618d416f800b0d821e0c6aa837b07da00640938374803318d400587a50013000c3c1811f02aa156c0718e690d8200ec2c88ee902b50016085863505be00141ba800900320cdc2a680850772003400586b3003e0dec2368c55128a32ec77589931332196c1f78bfb18322f1c126807f013620a41e48022803f042c0018735000a002400c80850772003431a800b05be1acc0ea8135003e00841f483f7108a1b44633810713aa12fc30b817909fe201c2b6815f02a62eda010c18317ba057c059819100d9007e2a487350f2e18b4229818b0412099c6f781308033042c004800506ea000c31a82df0ac2006400f83b9001a1acc010837b128a264c5c789d90071008639a845501d6058200fc0030256002200cc0090c6a05fc005400987c6042c002837500061b4c31a82df0c720edc1f68009066e070c3a480190f4a258446d907713ae275431186251a5e306448b80351d92009c400813a803318e400481c3007e000a004c6350c720fb4002837500060b7c004896113ae27546978c19122e070c00bc10b07c60edc36987490d821e0c6aa837b128a20046148a8d1d920e4c0ba80748013042c1f185610c6a18e41f683b7000a0dd400182df0f4a002c360878303c61d9c3b28d5507f609d426b837b003211b421a80a10c560bbc76c893f127a245c2ab82d5072900160018005010a030c0018005029200a2002c6390386027c001c10b07c618d416f82a30d5600141c3800306ea007c2aa865100420cdc30d81a70e92005c1fd9069132a07b402f800913ae27546268c19125e203c04d8f3b0bea077402c87d7129a067c26584710b51002608583e30c360dd4328855505be31b47f6863b0efe227449989c91386148c4958f3b0bea02b4265800902f5005e08583e300420a8c00183750c6a007c32883370c360b7c5c1837b000a0e1c3558017026e287405783c90796275c4ea877b0e1e3134291892f118a3cec056815102660b6a00bc10b0546000c1ba8635003e194401083370c36069c3a48555000a0e1c16f86ab0f621ecc01782ef10c2105c39d840d118a253400b81ed13aa132c7f68e990efa015a017c10b00060dd431a801f0ca20b7c1518021066e186c5c1802e8043042c1f1800306ea18d400f8651000a0e1c16f82a30d5600841dc800d001636d44ea8c190056013c47a822280430f8c1ba86350ca215541c382a30d561d2401e83fb132a008450e89d713aa276c6978903125e251478583890e022a441bd81cd068603840a580fb07e20bbc0e2889e80430a8c1ba86350ca215543d280410042185c85a81570f120a248fb8bdb028e0fa42fb90011fd9010602090b502ae06fa020c5d901d206342ce816b05220384375403d86ea056431a819700a242d40108a1d13ae34bc6a9837b024601ba010c10b008200ac1ba85550f621ecc010882710560f2c01e402182160f8c310861f0dca0082020c3750ca227244e18c4d17e625fc03782e280430bbc1ba8555004100f608583e305de0dd40ee802190c21f5a00fc10b00060dd4002838705be0a8c355863500420cdc04283b9001a002c00f83fb20d226540f68041034e196c32c803d0fad010608583e30c4a019c38388f5008e088a00fc10b05be18d415180030042001404283b9001a002c1ba83370a9a0564355804105de218462a803d0fae0b0c1f7801f020e3fdc63386d10ada275430b84bf028a306427f882901660ebc0ad403d82160cdc2a68c55001a0ee415186ab126600f403386011392272c4ac89a303fe3432033c10b07c6188c31286e4807b042c00683b905461aac01583c91396270c0f389a317e60a6c3ab8db509d200f200fc10b05860fbc083801e80830b7c0028021010a0034001837505460cdc31a800b20ba00be099837a8043042c1f1800500060dd41c382df05461aac31a857301420bbc01083fb017241a44ca836f0772003400580410c9a36d401789d7055e262406681a68083042c315800b001a0ee42b082df0d56) (ReplayFast.packedGroup 5 0x6c00e801f1392273c4ac88891a0204e417886d4803f042c1f1802b0136247c36a401d866e224c42289d71312256448186e10afe029c0fd817680370054304800d0016004c00383fb05de015431a8005066e0dd42a6886105460fbc00c89c9138626244ac811d0dc234343eb820100cd006608583e307d2001402a86350006002c009837505de0cdc2a68861000e0fec1b78015002e18e400683b9054600ac4148601123e22741d786170a1e1adc5ee876d152a0594122858a802f042c1f1800d07720cdc2a682a30a060fb483b89c91396270c4e787ad12b20aac5f988891a0204e408040158216002c1778013000e0fec1b78375000a000c1518337010a090431c837b0b460edc0228521002a1dbc66d8a8d00ca16cc0b789c90d5e26244ac82631119005600187b70251001e02a80030e56018411e80070282025c02590911012018a009c10b07c6001400181c10b460dec2b3800b05de0154151833700260ee40068609002a0fec1b78045070207b44c68b87117a2f1c4e58125006200ac2484015800606240c3808f02221cfc46a401381ce000a005c10b07c608bc1ba8005066e002c1bd85a30a9a0454151801307720034304822d07023dc40f689870c4a2e1c05380d7139622ac015870e8027000c021813f02da01543db8a4f010a040c026860d002604140e781ad01520d8466d824303be036a005c10b00aa18d400181f90182002608580030e5205b42f1813f008604841a4802d0c72073c08d907708f2255a002c003000a1afc38f8315145a0262002c0bf0016002431a80050006006400b83750036007400f8cf901ea044c00a80890f4a122467e401f8006090c1f483f9071e118c8a2401b801205ac690810b0012000c0b580ed001a0ee415180190c6a002c00b8375003619440ac81d90d9207ac00f8617216a1a543498d49034a06845d5401f82d60a8c2cd90b7086a01ac52d8221170e056c4e583af0561006e0c4879f030d005e00c8003001600240ac801b002d0066085800b0012056431a80050546000c3948061018a15242ea808100920dd425c84bd077219440698617216a16446a481a503423312005c0090016000a00bc55f00ba082c406863d2035002e2b080ef0f5228240f481d90d9218cc31b8167033a01b2004c10b07c618d431c83ed076e001c1fd800505de0a8c00186ff019e0dec004837500161d24077809d04a619441c789c3124203e483284690056187c1e0400b82160f8c15183ed076e0ee400686090a0641dc83380651396273c3d6865b087e0aac03440098546000c067816d0c72006c2af85c1001a1824032843500fa1662003c0030282))) (q (ReplayFast.packedGroup 4 0x1244f54007800a000c000871f001606bc70280908003042c00283370002186c00380130b46351c7814013800e0004005801182160dd400180610e52001419b861b104e27244ac8c4d1a1a10d42a481b504ce204431a400b88fe000a003c10b000a0cdc000861b0546000c37f80110ee2045c527863507f603041bd85a30026002c003401382160f8c15180050ef60cdc000861b05de0dbc0228f030776256c0ee89430785002e09f81b905d602d2003c3751a1a02744aa40018216004c1ba800500160bbc1518337000e0fec00a83b9001a00041bd85a3045a01141c08623131a2e1c5e389cb093a00ac03389508003042c1f180150772002c1778013000e0fec1b780550c6a001419b83750a9a2184151801b0886000400b89c91386273c4ac8bf31112340442282f10b19005e085800500aa18d4001800b00260dd417783370a9a218400383fb06de005400b86390a921ca400d843504ce11f446a8479001a20a430083af0c2e2f743b682268003002c00980070a92000c394801b086a099c23182a3000a0cdc21d80150c1200341dc83750a9a0154177863507de00644e489cb1386313448189a3023a16842d28841000207843ac401b82160f8c00280550c6a002c009837505de0cdc2a68861000e0fec1b78015002e182400683b90546) (q (ReplayFast.packedGroup 2 0x1c7c04586bf000a0cdc31a800706ea1534004861b0ca2419431c800b035e2ffc4238a1d07d21e9406f8fb91bca3cc4231822480170024003800b001a0042004c0050012000407e800280170004001878303c60352004c00100061c7c04586bf1b2e01b431a8005006e037c016867b001a037400484291b1a) (ReplayFast.packedGroup 0 0xc00086bf0e3e003c08580010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h58 h59 h61 h64 h91 h112 h120 h122 h123 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2927 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z858,Z3916,Z858,Z858⟩,(R u91 Z1578 91),Z2306⟩,⟨⟨(R u71 Z308 71),Z3331,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z3998,Z1032,Z1032⟩,Z1783,Z2434⟩,⟨⟨(R u91 Z503 91),Z3553,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u57 Z1225 57),Z4108,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1944 70),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z656,Z3763,Z656,Z656⟩,Z1417,(R Z2142 u58 58),(R Z2779 u56 56)⟩⟩,⟨⟨⟨Z35,(R Z3104 u122 122),Z35,Z35⟩,⟨Z894,Z3936,Z894,Z894⟩,(R u65 Z1670 65),Z2339⟩,⟨⟨Z368,Z3388,Z368,Z368⟩,⟨(R u6 Z1069 6),Z4020,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1827,(R u112 Z2484 112)⟩,⟨⟨(R Z551 u44 44),Z3614,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1271,(R Z4129 u60 60),Z1271,Z1271⟩,(R u71 Z1988 71),Z2675⟩,⟨⟨(R u7 Z700 7),Z3805,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1466,(R (R Z2191 u44 44) u59 59),Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3231,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3957,Z937,Z937⟩,Z1707,(R u112 Z2368 112)⟩,⟨⟨(R u65 Z412 65),Z3441,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1105,Z4041,Z1105,Z1105⟩,Z1860,(R u121 Z2519 121)⟩,⟨⟨Z577,Z3654,Z577,Z577⟩,⟨Z1307,Z4156,Z1307,Z1307⟩,(R u120 (R u112 Z2045 112) 120),(R u120 Z2691 120)⟩,⟨⟨Z735,Z3868,Z735,Z735⟩,Z1491,(R u112 Z2250 112),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u112 Z3296 112),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z988,Z3978,Z988,Z988⟩,Z1745,(R u112 Z2409 112)⟩,⟨⟨Z454,Z3508,Z454,Z454⟩,⟨(R u71 Z1150 71),Z4062,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1900 u69 69),(R Z2566 u58 58)⟩,⟨⟨Z618,Z3716,Z618,Z618⟩,(R (R u91 Z1372 91) u123 123),(R u121 Z2096 121),Z2742⟩,⟨⟨(R u1 Z809 1),Z3896,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1529 u96 96),(R u112 Z2266 112),(R u120 Z2893 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2943 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z3920,Z868,Z868⟩,(R u32 Z1590 32),Z2317⟩,⟨⟨(R u71 Z312 71),Z3339,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z4004,Z1039,Z1039⟩,Z1794,(R u112 Z2465 112)⟩,⟨⟨(R u91 Z510 91),Z3563,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R Z1237 u27 27),Z4113,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u70 Z1950 70),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3778,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1430,Z2148,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3941,Z898,Z898⟩,(R u65 Z1679 65),(R Z2353 u48 48)⟩,⟨⟨(R u1 Z377 1),Z3415,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),Z4025,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1833,Z2488⟩,⟨⟨Z556,Z3619,Z556,Z556⟩,⟨Z1277,Z4134,Z1277,Z1277⟩,(R u71 Z1997 71),(R u120 Z2679 120)⟩,⟨⟨(R u7 Z706 7),Z3823,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1478 u125 125),(R Z2196 u59 59),Z2818⟩⟩,⟨⟨⟨Z188,(R (R Z3236 u59 59) u64 64),Z188,Z188⟩,⟨Z951,Z3961,Z951,Z951⟩,Z1722,Z2374⟩,⟨⟨Z425,Z3458,Z425,Z425⟩,⟨(R u7 Z1120 7),Z4046,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1874 u5 5),(R u121 Z2528 121)⟩,⟨⟨Z590,Z3663,Z590,Z590⟩,⟨(R Z1319 u122 122),Z4161,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u120 (R u112 Z2054 112) 120),Z2700⟩,⟨⟨(R Z761 u48 48),Z3876,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1496 32),(R u112 Z2254 112),Z2844⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 (R u112 Z3304 112) 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z3982,Z995,Z995⟩,Z1751,(R u112 Z2413 112)⟩,⟨⟨Z463,Z3514,Z463,Z463⟩,⟨(R u71 Z1156 71),Z4081,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1912 6),Z2571⟩,⟨⟨(R Z627 u69 69),Z3722,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1386 32),(R u121 Z2104 121),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z826 65),Z3900,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1534,Z2273,(R u120 Z2900 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3096,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z3926,Z876,Z876⟩,(R (R u32 Z1609 32) u64 64),(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3375,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,(R Z4010 u60 60),Z1048,Z1048⟩,Z1798,(R u112 Z2469 112)⟩,⟨⟨(R u91 Z519 91),Z3569,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u121 Z1252 121),Z4118,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1965 7),Z2632⟩,⟨⟨(R u70 Z676 70),Z3784,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1450 u61 61),Z2161,Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3204,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z924 u27 27),Z3945,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u65 Z1685 65),(R u112 Z2359 112)⟩,⟨⟨(R u65 Z396 65),Z3425,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z4030,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1842,(R u57 Z2497 57)⟩,⟨⟨Z562,Z3625,Z562,Z562⟩,⟨(R Z1291 u58 58),Z4139,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2003 71),Z2683⟩,⟨⟨(R u71 Z720 71),Z3835,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1482 32),Z2203,Z2823⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3259 u123 123) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,Z3967,Z972,Z972⟩,Z1730,Z2394⟩,⟨⟨Z434,Z3472,Z434,Z434⟩,⟨(R u7 Z1129 7),Z4052,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1881,Z2537⟩,⟨⟨(R Z601 u5 5),Z3690,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1350 91),(R u57 Z2072 57),Z2706⟩,⟨⟨(R u112 Z778 112),Z3880,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1512,Z2258,Z2850⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3319,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z3988,Z1002,Z1002⟩,Z1760,(R u112 Z2418 112)⟩,⟨⟨Z472,Z3521,Z472,Z472⟩,⟨(R u32 Z1174 32),(R Z4087 u60 60),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1921 6),Z2583⟩,⟨⟨(R u6 Z638 6),Z3737,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1403 91),Z2112,Z2758⟩,⟨⟨(R u65 Z834 65),Z3904,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1544 32),Z2287,(R u120 Z2904 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3100 u122 122) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z3930,Z884,Z884⟩,(R (R u32 Z1613 32) u64 64),Z2334⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3382,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z4014,Z1057,Z1057⟩,(R (R Z1823 u44 44) u52 52),(R u112 Z2477 112)⟩,⟨⟨Z529,Z3593,Z529,Z529⟩,⟨(R u121 Z1260 121),Z4123,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1974 7),(R Z2644 u123 123)⟩,⟨⟨Z686,Z3791,Z686,Z686⟩,(R Z1454 u61 61),(R Z2167 u122 122),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3208 u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z929 91),Z3951,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1696,Z2363⟩,⟨⟨(R u65 Z405 65),Z3434,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1099 70),Z4036,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1849,(R u57 Z2505 57)⟩,⟨⟨Z570,Z3641,Z570,Z570⟩,⟨(R Z1295 u58 58),Z4151,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R (R Z2035 u48 48) u56 56),Z2687⟩,⟨⟨(R u71 Z727 71),Z3841,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,(R Z2219 u123 123),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3291,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z978,(R Z3973 u60 60),Z978,Z978⟩,Z1741,Z2399⟩,⟨⟨Z443,Z3498,Z443,Z443⟩,⟨(R u71 Z1142 71),Z4057,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1889,Z2560⟩,⟨⟨Z610,Z3710,Z610,Z610⟩,(R u91 Z1360 91),(R u57 Z2080 57),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3884,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,(R u112 Z2262 112),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3323,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z3994,Z1019,Z1019⟩,Z1775,Z2422⟩,⟨⟨Z481,Z3543,Z481,Z481⟩,⟨(R u120 Z1202 120),Z4103,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1935 70),(R Z2591 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3749,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1410 91),Z2135,Z2762⟩,⟨⟨Z847,Z3908,Z847,Z847⟩,(R u91 Z1572 91),(R Z2300 u61 61),(R u120 Z2909 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2928 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z860,Z3917,Z860,Z860⟩,(R u91 Z1579 91),Z2309⟩,⟨⟨(R u71 Z309 71),Z3333,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z4001,Z1034,Z1034⟩,Z1784,(R u112 Z2462 112)⟩,⟨⟨Z504,Z3555,Z504,Z504⟩,⟨(R u57 Z1226 57),(R Z4110 u60 60),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1946 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3774,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,(R (R Z2143 u44 44) u58 58),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3158,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z895,Z3937,Z895,Z895⟩,(R u65 Z1673 65),Z2346⟩,⟨⟨(R u1 Z370 1),Z3390,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z4021,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1828,(R u112 Z2485 112)⟩,⟨⟨(R Z552 u44 44),Z3615,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1272,Z4130,Z1272,Z1272⟩,(R u71 Z1991 71),Z2676⟩,⟨⟨(R u7 Z701 7),Z3806,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,(R (R Z2193 u44 44) u59 59),Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z939 91),Z3958,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1710,(R u112 Z2369 112)⟩,⟨⟨Z417,Z3443,Z417,Z417⟩,⟨Z1110,Z4042,Z1110,Z1110⟩,Z1863,(R u121 Z2522 121)⟩,⟨⟨Z578,Z3656,Z578,Z578⟩,⟨Z1312,Z4157,Z1312,Z1312⟩,(R u112 Z2048 112),(R u120 Z2692 120)⟩,⟨⟨Z739,Z3873,Z739,Z739⟩,(R u32 Z1492 32),Z2251,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 (R u112 Z3298 112) 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z990,Z3979,Z990,Z990⟩,Z1746,(R u112 Z2410 112)⟩,⟨⟨Z457,Z3509,Z457,Z457⟩,⟨(R u71 Z1152 71),Z4078,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1901 u69 69),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z619,Z3718,Z619,Z619⟩,(R (R u91 Z1373 91) u123 123),(R u121 Z2098 121),Z2745⟩,⟨⟨(R u1 Z811 1),Z3897,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1530 u96 96),(R u112 Z2267 112),(R u120 Z2896 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z2944 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z3921,Z872,Z872⟩,(R u32 Z1595 32),(R Z2323 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3341,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z4005,Z1041,Z1041⟩,Z1795,(R u112 Z2466 112)⟩,⟨⟨(R u91 Z512 91),Z3564,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4114,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u70 Z1951 70),Z2624⟩,⟨⟨(R u70 Z670 70),Z3780,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1431,Z2154,Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,Z3942,Z902,Z902⟩,(R u65 Z1681 65),(R u112 Z2356 112)⟩,⟨⟨(R u1 Z382 1),Z3417,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1079,Z4026,Z1079,Z1079⟩,Z1836,(R u57 Z2490 57)⟩,⟨⟨Z557,Z3620,Z557,Z557⟩,⟨Z1280,Z4135,Z1280,Z1280⟩,(R u71 Z1999 71),(R u120 Z2680 120)⟩,⟨⟨Z709,Z3824,Z709,Z709⟩,(R Z1479 u125 125),Z2197,Z2819⟩⟩,⟨⟨⟨Z189,(R (R Z3237 u59 59) u61 61),Z189,Z189⟩,⟨Z952,Z3962,Z952,Z952⟩,Z1724,Z2380⟩,⟨⟨Z427,Z3465,Z427,Z427⟩,⟨(R u7 Z1122 7),Z4047,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1875 u5 5),(R u121 Z2529 121)⟩,⟨⟨Z593,Z3668,Z593,Z593⟩,⟨(R Z1320 u122 122),(R Z4165 u60 60),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2064,Z2701⟩,⟨⟨Z766,Z3877,Z766,Z766⟩,(R u32 Z1497 32),(R u112 Z2255 112),Z2845⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 (R u112 Z3307 112) 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z3983,Z998,Z998⟩,Z1752,(R u112 Z2414 112)⟩,⟨⟨Z466,Z3515,Z466,Z466⟩,⟨Z1158,Z4083,Z1158,Z1158⟩,(R u6 Z1914 6),Z2573⟩,⟨⟨(R Z628 u69 69),Z3724,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1387 32),(R u121 Z2106 121),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z828 65),Z3901,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1537 32),Z2276,(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3097,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z3927,Z878,Z878⟩,(R (R u32 Z1610 32) u64 64),(R Z2327 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3376,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z4011,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1799,(R u112 Z2472 112)⟩,⟨⟨Z522,Z3570,Z522,Z522⟩,⟨(R u121 (R u91 Z1255 91) 121),(R Z4120 u60 60),(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u7 Z1967 7),Z2639⟩,⟨⟨(R u70 Z677 70),Z3786,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1451 u61 61),(R Z2164 u122 122),Z2788⟩⟩,⟨⟨⟨Z88,(R (R Z3205 u122 122) u125 125),Z88,Z88⟩,⟨Z925,Z3946,Z925,Z925⟩,Z1687,Z2360⟩,⟨⟨(R u65 Z399 65),Z3427,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z4031,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1846,(R u57 Z2499 57)⟩,⟨⟨Z564,Z3627,Z564,Z564⟩,⟨(R Z1292 u58 58),Z4147,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2004 71),(R u120 Z2684 120)⟩,⟨⟨(R u71 Z721 71),Z3837,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1483 32),Z2209,Z2824⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3260 u123 123) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z975 u52 52),Z3968,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1731,Z2395⟩,⟨⟨Z437,Z3488,Z437,Z437⟩,⟨(R u7 Z1130 7),Z4053,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1883,Z2541⟩,⟨⟨(R Z602 u5 5),Z3696,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1351 91),(R u57 Z2074 57),Z2707⟩,⟨⟨(R Z786 u96 96),Z3881,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1513,Z2259,Z2858⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3320,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z3991,Z1003,Z1003⟩,Z1763,Z2419⟩,⟨⟨Z473,Z3522,Z473,Z473⟩,⟨(R Z1186 u56 56),Z4088,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u6 Z1923 6),Z2586⟩,⟨⟨(R u6 Z641 6),Z3739,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1404 91),Z2117,Z2759⟩,⟨⟨(R u65 Z837 65),Z3905,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1549,Z2291,(R u120 Z2906 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3101 u122 122) u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z886,(R Z3933 u60 60),Z886,Z886⟩,Z1640,Z2335⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3384,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z4015,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1824 u44 44) u52 52),(R u112 Z2478 112)⟩,⟨⟨Z532,Z3595,Z532,Z532⟩,⟨(R u121 Z1261 121),Z4125,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1976 7),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z694 7),Z3792,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1457,(R Z2168 u122 122),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3952,Z931,Z931⟩,Z1701,Z2365⟩,⟨⟨(R u65 Z408 65),Z3436,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1100 70),Z4037,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1850,(R u57 Z2506 57)⟩,⟨⟨Z574,Z3645,Z574,Z574⟩,⟨Z1296,Z4152,Z1296,Z1296⟩,Z2038,Z2688⟩,⟨⟨(R u71 Z729 71),Z3854,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,(R Z2220 u123 123),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z3292 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,(R Z3974 u60 60),Z981,Z981⟩,Z1742,Z2401⟩,⟨⟨Z450,Z3500,Z450,Z450⟩,⟨(R u71 Z1144 71),Z4058,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1890,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z612,Z3712,Z612,Z612⟩,(R u91 Z1365 91),(R u57 Z2081 57),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z800 1),Z3885,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1525,Z2263,(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3324,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z3995,Z1022,Z1022⟩,Z1777,Z2424⟩,⟨⟨Z487,Z3545,Z487,Z487⟩,⟨(R Z1210 u96 96),Z4104,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1938 70),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3754,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1411 91),(R (R Z2138 u44 44) u58 58),Z2770⟩,⟨⟨Z849,Z3911,Z849,Z849⟩,(R u91 Z1573 91),(R Z2301 u61 61),(R u120 Z2910 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z3918,Z863,Z863⟩,(R Z1584 u96 96),Z2311⟩,⟨⟨(R u71 Z310 71),Z3335,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z4002,Z1035,Z1035⟩,Z1786,(R u112 Z2463 112)⟩,⟨⟨(R u91 Z506 91),Z3557,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u57 Z1234 57),Z4111,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1947 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3775,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1427 u96 96),Z2145,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3178,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z3938,Z896,Z896⟩,(R u65 Z1675 65),Z2348⟩,⟨⟨(R u1 Z373 1),Z3408,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4022,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1831,(R u112 Z2486 112)⟩,⟨⟨(R Z553 u44 44),Z3616,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1274,Z4131,Z1274,Z1274⟩,(R u71 Z1993 71),Z2677⟩,⟨⟨(R u7 Z703 7),Z3816,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1476 u125 125),(R (R Z2194 u44 44) u59 59),Z2806⟩⟩,⟨⟨⟨Z161,(R (R (R Z3233 u59 59) u61 61) u64 64),Z161,Z161⟩,⟨(R u91 Z942 91),Z3959,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1716,(R u112 Z2371 112)⟩,⟨⟨Z421,Z3446,Z421,Z421⟩,⟨(R u7 Z1116 7),Z4043,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1866,(R u121 Z2523 121)⟩,⟨⟨Z579,Z3658,Z579,Z579⟩,⟨(R Z1317 u122 122),(R Z4159 u60 60),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u120 Z2049 120),Z2693⟩,⟨⟨(R u32 Z745 32),Z3874,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1493 32),Z2252,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z3301 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z992,Z3980,Z992,Z992⟩,Z1748,(R u112 Z2411 112)⟩,⟨⟨Z459,Z3510,Z459,Z459⟩,⟨(R u71 Z1153 71),Z4079,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1902 u69 69),Z2568⟩,⟨⟨Z622,Z3719,Z622,Z622⟩,(R (R u91 Z1374 91) u123 123),(R u121 Z2100 121),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z821 65),Z3898,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1531 u96 96),(R u112 Z2268 112),(R u120 Z2897 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z3922,Z873,Z873⟩,(R u32 Z1601 32),Z2324⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3372,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z4006,Z1043,Z1043⟩,Z1796,(R u112 Z2467 112)⟩,⟨⟨Z513,Z3566,Z513,Z513⟩,⟨(R u121 Z1249 121),Z4116,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1952,Z2627⟩,⟨⟨(R u70 Z673 70),Z3782,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1436,Z2156,Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3183 u58 58) u61 61),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z3943,Z905,Z905⟩,(R u65 Z1682 65),(R u112 Z2357 112)⟩,⟨⟨(R u1 Z385 1),Z3422,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1086 70),Z4027,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1837,(R u57 Z2493 57)⟩,⟨⟨Z560,Z3621,Z560,Z560⟩,⟨Z1283,(R Z4137 u60 60),Z1283,Z1283⟩,(R u71 Z2000 71),Z2681⟩,⟨⟨(R u71 Z714 71),Z3830,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1480 u125 125),Z2198,Z2820⟩⟩,⟨⟨⟨Z190,Z3247,Z190,Z190⟩,⟨Z953,Z3965,Z953,Z953⟩,Z1725,Z2382⟩,⟨⟨Z431,Z3467,Z431,Z431⟩,⟨(R u7 Z1124 7),Z4049,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1876 u5 5),(R u121 Z2531 121)⟩,⟨⟨Z596,Z3670,Z596,Z596⟩,⟨(R Z1321 u122 122),(R Z4166 u60 60),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2067 57),Z2703⟩,⟨⟨(R u112 Z769 112),Z3878,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1499,(R u112 Z2256 112),Z2847⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3317,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z3984,Z999,Z999⟩,Z1754,(R u112 Z2415 112)⟩,⟨⟨Z468,Z3517,Z468,Z468⟩,⟨Z1163,Z4084,Z1163,Z1163⟩,(R u6 Z1915 6),Z2577⟩,⟨⟨(R Z630 u69 69),Z3733,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1389,(R u121 Z2107 121),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z830 65),Z3902,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1538 32),Z2278,(R u120 Z2902 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3098,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z880,Z3928,Z880,Z880⟩,(R (R u32 Z1611 32) u64 64),(R Z2328 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3378,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z4012,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1820 u44 44) u52 52),(R u112 Z2473 112)⟩,⟨⟨Z527,Z3589,Z527,Z527⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4121,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u7 Z1971 7),(R Z2641 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3787,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1452 u61 61),Z2165,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z926 91),Z3947,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1693,Z2361⟩,⟨⟨(R u65 Z402 65),Z3432,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1095 70),Z4032,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1847,(R u57 Z2502 57)⟩,⟨⟨Z565,Z3629,Z565,Z565⟩,⟨(R Z1293 u58 58),Z4148,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2005,(R u120 Z2685 120)⟩,⟨⟨(R u71 Z723 71),Z3839,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1484 32),Z2214,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3261 u125 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z976 u52 52),Z3969,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1733,Z2396⟩,⟨⟨Z440,Z3491,Z440,Z440⟩,⟨Z1132,Z4054,Z1132,Z1132⟩,Z1884,Z2547⟩,⟨⟨Z607,Z3707,Z607,Z607⟩,(R u91 Z1353 91),(R u57 Z2076 57),Z2710⟩,⟨⟨Z792,Z3882,Z792,Z792⟩,Z1514,(R u112 Z2260 112),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3321,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z3992,Z1004,Z1004⟩,Z1768,Z2420⟩,⟨⟨Z474,Z3524,Z474,Z474⟩,⟨(R u120 Z1193 120),Z4089,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u6 Z1924 6),(R Z2588 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3741,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1405 91),Z2124,Z2760⟩,⟨⟨Z840,Z3906,Z840,Z840⟩,Z1550,(R Z2297 u61 61),(R u120 Z2907 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3102 u122 122) u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z889,(R Z3934 u60 60),Z889,Z889⟩,(R u1 Z1647 1),Z2336⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3385,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1065 6),Z4016,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1825 u44 44) u52 52),(R u112 Z2482 112)⟩,⟨⟨Z533,Z3596,Z533,Z533⟩,⟨Z1269,Z4126,Z1269,Z1269⟩,(R u7 Z1977 7),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z695 7),Z3801,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1460,(R Z2169 u122 122),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3210 u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z933 91),Z3955,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1704,(R u112 Z2366 112)⟩,⟨⟨(R u65 Z409 65),Z3437,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1102 70),Z4038,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1851,Z2511⟩,⟨⟨Z575,Z3652,Z575,Z575⟩,⟨Z1301,Z4153,Z1301,Z1301⟩,(R u112 Z2042 112),Z2689⟩,⟨⟨(R u71 Z730 71),Z3861,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,(R Z2221 u123 123),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u112 Z3293 112),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z984,Z3976,Z984,Z984⟩,Z1743,(R Z2404 u48 48)⟩,⟨⟨Z451,Z3501,Z451,Z451⟩,⟨(R u71 Z1146 71),(R Z4060 u60 60),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1892,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z613,Z3713,Z613,Z613⟩,(R (R u91 Z1370 91) u123 123),(R u57 Z2083 57),Z2727⟩,⟨⟨(R u1 Z804 1),Z3886,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1526,Z2264,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3327,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z3996,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1778,Z2425⟩,⟨⟨(R Z495 u27 27),Z3546,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1216,Z4106,Z1216,Z1216⟩,(R u70 Z1940 70),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3756,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1415,(R (R Z2140 u44 44) u58 58),Z2771⟩,⟨⟨Z854,Z3912,Z854,Z854⟩,Z1575,(R Z2302 u61 61),(R u120 Z2911 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2942 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,Z3919,Z866,Z866⟩,(R u32 Z1588 32),Z2315⟩,⟨⟨(R u71 Z311 71),Z3337,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z4003,Z1037,Z1037⟩,Z1789,(R u112 Z2464 112)⟩,⟨⟨Z507,Z3559,Z507,Z507⟩,⟨(R u57 Z1235 57),Z4112,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1949 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3776,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,Z2147,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z897,Z3940,Z897,Z897⟩,(R u65 Z1676 65),(R Z2351 u48 48)⟩,⟨⟨(R u1 Z376 1),Z3412,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z4023,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1832,(R u112 Z2487 112)⟩,⟨⟨Z554,Z3617,Z554,Z554⟩,⟨Z1275,Z4133,Z1275,Z1275⟩,(R u71 Z1994 71),(R u120 Z2678 120)⟩,⟨⟨(R u7 Z704 7),Z3817,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1477 u125 125),(R (R Z2195 u44 44) u59 59),Z2817⟩⟩,⟨⟨⟨Z187,(R (R (R Z3234 u59 59) u61 61) u64 64),Z187,Z187⟩,⟨Z947,Z3960,Z947,Z947⟩,Z1721,Z2372⟩,⟨⟨Z424,Z3456,Z424,Z424⟩,⟨(R u7 Z1118 7),(R Z4045 u60 60),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1869,(R u121 Z2525 121)⟩,⟨⟨Z580,Z3661,Z580,Z580⟩,⟨(R Z1318 u122 122),Z4160,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u120 (R u112 Z2051 112) 120),Z2697⟩,⟨⟨(R u32 Z751 32),Z3875,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1494 32),Z2253,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u112 Z3302 112),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z994,Z3981,Z994,Z994⟩,Z1749,(R u112 Z2412 112)⟩,⟨⟨Z460,Z3512,Z460,Z460⟩,⟨(R u71 Z1155 71),Z4080,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1903 u69 69),Z2570⟩,⟨⟨Z625,Z3721,Z625,Z625⟩,Z1375,(R u121 Z2102 121),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z824 65),Z3899,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1533 u96 96),Z2269,(R u120 Z2899 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3095,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z3925,Z875,Z875⟩,(R u32 Z1608 32),(R Z2325 u125 125)⟩,⟨⟨Z315,Z3373,Z315,Z315⟩,⟨Z1045,(R Z4009 u60 60),Z1045,Z1045⟩,Z1797,(R u112 Z2468 112)⟩,⟨⟨(R u91 Z516 91),Z3568,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u121 Z1251 121),Z4117,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1958,Z2630⟩,⟨⟨(R u70 Z674 70),Z3783,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1445,Z2158,Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3200,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z919 u27 27),Z3944,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u65 Z1684 65),(R u112 Z2358 112)⟩,⟨⟨Z391,Z3424,Z391,Z391⟩,⟨(R u70 Z1089 70),(R Z4029 u60 60),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1839,(R u57 Z2496 57)⟩,⟨⟨Z561,Z3623,Z561,Z561⟩,⟨Z1290,Z4138,Z1290,Z1290⟩,(R u71 Z2002 71),Z2682⟩,⟨⟨(R u71 Z717 71),Z3833,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,Z2201,Z2821⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3258 u123 123) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z954,Z3966,Z954,Z954⟩,Z1727,Z2393⟩,⟨⟨Z433,Z3469,Z433,Z433⟩,⟨(R u7 Z1127 7),Z4051,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1880,(R u121 Z2532 121)⟩,⟨⟨Z599,Z3689,Z599,Z599⟩,⟨(R u91 Z1349 91),Z4167,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u57 Z2070 57),Z2704⟩,⟨⟨(R u112 Z772 112),Z3879,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1500,Z2257,Z2849⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3318,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z3987,Z1001,Z1001⟩,Z1758,(R u112 Z2416 112)⟩,⟨⟨Z469,Z3519,Z469,Z469⟩,⟨(R u32 Z1168 32),Z4085,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1918 6),Z2579⟩,⟨⟨Z633,Z3735,Z633,Z633⟩,(R u32 Z1392 32),(R u121 Z2109 121),Z2753⟩,⟨⟨(R u65 Z832 65),Z3903,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1543 32),Z2283,(R u120 Z2903 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3099 u122 122) u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z3929,Z882,Z882⟩,(R (R u32 Z1612 32) u64 64),Z2329⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3380,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1055 u69 69),Z4013,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1822 u52 52),(R u112 Z2475 112)⟩,⟨⟨Z528,Z3591,Z528,Z528⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4122,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1973 7),(R Z2642 u123 123)⟩,⟨⟨Z682,Z3789,Z682,Z682⟩,(R Z1453 u61 61),(R Z2166 u122 122),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z3948,Z928,Z928⟩,Z1695,Z2362⟩,⟨⟨(R u65 Z403 65),Z3433,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1097 70),Z4034,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1848,(R u57 Z2503 57)⟩,⟨⟨Z569,Z3633,Z569,Z569⟩,⟨(R Z1294 u58 58),(R Z4150 u60 60),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2011,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z726 71),Z3840,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1485 32),(R Z2217 u123 123),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3263 u123 123) u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z977 u52 52),Z3970,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1736,Z2398⟩,⟨⟨Z442,Z3495,Z442,Z442⟩,⟨(R u71 Z1139 71),Z4056,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1886,Z2548⟩,⟨⟨Z609,Z3708,Z609,Z609⟩,(R u91 Z1354 91),(R u57 Z2078 57),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3883,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,(R u112 Z2261 112),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3322,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z3993,Z1013,Z1013⟩,Z1774,Z2421⟩,⟨⟨Z478,Z3531,Z478,Z478⟩,⟨(R u120 Z1196 120),Z4102,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u6 Z1925 6),(R Z2589 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3746,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1409 91),Z2126,Z2761⟩,⟨⟨Z845,Z3907,Z845,Z845⟩,(R u91 Z1571 91),(R Z2299 u61 61),(R u120 Z2908 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3103 u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z3935,Z892,Z892⟩,Z1661,Z2337⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3386,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1067 6),Z4018,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1826,(R u112 Z2483 112)⟩,⟨⟨Z548,Z3613,Z548,Z548⟩,⟨Z1270,Z4127,Z1270,Z1270⟩,(R u7 Z1978 7),(R u120 Z2674 120)⟩,⟨⟨(R u7 Z697 7),Z3803,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1462,Z2170,Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3211,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z935 91),Z3956,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1705,(R u112 Z2367 112)⟩,⟨⟨(R u65 Z411 65),Z3439,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1103 70),Z4039,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1852,(R u121 Z2516 121)⟩,⟨⟨Z576,Z3653,Z576,Z576⟩,⟨Z1306,(R Z4155 u60 60),Z1306,Z1306⟩,(R u120 Z2043 120),(R u120 Z2690 120)⟩,⟨⟨(R u71 Z732 71),Z3866,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1490,(R Z2222 u123 123),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z3295 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z986,Z3977,Z986,Z986⟩,Z1744,(R Z2406 u48 48)⟩,⟨⟨Z453,Z3503,Z453,Z453⟩,⟨(R u71 Z1148 71),Z4061,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1895,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z616,Z3715,Z616,Z616⟩,(R (R u91 Z1371 91) u123 123),(R u121 Z2093 121),Z2736⟩,⟨⟨(R u1 Z806 1),Z3895,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1528 u96 96),Z2265,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3328,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z3997,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1780,Z2427⟩,⟨⟨(R Z500 u27 27),Z3550,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u57 Z1223 57),Z4107,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1941 70),Z2594⟩,⟨⟨(R u6 Z653 6),Z3757,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1416,(R (R Z2141 u44 44) u58 58),(R Z2776 u56 56)⟩,⟨⟨Z856,Z3915,Z856,Z856⟩,Z1576,Z2304,(R u57 Z2926 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
