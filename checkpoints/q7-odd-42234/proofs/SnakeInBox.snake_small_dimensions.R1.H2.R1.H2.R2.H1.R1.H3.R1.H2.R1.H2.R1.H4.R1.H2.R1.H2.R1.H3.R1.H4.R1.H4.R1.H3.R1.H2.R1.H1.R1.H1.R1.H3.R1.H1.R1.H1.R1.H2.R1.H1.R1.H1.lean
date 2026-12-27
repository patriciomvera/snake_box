import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2476860 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 208915598770236) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 15435874309) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810925) (lf 52232909905995)) (node (node (lf 1433745) (lf 3277077) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 14228267092) (lf 58827831894059) (lf 58827831894059)) (lf 35738356228145) (lf 1144036915530088654)) (node (node (lf 118208171532435) (lf 3522881) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695672361) (lf 102266795671606) (lf 62125695672361) (lf 62125695672361)) (lf 44535120453701) (lf 57731273498665)) (node (node (lf 2214846491) (lf 3375473) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023607) (lf 126458467762266) (lf 66524816023607) (lf 66524816023607)) (lf 16040845519) (lf 110016382146554406048989228))) (node (node (node (lf 873787397950718084) (lf 17114718431) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88858040197222780681601030) (lf 10201653272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100905971885) (lf 122060489179290)) (node (node (lf 1712273) (lf 3227941) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 16912621692) (lf 1417261) (lf 1417261)) (lf 4765294659) (lf 7181475939)) (node (node (lf 828750302635278484) (lf 3342667) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1532085) (lf 117660227125306) (lf 1532085) (lf 1532085)) (lf 113813212455107) (lf 66527500509225)) (node (node (lf 14966579355) (lf 3424633) (lf 14966579355) (lf 14966579355)) (node (lf 106115288719529) (lf 139653412798566) (lf 106115288719529) (lf 106115288719529)) (lf 5839151123) (lf 69826572574827))) (node (node (node (lf 1368199) (lf 3195139) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 14362402902) (lf 26940786663461) (lf 26940786663461)) (lf 69823350956063) (lf 105181121517887267174711324)) (node (node (lf 29139004465171) (lf 3309867) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992677) (lf 136349643374616) (lf 12684992677) (lf 12684992677)) (lf 55530505183301) (lf 13134568226422339960868)) (node (node (lf 102815008776339) (lf 3391835) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622757) (lf 12885819456) (lf 12416622757) (lf 12416622757)) (lf 7315497035) (lf 61030076604459)) (node (node (lf 864779649745617040) (lf 3408255) (lf 864779649745617040) (lf 864779649745617040)) (lf 7084382990303170461848) (lf 6376054855) (lf 140203773485287))) (node (node (node (lf 9887797121271134814212) (lf 3293449) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289447) (lf 17046757502) (lf 128104984289447) (lf 128104984289447)) (lf 140200686117039) (lf 8523604059)) (node (node (lf 6641530511650192507012) (lf 3359035) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702695) (lf 138549740404776) (lf 11879702695) (lf 11879702695)) (lf 56629748359235) (lf 13208337187768711561254)) (node (node (lf 4093878293) (lf 3457381) (lf 4093878293) (lf 4093878293)) (node (lf 1396149973036613654) (lf 125358553464916) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 6376005711) (lf 1941613)) (node (node (lf 1351717) (lf 12214255621) (lf 1351717) (lf 1351717)) (lf 855787295844155546) (lf 712729) (lf 62129856716849)))) (node (node (node (node (lf 548871) (lf 1711436585126035516) (lf 548871) (lf 548871)) (node (lf 8412490009117514285188) (lf 917509) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557187741) (lf 12765570287955625000986)) (node (node (lf 1695879) (lf 3162395) (lf 1695879) (lf 1695879)) (node (lf 10994736881380318609451) (lf 14630920282) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 11806208975238779502624) (lf 1144036915261587614)) (node (node (lf 7895918115861830975622) (lf 3227973) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91882494582086001678942224) (lf 117659958689846) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 4899528713) (lf 66527500755017)) (node (node (lf 2080595991) (lf 3482023) (lf 2080595991) (lf 2080595991)) (node (lf 35737953542185) (lf 138553095848026) (lf 35737953542185) (lf 35737953542185)) (lf 7583965263) (lf 130307900350637))) (node (node (node (lf 303109) (lf 140203706269886) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 12080701492) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808194401697948) (lf 8389369947)) (node (node (lf 5570207763) (lf 3227943) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 98966247473176) (lf 3288703013) (lf 3288703013)) (lf 5033746499) (lf 6913024067)) (node (node (lf 1269787) (lf 3178833) (lf 1269787) (lf 1269787)) (node (lf 1499299) (lf 128655343566906) (lf 1499299) (lf 1499299)) (lf 129207314784459) (lf 136904835899561)) (node (node (lf 8191210140627843104918) (lf 3539321) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297257) (lf 139653681234026) (lf 136901614297257) (lf 136901614297257)) (lf 1744981) (lf 62129856897103))) (node (node (node (lf 79790579942186610048679940) (lf 3293443) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339370061863) (lf 15301927012) (lf 31339370061863) (lf 31339370061863)) (lf 69823216705583) (lf 139103053766861)) (node (node (lf 46732801187861) (lf 3309873) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 100066832859176) (lf 1433647) (lf 1433647)) (lf 97926681115941660810297348) (lf 130307497435301)) (node (node (lf 837756402579759250) (lf 3375457) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12148056213) (lf 14227767368) (lf 12148056213) (lf 12148056213)) (lf 7315628109) (lf 13355938164705535279146)) (node (node (lf 2885984291) (lf 3539327) (lf 2885984291) (lf 2885984291)) (lf 1414164371881812010) (lf 122609976533143) (lf 140203773485231))) (node (node (node (lf 1417373) (lf 3260685) (lf 1417373) (lf 1417373)) (node (lf 128104447385737) (lf 11275477032) (lf 128104447385737) (lf 128104447385737)) (lf 140200551866543) (lf 8523603999)) (node (node (lf 1237015) (lf 3178813) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 105565196386356) (lf 12819226795) (lf 12819226795)) (lf 56630687948871) (lf 131407277777063)) (node (node (lf 10805813403) (lf 3457383) (lf 10805813403) (lf 10805813403)) (node (lf 12819292327) (lf 136353669906516) (lf 12819292327) (lf 12819292327)) (lf 7449731147) (lf 62129722712109)) (node (node (lf 29140078370853) (lf 12885426181) (lf 29140078370853) (lf 29140078370853)) (lf 35738222026781) (lf 696393) (lf 13577312605488510795824)))) (node (node (node (node (lf 9518817198302440767492) (lf 139104060407996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239321546787) (lf 16912449541) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021045) (lf 122610379350219)) (node (node (lf 927837191354318982) (lf 3391773) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 15436226662) (lf 129205167038635) (lf 129205167038635)) (lf 12953575609) (lf 778273)) (node (node (lf 18143619768341) (lf 3342663) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783085) (lf 128655075131446) (lf 106114751783085) (lf 106114751783085)) (lf 1663051) (lf 62129454227529)) (node (node (lf 6375596055) (lf 3391859) (lf 6375596055) (lf 6375596055)) (node (lf 66524279119913) (lf 15301738596) (lf 66524279119913) (lf 66524279119913)) (lf 101553901283135817486237712) (lf 139104127590573))) (node (node (node (lf 1351813) (lf 16980582593) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 12483354682) (lf 127005338427555) (lf 127005338427555)) (lf 1564735) (lf 68725718605853)) (node (node (lf 10134659219) (lf 3408169) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 10201137176) (lf 7315234853) (lf 7315234853)) (lf 13624713411) (lf 106993846205060452603936802)) (node (node (lf 50031738740763) (lf 3342675) (lf 50031738740763) (lf 50031738740763)) (node (lf 837769598329962642) (lf 139650460008506) (lf 837769598329962642) (lf 837769598329962642)) (lf 129207314768067) (lf 136355080077480)) (node (node (lf 4362346525) (lf 3391869) (lf 4362346525) (lf 4362346525)) (node (lf 136902151184565) (lf 138555109113976) (lf 136902151184565) (lf 136902151184565)) (lf 12544200348022960848916) (lf 69826438324327))) (node (node (node (lf 237585) (lf 3449251) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582308) (lf 15704580202) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 96114251527134608856825886) (lf 1135028616763703500)) (node (node (lf 99516071190675) (lf 3473717) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 116559507521576) (lf 7449485359) (lf 7449485359)) (lf 125908377182403) (lf 129757741613220)) (node (node (lf 1286173) (lf 3514795) (lf 1286173) (lf 1286173)) (node (lf 1499191) (lf 15435874376) (lf 1499191) (lf 1499191)) (lf 15906480331) (lf 131407546245291)) (node (node (lf 6644129827) (lf 1187845) (lf 6644129827) (lf 6644129827)) (lf 12819341499) (lf 122060220711062) (lf 1144045712696983726))) (node (node (node (lf 253969) (lf 3211535) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 12215001142) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7084410014100092207262) (lf 69825364418639)) (node (node (lf 47832446984211) (lf 3277119) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040583343) (lf 119858847760436) (lf 16040583343) (lf 16040583343)) (lf 118211393151171) (lf 130857454854310)) (node (node (lf 10805813397) (lf 3391851) (lf 10805813397) (lf 10805813397)) (node (lf 855785096552431766) (lf 125358687682646) (lf 855785096552431766) (lf 855785096552431766)) (lf 100949364644900102929465414) (lf 68726792478765)) (node (node (lf 88253503491431971867082756) (lf 14227767301) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570860085) (lf 8120868889) (lf 24831082578)))) (node (node (node (node (lf 1597575) (lf 210015244632126) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 139271) (lf 56628540153895) (lf 56628540153895)) (lf 106115557138589) (lf 122060556427466)) (node (node (lf 663569) (lf 3359011) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 1187952) (lf 837765199746654370) (lf 837765199746654370)) (lf 12953559201) (lf 6241787937)) (node (node (lf 101715094462613) (lf 3162443) (lf 101715094462613) (lf 101715094462613)) (node (lf 864788446912544912) (lf 139650191573046) (lf 864788446912544912) (lf 864788446912544912)) (lf 58829979639883) (lf 57731139051561)) (node (node (lf 12819112095) (lf 3539315) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023577) (lf 128658296356966) (lf 66524816023577) (lf 66524816023577)) (lf 5704933443) (lf 1135037413930401964))) (node (node (node (lf 319495) (lf 17047683264) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 1105992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823350956091) (lf 8389369933)) (node (node (lf 1237139) (lf 3162411) (lf 1237139) (lf 1237139)) (node (lf 12684992683) (lf 125354526933016) (lf 12684992683) (lf 12684992683)) (lf 42336097181763) (lf 55531981545509)) (node (node (lf 102815008792731) (lf 3211609) (lf 102815008792731) (lf 102815008792731)) (node (lf 1387141674337476628) (lf 119859653066816) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 1053962173398212802) (lf 59930565173291)) (node (node (lf 106113677910169) (lf 3506557) (lf 106113677910169) (lf 106113677910169)) (lf 106115288604825) (lf 14295793812) (lf 69826438324271))) (node (node (node (lf 368645) (lf 3383707) (lf 368645) (lf 368645)) (node (lf 89464347826477860678565896) (lf 16644104312) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200686117051) (lf 1135028616360984732)) (node (node (lf 99516339658901) (lf 3424567) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 126455112319016) (lf 4228243495) (lf 4228243495)) (lf 1026937276495052932) (lf 61029808365607)) (node (node (lf 6241361947) (lf 3342691) (lf 6241361947) (lf 6241361947)) (node (lf 1396149973103861798) (lf 16912449608) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 8707854109071898132676) (lf 130857723322538)) (node (node (lf 1351843) (lf 11274616837) (lf 1351843) (lf 1351843)) (lf 12819325099) (lf 8120885333) (lf 62129856946257))) (node (node (node (lf 385055) (lf 3326223) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 12886089792) (lf 1400875) (lf 1400875)) (lf 9371810785588483047582) (lf 140202699612367)) (node (node (lf 118207768879251) (lf 3408193) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737416622121) (lf 12080513076) (lf 35737416622121) (lf 35737416622121)) (lf 963883583311200390) (lf 1908841)) (node (node (lf 14832345237) (lf 3342701) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813337) (lf 136353804124246) (lf 31339772813337) (lf 31339772813337)) (lf 14966972619) (lf 68727060930637)) (node (node (lf 125905424130211) (lf 14630469637) (lf 125905424130211) (lf 125905424130211)) (lf 35738221977629) (lf 12691900401952093700120) (lf 16712007864))))) (node (node (node (node (node (lf 286725) (lf 208915598639164) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 15436128358) (lf 125906229469349) (lf 125906229469349)) (lf 68723570810909) (lf 52232909905947)) (node (node (lf 1695889) (lf 3162391) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 14362001425) (lf 58827831861283) (lf 58827831861283)) (lf 35738356162593) (lf 1004422578034032798)) (node (node (lf 118209782145171) (lf 3547567) (lf 118209782145171) (lf 118209782145171)) (node (lf 62126769446957) (lf 105565330604086) (lf 62126769446957) (lf 62126769446957)) (lf 4899528773) (lf 66528037642343)) (node (node (lf 2214846487) (lf 3408241) (lf 2214846487) (lf 2214846487)) (node (lf 31339772715033) (lf 128657491050586) (lf 31339772715033) (lf 31339772715033)) (lf 8781650092566125297862) (lf 110016824868412175078228012))) (node (node (node (lf 1089541) (lf 17114718399) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 11274616839) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100905971869) (lf 1810525)) (node (node (lf 1204243) (lf 3309861) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 17046683665) (lf 3288703019) (lf 3288703019)) (lf 5033730115) (lf 6778806339)) (node (node (lf 828746454143238280) (lf 3391821) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1482915) (lf 119859250413626) (lf 1482915) (lf 1482915)) (lf 120410416455883) (lf 136904835916005)) (node (node (lf 12819095703) (lf 3449251) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719513) (lf 15704391786) (lf 106115288719513) (lf 106115288719513)) (lf 6107586627) (lf 62129856929871))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 31338833174565) (lf 14630469639) (lf 31338833174565) (lf 31338833174565)) (lf 34638576148527) (lf 121510733455565)) (node (node (lf 46732801122323) (lf 3178801) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 138548666662936) (lf 15906218149) (lf 15906218149)) (lf 55531042054213) (lf 130307766132933)) (node (node (lf 120407194820755) (lf 3490139) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416622741) (lf 136352327729216) (lf 12416622741) (lf 12416622741)) (lf 7315529805) (lf 58830516477995)) (node (node (lf 864779649611399312) (lf 3441023) (lf 864779649611399312) (lf 864779649611399312)) (lf 9150449853405433594024) (lf 5839052823) (lf 131407411994831))) (node (node (node (lf 1286289) (lf 3178765) (lf 1286289) (lf 1286289)) (node (lf 128104447402121) (lf 10200743953) (lf 128104447402121) (lf 128104447402121)) (lf 140200686117023) (lf 6376087583)) (node (node (lf 7822122132367603810436) (lf 3391803) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819243183) (lf 139649252048936) (lf 12819243183) (lf 12819243183)) (lf 56630151028807) (lf 13208364209916567142438)) (node (node (lf 6241361941) (lf 3359079) (lf 6241361941) (lf 6241361941)) (node (lf 12416639143) (lf 126458065109076) (lf 12416639143) (lf 12416639143)) (lf 7449747535) (lf 62129722712165)) (node (node (lf 29139809902627) (lf 12214902838) (lf 29139809902627) (lf 29139809902627)) (lf 1548349) (lf 8120885321) (lf 62129454063665)))) (node (node (node (node (lf 286739) (lf 16980484317) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 1089648) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139101174472891) (lf 12765570287955624935450)) (node (node (lf 1433759) (lf 3195163) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 15301640209) (lf 102816082665643) (lf 102816082665643)) (lf 11806208975238511067168) (lf 778333)) (node (node (lf 7896026202252887867526) (lf 3342661) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 91882494649641645491191824) (lf 119858981978166) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 44535120437257) (lf 66527500754985)) (node (node (lf 4228112411) (lf 3506545) (lf 4228112411) (lf 4228112411)) (node (lf 35737953542169) (lf 139652607492186) (lf 35737953542169) (lf 35737953542169)) (lf 62127843418185) (lf 139104127639757))) (node (node (node (lf 565253) (lf 17114833145) (lf 565253) (lf 565253)) (node (lf 100617059377319) (lf 12214255623) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808194401632412) (lf 6241869853)) (node (node (lf 1812127763) (lf 3309863) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 100065759117336) (lf 4094042157) (lf 4094042157)) (lf 5570617411) (lf 6913024035)) (node (node (lf 50029859676187) (lf 3342673) (lf 50029859676187) (lf 50029859676187)) (node (lf 1499283) (lf 12483166266) (lf 1499283) (lf 1499283)) (lf 120410416439491) (lf 136355080093924)) (node (node (lf 1318945) (lf 3187075) (lf 1318945) (lf 1318945)) (node (lf 136901614297241) (lf 16643981424) (lf 136901614297241) (lf 136901614297241)) (lf 5704933397) (lf 62129856897071))) (node (node (node (lf 79791760533807327459983364) (lf 3326211) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061861) (lf 15435874311) (lf 31339370061861) (lf 31339370061861)) (lf 69823216705567) (lf 139103053766813)) (node (node (lf 83417800140907063963435012) (lf 3375413) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719403) (lf 102265856147496) (lf 3288719403) (lf 3288719403)) (lf 97926681115943859833552900) (lf 129757943210180)) (node (node (lf 981871590655615122) (lf 3408225) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101716973625493) (lf 14362001480) (lf 101716973625493) (lf 101716973625493)) (lf 100344827939109294114947140) (lf 13355929156955920744490)) (node (node (lf 6644080675) (lf 57349) (lf 6644080675) (lf 6644080675)) (lf 1414164371881811994) (lf 14899929286) (lf 140203773452495))) (node (node (node (lf 1679517) (lf 3293453) (lf 1679517) (lf 1679517)) (node (lf 128104984289417) (lf 12080021521) (lf 128104984289417) (lf 128104984289417)) (lf 140200551866527) (lf 69825364451415)) (node (node (lf 30238247673875) (lf 3277117) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452267) (lf 12080185396) (lf 16040452267) (lf 16040452267)) (lf 98530627489893313900199942) (lf 128108608413863)) (node (node (lf 10537361557) (lf 3506535) (lf 10537361557) (lf 10537361557)) (node (lf 12819292311) (lf 138552693194836) (lf 12819292311) (lf 12819292311)) (lf 6375989319) (lf 68726792478821)) (node (node (lf 55528357437477) (lf 12885991488) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311931) (lf 991317) (lf 13577312605488242360368)))) (node (node (node (node (lf 1597573) (lf 2089087) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 16912523388) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021037) (lf 122610379350171)) (node (node (lf 139273) (lf 3211553) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 15704342545) (lf 129204361715875) (lf 129204361715875)) (lf 12953575601) (lf 6376005665)) (node (node (lf 1677910037) (lf 3408201) (lf 1677910037) (lf 1677910037)) (node (lf 106114751783081) (lf 12214730806) (lf 106114751783081) (lf 106114751783081)) (lf 50033081294923) (lf 62129454227497)) (node (node (lf 6375858207) (lf 3424627) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119897) (lf 136354743648356) (lf 66524279119897) (lf 66524279119897)) (lf 14027440272) (lf 1135037413930598604))) (node (node (node (lf 1613957) (lf 17047716088) (lf 1613957) (lf 1613957)) (node (lf 127005875298467) (lf 12885426183) (lf 127005875298467) (lf 127005875298467)) (lf 35738356244535) (lf 6241820749)) (node (node (lf 10403094675) (lf 3424553) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 116558433779736) (lf 7315365933) (lf 7315365933)) (lf 13624729795) (lf 1876069)) (node (node (lf 50031738707987) (lf 3424597) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482805) (lf 12885491776) (lf 1482805) (lf 1482805)) (lf 981897982156300482) (lf 1925227)) (node (node (lf 4362346521) (lf 3416479) (lf 4362346521) (lf 4362346521)) (node (lf 101716973658265) (lf 139654620758136) (lf 101716973658265) (lf 101716973658265)) (lf 121510330671253) (lf 61030076833871))) (node (node (node (lf 368657) (lf 3482023) (lf 368657) (lf 368657)) (node (lf 89464347790445215167578120) (lf 917511) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 96114251522628260181950494) (lf 995415378645057692)) (node (node (lf 117108257235091) (lf 3522869) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 117659019165736) (lf 3154468903) (lf 3154468903)) (lf 125908377247941) (lf 1062977070777794724)) (node (node (lf 2214830107) (lf 3539297) (lf 2214830107) (lf 2214830107)) (node (lf 34638441930791) (lf 15704342600) (lf 34638441930791) (lf 34638441930791)) (lf 14832738501) (lf 130307900137643)) (node (node (lf 10699552938607316860963) (lf 1187973) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 12685107371) (lf 122060220711062) (lf 1076488969238724782))) (node (node (node (lf 385041) (lf 3244303) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 12482723857) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371810785588751548590) (lf 122610245099727)) (node (node (lf 47832447049751) (lf 3309887) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959783715651750) (lf 125356405981236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486173379) (lf 127558852591782)) (node (node (lf 12684894365) (lf 3441003) (lf 12684894365) (lf 12684894365)) (node (lf 1515577) (lf 126458199326806) (lf 1515577) (lf 1515577)) (lf 14027448519) (lf 68727060930661)) (node (node (lf 88255274378863047984037892) (lf 14228168788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860077) (lf 991305) (lf 2039929)))) (node (node (node (node (lf 1335443) (lf 210015244501054) (lf 1335443) (lf 1335443)) (node (lf 56628003266595) (lf 1187847) (lf 56628003266595) (lf 56628003266595)) (lf 139101174472885) (lf 122060556427418)) (node (node (lf 1187977) (lf 3391779) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 16643981329) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12953460897) (lf 663585)) (node (node (lf 88520954929289) (lf 3195211) (lf 88520954929289) (lf 88520954929289)) (node (lf 864788446912512144) (lf 105565599039546) (lf 864788446912512144) (lf 864788446912512144)) (lf 58829979607107) (lf 66528037642313)) (node (node (lf 14966595743) (lf 3252619) (lf 14966595743) (lf 14966595743)) (node (lf 94300641436780481776877592) (lf 15435956326) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (lf 5704933395) (lf 1135037413527748780))) (node (node (node (lf 581639) (lf 16913465536) (lf 581639) (lf 581639)) (node (lf 8486322021408760414342) (lf 14227767303) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738356211759) (lf 8389369885)) (node (node (lf 1269907) (lf 3195179) (lf 1269907) (lf 1269907)) (node (lf 15906218155) (lf 126454038577176) (lf 15906218155) (lf 15906218155)) (lf 55530236715075) (lf 13134568226422340206660)) (node (node (lf 120407194837147) (lf 3277145) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387139475112755220) (lf 125357211287616) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1679437) (lf 59930564976683)) (node (node (lf 106113677893785) (lf 3539325) (lf 106113677893785) (lf 106113677893785)) (lf 136902151184553) (lf 120960574849172) (lf 69826438291535))) (node (node (node (lf 368669) (lf 3178761) (lf 368669) (lf 368669)) (node (lf 97318121824421) (lf 16912449543) (lf 97318121824421) (lf 97318121824421)) (lf 106115691372719) (lf 1826911)) (node (node (lf 117108525703317) (lf 3473719) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 128654135607336) (lf 7449468967) (lf 7449468967)) (lf 8412670172895966150788) (lf 56631493189671)) (node (node (lf 2214830101) (lf 3375461) (lf 2214830101) (lf 2214830101)) (node (lf 1396149973103861782) (lf 17046683720) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 1695823) (lf 1071986469458493610)) (node (node (lf 11476983971) (lf 11275378728) (lf 11476983971) (lf 11476983971)) (lf 12819325083) (lf 5839167513) (lf 62129856946225))) (node (node (node (lf 647199) (lf 3178773) (lf 647199) (lf 647199)) (node (lf 58827026571307) (lf 589841) (lf 58827026571307) (lf 58827026571307)) (lf 9371806279240076607646) (lf 140202699612319)) (node (node (lf 100615985504407) (lf 3440961) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695688745) (lf 136351522422836) (lf 62125695688745) (lf 62125695688745)) (lf 1035941177349128326) (lf 62129454243941)) (node (node (lf 14832607389) (lf 3162479) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136309) (lf 138552827412566) (lf 66524279136309) (lf 66524279136309)) (lf 16040714443) (lf 68727060930605)) (node (node (lf 125905692565667) (lf 14630821978) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311925) (lf 1794139) (lf 2072701))))) (node (node (node (node (node (lf 155655) (lf 1711436585126035516) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 15704342533) (lf 125906229502117) (lf 125906229502117)) (lf 95509714830349899919622172) (lf 50033349713947)) (node (node (lf 1302663) (lf 3211543) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 14362484822) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11806208975238779568176) (lf 1144036915530088606)) (node (node (lf 118209782210711) (lf 3178821) (lf 118209782210711) (lf 118209782210711)) (node (lf 62126769446953) (lf 12214403126) (lf 62126769446953) (lf 62126769446953)) (lf 40136939708425) (lf 62129454243913)) (node (node (lf 4228128799) (lf 3441009) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136297) (lf 14630649946) (lf 66524279136297) (lf 66524279136297)) (lf 5436465229) (lf 139104127639781))) (node (node (node (lf 73733) (lf 17114587327) (lf 73733) (lf 73733)) (node (lf 88859811120685952352403462) (lf 11275395112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 7084401006900703232156) (lf 6241869909)) (node (node (lf 1543675923) (lf 3162407) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 17046839422) (lf 3020251173) (lf 3020251173)) (lf 5570601027) (lf 6778806307)) (node (node (lf 828750302635278472) (lf 3457357) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1482899) (lf 125356808634426) (lf 1482899) (lf 1482899)) (lf 120410282221763) (lf 128108608659625)) (node (node (lf 14966579351) (lf 3473785) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184567) (lf 136355146301546) (lf 136902151184567) (lf 136902151184567)) (lf 6107586579) (lf 62129856929839))) (node (node (node (lf 1122313) (lf 3227907) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 14630838362) (lf 22542605918217) (lf 22542605918217)) (lf 34638576148511) (lf 139103053766869)) (node (node (lf 29139004497941) (lf 3211569) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 139648178307096) (lf 15906349229) (lf 15906349229)) (lf 97926090784102505085681668) (lf 130307766132901)) (node (node (lf 120409073901723) (lf 3342685) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058213) (lf 138551351017536) (lf 12685058213) (lf 12685058213)) (lf 6241755205) (lf 13355938164705535475786)) (node (node (lf 1335331) (lf 3473791) (lf 1335331) (lf 1335331)) (lf 9150449853405433594008) (lf 52232641470535) (lf 131407411994799))) (node (node (node (lf 1417361) (lf 3195149) (lf 1417361) (lf 1417361)) (node (lf 97318121808009) (lf 10201735192) (lf 97318121808009) (lf 97318121808009)) (lf 105015911309471) (lf 8523604055)) (node (node (lf 7822230218758660702340) (lf 3440955) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040468655) (lf 100067638165556) (lf 16040468655) (lf 16040468655)) (lf 56630687899719) (lf 13208364209366475784230)) (node (node (lf 6241624093) (lf 3408231) (lf 6241624093) (lf 6241624093)) (node (lf 12416639127) (lf 128657088397396) (lf 12416639127) (lf 12416639127)) (lf 5302214727) (lf 68727060930667)) (node (node (lf 55528357404707) (lf 12482723845) (lf 55528357404707) (lf 55528357404707)) (lf 35738222026805) (lf 5839069209) (lf 13577312605488510992464)))) (node (node (node (node (lf 548883) (lf 16980484285) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 16643981317) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665325) (lf 12765561280206010400794)) (node (node (lf 1695903) (lf 3244315) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 15302008932) (lf 129204361732267) (lf 129204361732267)) (lf 11806208974138999439392) (lf 6376104017)) (node (node (lf 7896026205551422750854) (lf 3211591) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 91882494649641645356941328) (lf 125356540198966) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 7047028745) (lf 57731273269289)) (node (node (lf 6375596059) (lf 3539313) (lf 6375596059) (lf 6375596059)) (node (lf 66524816023605) (lf 126459138850916) (lf 66524816023605) (lf 66524816023605)) (lf 7583965261) (lf 139104127639725))) (node (node (node (lf 1122437) (lf 17114833089) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 12214919222) (lf 127005338443943) (lf 127005338443943)) (lf 9298010295745849426076) (lf 68725718605909)) (node (node (lf 5570224147) (lf 3326247) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 102264782405656) (lf 7315267629) (lf 7315267629)) (lf 6644392003) (lf 7181459523)) (node (node (lf 50031738724379) (lf 3227987) (lf 50031738724379) (lf 50031738724379)) (node (lf 1532067) (lf 136351925076026) (lf 1532067) (lf 1532067)) (lf 129206509461699) (lf 128108541542568)) (node (node (lf 4362346527) (lf 3219847) (lf 4362346527) (lf 4362346527)) (node (lf 106115288703145) (lf 16912449648) (lf 106115288703145) (lf 106115288703145)) (lf 51132995624981) (lf 69826572574799))) (node (node (node (lf 684626317392527492) (lf 3350935) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57728185999397) (lf 15436144742) (lf 57728185999397) (lf 57728185999397)) (lf 69823216672815) (lf 139103053717709)) (node (node (lf 83418980732527781374738436) (lf 3391797) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 105564391079976) (lf 3288719399) (lf 3288719399)) (lf 117111747289283) (lf 129757943210148)) (node (node (lf 981886983818403986) (lf 3473761) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103915996881045) (lf 14630469704) (lf 103915996881045) (lf 103915996881045)) (lf 13758980293) (lf 13355938164155175485482)) (node (node (lf 2886000675) (lf 1105925) (lf 2886000675) (lf 2886000675)) (lf 1414163272302936090) (lf 14899929238) (lf 140203773452463))) (node (node (node (lf 1679533) (lf 3326221) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 12080783412) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551833775) (lf 69825364451407)) (node (node (lf 30238650343447) (lf 3309885) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226791) (lf 116560312827956) (lf 12819226791) (lf 12819226791)) (lf 98531217785703672605851654) (lf 131407143297191)) (node (node (lf 12684861595) (lf 3539303) (lf 12684861595) (lf 12684861595)) (node (lf 12282290327) (lf 139652204838996) (lf 12282290327) (lf 12282290327)) (lf 7449731143) (lf 59930565189677)) (node (node (lf 55528894308389) (lf 589829) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504365) (lf 696345) (lf 13577312604388730732592)))) (node (node (node (node (lf 1204359) (lf 69826438225983) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 17046683653) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021021) (lf 121510733373595)) (node (node (lf 270353) (lf 3277089) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 15704662122) (lf 129205167055019) (lf 129205167055019)) (lf 12953575585) (lf 761937)) (node (node (lf 3825410069) (lf 3424585) (lf 3825410069) (lf 3825410069)) (node (lf 106114751766697) (lf 136351656640566) (lf 106114751766697) (lf 106114751766697)) (lf 58829040083011) (lf 66527500738633)) (node (node (lf 10805829787) (lf 3473779) (lf 10805829787) (lf 10805829787)) (node (lf 35737953443865) (lf 138553766936676) (lf 35737953443865) (lf 35737953443865)) (lf 14027423888) (lf 1135037413930598572))) (node (node (node (lf 73735) (lf 139654890193088) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 12886007872) (lf 127005875364007) (lf 127005875364007)) (lf 35738356244527) (lf 8389369941)) (node (node (lf 1220755) (lf 3457321) (lf 1220755) (lf 1220755)) (node (lf 11879686315) (lf 117657945423896) (lf 11879686315) (lf 11879686315)) (lf 111063963566275) (lf 59930430972003)) (node (node (lf 10404224882845128286226) (lf 3424599) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538930286629) (lf 116561118134336) (lf 33538930286629) (lf 33538930286629)) (lf 1053955576194228418) (lf 61030211084331)) (node (node (lf 87045020344130017658339344) (lf 3441021) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136901614280873) (lf 139654889193596) (lf 136901614280873) (lf 136901614280873)) (lf 14765695172) (lf 61030076833839))) (node (node (node (lf 630801) (lf 3514795) (lf 630801) (lf 630801)) (node (lf 89464347826474012186542088) (lf 1106032) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691405487) (lf 1135028616763703452)) (node (node (lf 117108525670547) (lf 3359031) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243499) (lf 119858042454056) (lf 4228243499) (lf 4228243499)) (lf 954875284410613892) (lf 1892455)) (node (node (lf 1946378261) (lf 3228003) (lf 1946378261) (lf 1946378261)) (node (lf 34638307581975) (lf 917576) (lf 34638307581975) (lf 34638307581975)) (lf 15906480325) (lf 131407411765419)) (node (node (lf 11208532131) (lf 10200743941) (lf 11208532131) (lf 11208532131)) (lf 12685107355) (lf 712789) (lf 1144045712696787118))) (node (node (node (lf 647185) (lf 3260687) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 12483436602) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9371810785588751548574) (lf 140202699612375)) (node (node (lf 84023517438318590189256710) (lf 3350935) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 126455917625396) (lf 1450033) (lf 1450033)) (lf 127008023044291) (lf 1071984270166769830)) (node (node (lf 14832378013) (lf 3457387) (lf 14832378013) (lf 14832378013)) (node (lf 35737953558581) (lf 128657222615126) (lf 35737953558581) (lf 35737953558581)) (lf 14966989007) (lf 62129722662989)) (node (node (lf 88255274414894044026257412) (lf 14362001413) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723570860061) (lf 598041) (lf 206716307046456)))) (node (node (node (node (lf 1597587) (lf 1720444884026638398) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 1187975) (lf 56628540137507) (lf 56628540137507)) (lf 139101174472877) (lf 999920078253801626)) (node (node (lf 1319057) (lf 3178789) (lf 1319057) (lf 1319057)) (node (lf 1053944578930204834) (lf 16644186232) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 7121298999747529801888) (lf 1585318752055590944)) (node (node (lf 6789122479188201341064) (lf 3244363) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 864788446778294416) (lf 12482838586) (lf 864788446778294416) (lf 864788446778294416)) (lf 12175256455500821782594) (lf 66528037642281)) (node (node (lf 10671579287) (lf 3375481) (lf 10671579287) (lf 10671579287)) (node (lf 94300641436780481776779288) (lf 136354877866086) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 6107619411) (lf 1957999))) (node (node (node (lf 1122439) (lf 3162371) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 14228185172) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356211743) (lf 68725718556749)) (node (node (lf 1220629) (lf 3244331) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 128653061865496) (lf 11879686309) (lf 11879686309)) (lf 55530505150531) (lf 13134568226422340206628)) (node (node (lf 120407060603027) (lf 3342681) (lf 120407060603027) (lf 120407060603027)) (node (lf 1387141674136010772) (lf 126456722931776) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 5167996997) (lf 61030076801099)) (node (node (lf 725166411895472272) (lf 3359103) (lf 725166411895472272) (lf 725166411895472272)) (lf 136902151184537) (lf 120960574849172) (lf 69826438291503))) (node (node (node (lf 630813) (lf 3211529) (lf 630813) (lf 630813)) (node (lf 101716168335525) (lf 16912539772) (lf 101716168335525) (lf 101716168335525)) (lf 106115691372703) (lf 6376087639)) (node (node (lf 117110136316053) (lf 3522871) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449600047) (lf 11275206696) (lf 7449600047) (lf 7449600047)) (lf 1026937276964839556) (lf 13208364209916567371846)) (node (node (lf 4093911069) (lf 3391845) (lf 4093911069) (lf 4093911069)) (node (lf 1396146674501730326) (lf 117661971955796) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 5436465227) (lf 129758144315562)) (node (node (lf 1368227) (lf 12080021509) (lf 1368227) (lf 1368227)) (lf 105015911211163) (lf 712777) (lf 62129856913489))) (node (node (node (lf 9961593105864873607174) (lf 3195157) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 32438613270563) (lf 1187912) (lf 32438613270563) (lf 32438613270563)) (lf 1581121) (lf 140202699579599)) (node (node (lf 118208171548823) (lf 3473729) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446959) (lf 138550545711156) (lf 62126769446959) (lf 62126769446959)) (lf 1035945575395639430) (lf 66527500755045)) (node (node (lf 8117414157133615939732) (lf 3285391) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558569) (lf 139652339056726) (lf 35737953558569) (lf 35737953558569)) (lf 14966972615) (lf 68726792429645)) (node (node (lf 125906229436579) (lf 15301640197) (lf 125906229436579) (lf 125906229436579)) (lf 68723839311917) (lf 52233044189259) (lf 68726792364093))))) (node (node (node (node (node (lf 286727) (lf 1711436585126035516) (lf 286727) (lf 286727)) (node (lf 6641602578041397330052) (lf 15704563818) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557187757) (lf 12765570287955625001034)) (node (node (lf 1433735) (lf 3227927) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 14630469649) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238779568160) (lf 1144036915530023070)) (node (node (lf 6715326495144419672198) (lf 3195205) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 91880723694654925561987088) (lf 116560447045686) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5436416071) (lf 62129454243881)) (node (node (lf 6375612447) (lf 3457393) (lf 6375612447) (lf 6375612447)) (node (lf 66524279136281) (lf 136354072559706) (lf 66524279136281) (lf 66524279136281)) (lf 62127843434569) (lf 130307900350669))) (node (node (node (lf 172037) (lf 140203773386943) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 12080021511) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401697964) (lf 6241869901)) (node (node (lf 1812111379) (lf 3211559) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 92369177608216) (lf 7315234859) (lf 7315234859)) (lf 6644342851) (lf 7181492323)) (node (node (lf 828750302635262088) (lf 3490127) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1532087) (lf 126456320278586) (lf 1532087) (lf 1532087)) (lf 129206375243971) (lf 136904835915945)) (node (node (lf 14966841503) (lf 3506553) (lf 14966841503) (lf 14966841503)) (node (lf 101717107875993) (lf 138554169589866) (lf 101717107875993) (lf 101717107875993)) (lf 102157552558725185994768402) (lf 69826572574823))) (node (node (node (lf 40134926082057) (lf 3260675) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241189) (lf 15301640199) (lf 57727112241189) (lf 57727112241189)) (lf 69823216705591) (lf 121510733455517)) (node (node (lf 46732801155093) (lf 3244337) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707709976289488486564) (lf 98967321215016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97926681079912863791333380) (lf 128108474179749)) (node (node (lf 120409073868947) (lf 3318163) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685058197) (lf 139650862661696) (lf 12685058197) (lf 12685058197)) (lf 7315497029) (lf 13355938164705535475754)) (node (node (lf 2617548835) (lf 3506559) (lf 2617548835) (lf 2617548835)) (lf 1531963) (lf 12617996332616565440534) (lf 140203773485263))) (node (node (node (lf 1679505) (lf 3244301) (lf 1679505) (lf 1679505)) (node (lf 128104984289445) (lf 11274616849) (lf 128104984289445) (lf 128104984289445)) (lf 140200551866551) (lf 8523604047)) (node (node (lf 7822230220957683957892) (lf 3522875) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 102266661453876) (lf 11745452199) (lf 11745452199)) (lf 56630687883331) (lf 131407277777095)) (node (node (lf 85837127663781805736280084) (lf 3424615) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101717107859607) (lf 14227996756) (lf 101717107859607) (lf 101717107859607)) (lf 6375989323) (lf 62129722712141)) (node (node (lf 55528894275619) (lf 12483338298) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026797) (lf 8120885273) (lf 13577312605488510992432)))) (node (node (node (node (lf 548899) (lf 16980353213) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 16644087928) (lf 1368103) (lf 1368103)) (lf 103916399665309) (lf 12765570287405265141786)) (node (node (lf 1695919) (lf 3277083) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 15435874321) (lf 129204227498147) (lf 129204227498147)) (lf 12953575613) (lf 778321)) (node (node (lf 1253401) (lf 3227975) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 126456051843126) (lf 97318524526761) (lf 97318524526761)) (lf 99135754491495030974873608) (lf 66528037642341)) (node (node (lf 4228112407) (lf 3359091) (lf 4228112407) (lf 4228112407)) (node (lf 31339638497305) (lf 128658162139236) (lf 31339638497305) (lf 31339638497305)) (lf 7583965257) (lf 139104127590605))) (node (node (node (lf 1220741) (lf 17114800321) (lf 1220741) (lf 1220741)) (node (lf 127005875314855) (lf 12482723847) (lf 127005875314855) (lf 127005875314855)) (lf 9298023808193998979228) (lf 68725718605901)) (node (node (lf 5570256915) (lf 3375401) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 105563317338136) (lf 4094009381) (lf 4094009381)) (lf 13356277955) (lf 7181459491)) (node (node (lf 32437673615379) (lf 3277139) (lf 32437673615379) (lf 32437673615379)) (node (lf 1532051) (lf 138550948364346) (lf 1532051) (lf 1532051)) (lf 129207314800843) (lf 136355080093864)) (node (node (lf 35736342732825) (lf 3375485) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288703129) (lf 17046683760) (lf 106115288703129) (lf 106115288703129)) (lf 6241820741) (lf 69826572574767))) (node (node (node (lf 756683911430455428) (lf 3416479) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 89462576903014139050622984) (lf 15704342535) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823216672799) (lf 139103053717661)) (node (node (lf 86321931657363) (lf 3424565) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 11274879016) (lf 4228259887) (lf 4228259887)) (lf 125907840311491) (lf 127558718357668)) (node (node (lf 981886983952621714) (lf 3490145) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 846777897163456660) (lf 15301640264) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 131407546245323)) (node (node (lf 6644097059) (lf 1089543) (lf 6644097059) (lf 6644097059)) (lf 1414164371814563866) (lf 14430027926) (lf 1144045712696983758))) (node (node (node (lf 918828892453732484) (lf 3162383) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 12214255633) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551833759) (lf 69825364451359)) (node (node (lf 47832447000599) (lf 3162431) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452263) (lf 117659824472116) (lf 16040452263) (lf 16040452263)) (lf 98531217821732469624815622) (lf 130857454854342)) (node (node (lf 14832345243) (lf 3359083) (lf 14832345243) (lf 14832345243)) (node (lf 105015642742935) (lf 119861129461846) (lf 105015642742935) (lf 105015642742935)) (lf 7449862223) (lf 68726792478797)) (node (node (lf 55528894341157) (lf 1089608) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504349) (lf 8120868937) (lf 811091)))) (node (node (node (node (lf 1335431) (lf 210015244632158) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 17046741118) (lf 56628003282983) (lf 56628003282983)) (lf 106115557138605) (lf 122610245001371)) (node (node (lf 401425) (lf 3293473) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 917521) (lf 129205167022243) (lf 129205167022243)) (lf 12953559225) (lf 761889)) (node (node (lf 88520954929301) (lf 3490121) (lf 88520954929301) (lf 88520954929301)) (node (lf 797232803100295312) (lf 138550679928886) (lf 797232803100295312) (lf 797232803100295312)) (lf 58829979623499) (lf 66527500738601)) (node (node (lf 10805829783) (lf 3506547) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023593) (lf 139653278580836) (lf 66524816023593) (lf 66524816023593)) (lf 6107603027) (lf 1067481769849749676))) (node (node (node (lf 188423) (lf 17047716032) (lf 188423) (lf 188423)) (node (lf 6715398561535624495238) (lf 589831) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356244511) (lf 6241820701)) (node (node (lf 10403111059) (lf 3522857) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 119856968712216) (lf 11611234469) (lf 11611234469)) (lf 1613893) (lf 59930162520101)) (node (node (lf 10404368998033204142098) (lf 3178841) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1387141674337476644) (lf 117660629778496) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 1053962173398221003) (lf 59930565173323)) (node (node (lf 106113677910173) (lf 3473789) (lf 106113677910173) (lf 106113677910173)) (lf 136901614280857) (lf 14765695124) (lf 69826438324303))) (node (node (node (lf 237573) (lf 3547567) (lf 237573) (lf 237573)) (node (lf 89464347826477860678582280) (lf 16643981319) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691405471) (lf 1135028616763637916)) (node (node (lf 117110136283283) (lf 3408183) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468971) (lf 125355600674856) (lf 7449468971) (lf 7449468971)) (lf 1026932878448541828) (lf 57731273482279)) (node (node (lf 4093878299) (lf 3309923) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579666835849238) (lf 16643981384) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906611405) (lf 130857723322570)) (node (node (lf 11476967587) (lf 10201636888) (lf 11476967587) (lf 11476967587)) (lf 103916399583387) (lf 5839167561) (lf 1144045712428351662))) (node (node (node (lf 253959) (lf 3293455) (lf 253959) (lf 253959)) (node (lf 8560118009301034107016) (lf 12885426193) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588751483038) (lf 122610245099679)) (node (node (lf 84023517546404981246148614) (lf 3375425) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 62125695688749) (lf 128654940913716) (lf 62125695688749) (lf 62125695688749)) (lf 127008023109831) (lf 130857387475110)) (node (node (lf 12684861589) (lf 3309933) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813353) (lf 14362214486) (lf 31339772813353) (lf 31339772813353)) (lf 13893198023) (lf 62129722662957)) (node (node (lf 99517145063587) (lf 14362386518) (lf 99517145063587) (lf 99517145063587)) (lf 35738221977645) (lf 991257) (lf 16712016057)))) (node (node (node (node (lf 1597603) (lf 1720444884026638398) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 10200743943) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472861) (lf 120960977551514)) (node (node (lf 1450129) (lf 3195173) (lf 1450129) (lf 1450129)) (node (lf 1053944579064422562) (lf 16912449553) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1597507) (lf 6913040483)) (node (node (lf 720660063086346376) (lf 3293515) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1499317) (lf 116560715481146) (lf 1499317) (lf 1499317)) (lf 12175328513094859710530) (lf 62129453998121)) (node (node (lf 12819095707) (lf 3408249) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297269) (lf 138553901154406) (lf 136901614297269) (lf 136901614297269)) (lf 5839151171) (lf 62129856929895))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 14362001415) (lf 1384489) (lf 1384489)) (lf 69823350956087) (lf 68725718556701)) (node (node (lf 29138736029715) (lf 3260715) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 10201464856) (lf 15906250925) (lf 15906250925)) (lf 55531042021443) (lf 13134550210374361710628)) (node (node (lf 120409073885339) (lf 3359067) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608667668) (lf 128655746220096) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241755211) (lf 61030076801067)) (node (node (lf 864779649745649808) (lf 3383707) (lf 864779649745649808) (lf 864779649745649808)) (lf 136901614182553) (lf 1761367) (lf 110621361574202983892762670))) (node (node (node (lf 630829) (lf 3227913) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 17046683655) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117047) (lf 6376087631)) (node (node (lf 117110136348821) (lf 3178809) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702699) (lf 136350717116456) (lf 11879702699) (lf 11879702699)) (lf 1630279) (lf 13208364209916567371814)) (node (node (lf 6241394717) (lf 3424613) (lf 6241394717) (lf 6241394717)) (node (lf 11437260579666835849238) (lf 119860995244116) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436465223) (lf 130857655943338)) (node (node (lf 1400995) (lf 12080685108) (lf 1400995) (lf 1400995)) (lf 12550758555) (lf 991319) (lf 62129856913457))) (node (node (node (lf 1302673) (lf 3227925) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 14227767313) (lf 58827831877675) (lf 58827831877675)) (lf 35738356260921) (lf 140202699579551)) (node (node (lf 118209782161559) (lf 3506497) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737416605737) (lf 139650057355316) (lf 35737416605737) (lf 35737416605737)) (lf 1035945575865442438) (lf 57731273498697)) (node (node (lf 1302559) (lf 3309935) (lf 1302559) (lf 1302559)) (node (lf 35737953558553) (lf 125358956118106) (lf 35737953558553) (lf 35737953558553)) (lf 16040714439) (lf 68726792429613)) (node (node (lf 99517413531813) (lf 15301910628) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311901) (lf 51133398278171) (lf 208915598770268))))))
set_option maxRecDepth 524288 in
private def p2476860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26ac48c44298962153426d4427885201a421349d1900626bc42c89bd17e1273605c810692df08bc13a441d883e10724aec55309a9234e4698913159e1c4c5a749138e3e1c4456b48d397222d5438c8adc919b19845c348078c96305a300c807135e21644b7898f0e8a18043f8485381ba0482427c8d319ba1fd22e1c31504ed12062238cc086ab10fc40c400186aa283400080e9005600a4013802501ee1be424089e9106220bc5088a151412214c4f0832713ca0fc419e88cd109e244c4f6858f0a1e137c2e185cf13e9214e1bb8c8713b1120637c838913b21ca439389fd140227b45048c6512ba257c4278851130626d45f78a11105628543d3858f0fd61204429439b80461ffa07bc3730ff1008e63889ae800333cc506835506e627743fc8cab0002272c67389e9004603dc1cd88831356237a011ca09105e28541b98cab13aa03a44e889cd0046321c4f6804f024603746764ce793ea28341aa837313ba1fe4677847d1956275407489d106fa27644f68a09190e339a65ac6cb101616d21aaccf306a922ce3328cf486ab33a44fa80e9141a173432d8cf9116627743fc86f90052009c0128cb519ee0cec4f488cb119a20bc42c884f142a282464389bd1162276440d835504a932d64fa80e91956173c26f86f90056009400089cb01ee220c41f89370bf2316c466884f122632d42874cf78052009c19d88cb119e216442889bd136a33da67cccab13aa22cc4ee80e90052009c1d583bd13c227a419d88cb119e216442889bd136a173467bc65b19ea28544158675142227e41fd8c6899eb10fc40d4935934624d2459c8b319e717744f64ceb876e1fe24b0c30504b122ce45989e919de32ac4ea83b7141220bc50a87f9190e33ac65589d5076e03a44e889cd004603744b04c878df21ca4393885313fa28041aa869f0f4e321c6324cf198a2256a459c9f5116633be18f89e099cf28546738ced8bd227c2670cce1140122ce23e8cab13aa0edc3fc80e913a222cc50a8ce719d727c4674c5e913d9339e1db80dd0b9a04842db867f02ea06fa4b0c04f024522ce21f86f900520094504885313b20c1412c88af1166216442889bd11f6206c348848a90a71be4394872713fa280463287a712c2206442989c499cb204c671c47d106d338663289fc91e321d44be88f099bf139436e4cb98ac232e266ec857135121e6189849c909b01f4426887899b70fc41e54cd9895e13ea66bc7bb102d22de42b88b699ab268c4594cd390363346638895a999f33344014c65805600a46324ccd97be233a665c7a719931a7c36e4cc78d3e1b82662c69f0f4e1bec36f4cc3845e1bc2660c665103532fe65988b09293205c6388948997b0bb40484cbb996e23e265cc563102d32de4d988cc996b163c5044cb393662572658cbff115d32be1dd87f8995b1ec437248d591aa26fc47b4cab8bea27b2654c851134122264d58888994f206c2b78818994b01f409b8871111726b44454ca38ee61bec6264ca1869a1b4264fc9a512d21b7a64ec4d300dd326e1f588029933234412a88b590a622d264bc7f1119626fc4c74c958ce6324e297862099231e440374c8f911626b44424c8d9006322e4cf89b1936626c2644cc711195321e4ae86df190b213c4b24c838cc2206a631cc631169320633b85d298ff1e743784c7d90ae234a20ec41d00dd31ee4cf8c799366233419d4c77876a1fe263acc2111a131ce4ce8c71937e26f2637c77313f931b64d089a3130931ae33a85d298d318a44014c6789c61b72632c69f0d7d318e4c489a498c327340118c5f86560ca401048a9933622a262ec3c911c321644704c5b8052009c19d491789be173a42ac855122d243e4cd890e985b30b44664c598b2e27c262bc88f117f25f445f4c5587e20cda629c37704320cec37088cb18a326fc4b14c4f89861afa626c69f0d79312e0bd86570a9e155c3ae4c498ef21dec0304c47937a270c42c8851119623dc46c8339090e04441ad4c4585960a12621c91913562412620c6cf0d9a155426a4c358afe30d261fc2970ebd30f635087630e8d30ee11487270de530e6350876b0e8930de4df896e986b0bc40484c3392c626fc4574c3185160f82617c95d185b26cc4cf4c2b91b625a64c4896898530cdc0f086d0984f11ac33f8828984b0f4c4084c23828e186a610c85312c1307e077835a983b08641ac4c1b8b962eea60cc6d10d961ca41034c178c9201ba60ac41517ed304e196832f0041304625b85b8981f02f42dc4c0d90e2302e030884390862192604c79f0dbd301e41e8010980b14c43ae4c038022018441e89ab10c530061ac899d17ff26fc46a4bfd8e1e1af2494c86f135624a25fdc4b10b692fe64b186dc97ef1e343c5806e97eb14bc5f9c6790c312fc6223881897df1dcc5f6c3fb10012fae29584b497d3087410f8be7802201f442089ad10e12f964218be390e201f25f0c7ff17bf21444da4bdd89621d5a5edc0ff0b9d2f6638187f497af08bc3794bd58e1e1fd25e9c1fd064a0d240108bd189a216e25e7c0dd0b712f361c68b0297972c0c5e4c39715912f1e2ef85f316952f1658285e316112f0e5e08b03071a2b925e0c37b07022ba25dfcbbd17262e7437d8baa977b2ef45c6870317212ef637e870f17352eee5dc85eb0bbe2d725dccb690baa2de25dbc02f016605ac0a4807f00dd) (q (ReplayFast.packedGroup 6 0x11ec6e7835b14f20dcc24e48518c462f4c5388859150a173407485cb013e02744e98a1d182612cc25786210b720f541ed8d6110a212745528a791bb710fc6e74dd9905e0f043fc4dd79a5a357454e8859150a17346e9807f143a35d44e64dcf99ba0dd46e74dd3950a357454e885900c6019c32c85cd0b96040c6b3806313a628740418dd309ea317a6eac7731996358c3ff4dd399b216e418f80e0922b268c48a4dd18d4e1ec46a24dcf936a34f41ad48dd920623726e6c9690db9372e3f988329b9301fc0318dc7817605226e2c7851b21317e4e98a1d18bd370e00e84f5020e174a6e0c69f0ee6301a67dc9d3143a33ea6dfc3b909392f4e031806717a6194a6dec4df0b952f4e5e98d5e9b6f07b419d4db598e6205a6d7cd8911f92f4e6da8bd3151a2a2442c806313a6019c405882b10622a9454c8a790cc2361c54285cd1b5e36dc2e584df1b762a4427a84d70b7202c408c8d61073e03826ddc6fb199634ec40d4d338f3a34ca6dccd3b102d36de6d785cb0ff21be426f8a890cc2020c033881b138627144d1898912ce261c6658a9109ea1b9c3938a7d0a661d5c5348a95060a1d8c6854db580c6019c32b4d7784521bc25e9c06300ce2f4c32b4d319aee34c45384db38e461bc25e9ca7d17a6369a6d8c4f50b9536be21f843914e236b61938a749b4f17cc54e4da58f4235ec68f4bd39b4a2a2454c8da7152a2f4c37c87230e5229f45488a690f3e163c4158831154a29e43308817060a36ae4e287eb1b1326244c34bd39b4a2164032806313a6287403387f91016194c3658d890de21b3412e81dd17a6081a6c4ca1d010633642e58d889b5317745424da7810201944e9808300ce1e143ac87570a66007c2588299064230626d2c08100ca018c4e98a1d0106019c6ae8a9d1016369c41587d70e461b2c3668da50ca61344299875d18260a626d3c081010620ac3ea4da58106019c00f81d70a661d726d1c2030e4a1b3a6d0c4391031367e3b18d9d8d421af26cdc7250d9521ce439807c929f25444a74d9980fe287406e80d7020d365e3b287fe9b1f00740a38d149b17163c53e485190b2020c040806700ca018c6c58d5f105620bc5508a99105229e432b86591b2e1e643e98a950eca188c0408a1d00ca274c1938c13065a0c84538829b14da0dd41f083fb0c2a20244da8851119e257c19c80bd1b1e2a3435085b9096e1aec3888a7c9b2f2a8442c8623143a019c03289d3064e304c1908a711b2229b41ba87610f360fec26888091b2b26d442888cf181e0ce26c9c5ef14f936462988c0507be18826c7c4d11b1b1b2c37384b49b172164311808301022874033806500c6274c4078aa1064e304c196832107aa20a45388a6d085e20bc54c8a9d0cae0dec310853109621f4c3cc89a1151a1b443658725040d216642c8d89950a361e2ee8a7c9aeb027404d83b71ae936161e9875c9b07299406e83af024d36061f888029afb08641ae49a197aa1dcc4d04d6398a226ba6b0c07f143a046405881069a6f26ec63e833690b334dc6b08d630cb6188c041807f0d0e18446ae8859153935ee3f28d6d937a34ae4df898090b329c45528aa11afa2a646b687f707760ec46bd89bd10b226bc3ff87610ee62a3469586cc9af729c40408a1d102e206c68f879d0f4e111c54a8a9114ea1bc461f82369adb2a645528aa10ff236043ff89af10b226f440d8d6d088e35ea6c0ca99010602043b087730eca2a3454a87231aff1f5c3ab4d7d94e22a9453c8cf5137a21644d7880307f60fac5368d7b864229d26bcc43107c612726bbc09d01360dcc1bd838714da29946bac0dd024d35ce01188029adf008c40b4d379ade2a746b08d63106a34dc6ab4d7193421fd26b7cd671ad629926b6c09f013a019403188171036347c3ce8431152a12743af83d3085935ae2fa8a7c9ad326c44a54d67813a026c6b2c0ff075604926b1cd4f010601fc32286869ac3018c03386750cae20ac6afca9d1abb17cc53e4d5b8f3e356635386dc9aaf17dc532491781d2245a691c4df1a45304605e8c109aab03a42e74d5383da31326a8c2410fcd353e6a48a809a9b1c8c3eb4d4b8ec21aea6a4c5e914f9351e063833a9a8b086436f4c8584321fc436f8c851321350e21f8cf51a830d6469fc9c31a7b268c46c4d3b938634e64d189669a6f027404d8d3581fe0e8c0924d31813a026c1b983931a6134ce3d08757152934c65328d2f81fe0492696c06700c61962695c06513a607641034d298432349e18282569a4b0c143f34d238f3a1b72690c3a912dd347e3d088169a3b191430c4d1b87c6204268ccc2f0d79345e11986f69a2b14d43104d138872320a480c09f01361be438b827714d1215e42b89009a231ec436e4d0f8cca205a5efcbdf12bd34362c787e49a17163c3f64d098f621b7a683c4c10d7534162cf883e9a0703bc680c43306b533fe3b0881099fb1dac4004cfb86460c940104cf98d421d8c38786ba908326b44204cf783661232606cc0d00f933ce15782a909192fe6272858f0fca26044df8bf899df1d343a385410a3933b60d6843d091533a6062833899cf0f942434be1871a0f9419b486390c601824d0cbe11341301e26186ba97cb2f94432483f907e301a66ec3fb100532ae0638338990f09fc14186090c0e04b4099851b0a2e300a60bcc750d79207621c881c9233) (ReplayFast.packedGroup 6 0x28c40104941948a008247aca1d0041021e0438020810b0214010404380860082020c041004100f601e802081130224010403f807e0082030c8f500c1004647a8010915b23d4456407d928e01f2424c9471091247e4a3891e912f251c44b4861928e2182434c97d10d1212e4be884a908f25f4423489b9336226a43bc99b10ed21164cd88449143266c45048879336221a43fc99b10fd217e4cd885e923726b448d48bb935a22ea44fc9ad113d21f64d6887c91df26ac47748b9935622e2452c9ab1149220e4d58882924f268c493493f9366264243ac9b310e9074e4d981d282cf26cc0b3493193662502471c9b311c524964df892490db26fc4364903937e24fa473c90311cd15c64a88570925f25444a1454b9312152a3f8c9990fe124b64cb87f0924f264c3f84925931e1fc2491c9950fe11ac64ac86b091372554358489992ae1ac22d3c92f0b4d224649885a690ef24b42d34571924e15c22a5c9250a9521d6491854a83a7226c0e9486d9132074a0b3c89102cd01f643b807c90d321d403e406190da0182433c86700c1212e43480608023212c008484990920042423c8470021211642280109b9b1bec6ea4c4786f2311a6e1c7a71c6d37063b98dcc99e31a7c6784be980722fa26a9c7051b81336600c8dc2907b00a441e4cad8d4e32b2622c7011aa503d601b80f48617025c1854309812e0c22186c097061906d604a81b4819b009c0664307812e0c1a0fac02903e907c601481f083e700a40f942238072088a110c0390441089601c822489d700ec27544ef807613ba276c03b09d9131e01584c6898b00ac26244cb8056132a264c02b0991012e012804a80930094024459181321642065c0270195273604f8e7492bb010c66c4595806625722c9c03f13990286050859289f3010c27c44fd808613f227fc04309fd13ee02184fa89b300cc26c404f807a013a070c0a10b2900be01780e081cb00bc07240e3805e038a073c02f01cd0c5e04f83168637027c18d431d813e0c720e0c09d0381070e04e81c2809b00f40264c35854631120dec09d037913760218c34820f00fc0834109807e0422085c03f021508de0208236821b00fc08644d58066135218cc09f063106fe04e81be8477010411d423d808208f211cc0410471136e01984da89af00cc26b420d80661372018c031041908260188208841700c410542078062081a720c02f1c8137a62a68de8885300cc214483d8d3e1aa4355801103e620f44d5889c9ceb0ad418c4e7383660e2c2434e7182f61964036842e9cdf14bc30c4e6d8a5e1d72735c4f70ded39a66b688189ccf14bc3ab45018a021f92732c52f0f861d5a731c7270ff1259e5a489670be62da24bac98912e93976100827692e31d4436648cf866e21c64d188ce90cb26cc4b847719cc21edc03e8871135a219472e87710ede0182657c7870eae15343654c498df21fe24b3c9670df232ba5f2c7ad0f5e312472c8be51cb921be437807c989339647308c489ab313946ac4e618c76397e20188029cbb20043ff8403080218e40304e5b85ba0b6c1ac4e59889e395e334881a98932f946244e55818a100c19c4e5382c60ce2435c061128e21aa728cca90fe9259e4b38e4f9c3a2da2726c765100138762f98b489af718a45af49878b1e35ec687494d930e26244a6496792ce38a2609ce1d0fc9259e60983bb169220bc4188b6d16ce2dac2c789670ff21c9c5b14e4b9a3e008c6cb4e3181d20d724b3c96716c226f639487f892cf1dcc3f289851302268c4df8967137a332c26f8e3098271e7451e89f3105e2db45b387a716c61c9c37784f51825392634f8b6091e323c403e484190820042421c30700c2210c462490993362422723c2cf059a0d62722c0bd0671241e4d689069c871d8c5b24e41816605ac07345638ac61fb271fcd6d0fcd38f631487fe9c771e744144e39843a1aac36f4e378f521eac03e88f108a138d63d8881692531644494807c9c671d945b24e31902e196c2e54e2f8376049a716c7fb106538ae33a88288bcf179c5594d2b8fca258e69589629c532d74713c5dd1691389655985f51691388e2fb8ab29c4314b425a4e1f8fce38764008e1b9362260a70cc7610fd91e563b087588f271e4c03687949c2f1af436086a3098938563898d249c27111c1e54e1197e22064707c4391605383603580690f2d11d60d181a70b9911ce23a808b08e5382e6bd8bf09c13259c4d18e0793862062702c64f0c9a01ba701c06b00da1092700c58f0f3e1c143b287e49bff2ca41f58b3e9883310401986ce9bfb0df46fdc43306b126464c887f09bf307e43664cbd808232f26fbc02f006616e26f5c1ed1bd6354a6faca59012137ce0d185d29be300746f7c01f066137b634f86a1173121be4d5886e9bd731d419b4de9896214d2678c6dd19e21aea6f3c02f006616ea6f2c82908b220ea4bdc9ab12f5378e3b587fe9bc3163c3b08ddf860a1fb26eec6fb0d75257e4d184b712be1aea499c9a31265375e53e85dd10a1374e4288bd30c8a17545404dcd8e221ffc5ef86bc9a5b268c4af485197a621443228d4e91b337344e248519ba629c45508a851aba2a7442c806500c6188c2e680e91a5a375c536885114ea10b446c8aa51bbe10cc6ee4ddf9b9e37764178a7891b329d46c089b513462364538809f013a020403f8813088e))) (q (q (ReplayFast.packedGroup 6 0x3ea6446888f108a22fc7cc82869acf29c45328d6715093e9e4f58bf71f3d3e963d38b3c98af04dc62b82869f473d7c3d38b409f432e443d08b8e9f3f2cfc3d08b409f3b0ef41d28aaa9f371f9c3f282fb1db13e662cc86ad124d3e5e0638e731f2b32ec19c4f9397ee3e4614787589f1f0f940d684869f1b0fbc7c5c0c906713e2600c801500813e1e19c815507953e1644588bb050e0f3405381369f071e243684f818fea1c845ac4f7f8eea16343f24f7d836a1a727b8c43907ca3dc27bdc7851bd13de60f68717109f213c19b4f7783da1b027bac8711ee70ce4791c0bd0b6d25164e488571382238c4e1887108720f94791464180c225143204ca585ae32927b8c339079612147398487014e054c17c80cd10fe21ca7b7c5791bd13db63d08bf08c6f239c4e446338c6e18cc6054f6b87223cfa7b4c7f50e422d227b3c7a717e1129e25384c698eb31d419d4f658b9e173427a84f10d0e022c11c4f638aba147a7b0c5990b3620fa7afcb3b0e462cf27aec5e916653d6e32d80e90b993d662d288449b4b1d8c2c78da49eaf163c3d087e49eab2a3c5258c0c9ea707b47a64f518e422d3a7a7c9cd13ee2b141d58b189e9b32cc65b86bf18220cea7a5c0ff0b993d262f98b5a9e8f1ab47a2c5a3127d36d66da87f49e871b3c36582c3040d3d0618284849e7f0fb479ec1e9066d3cee18289cc9e7316942d1813117cd3c6e79b858f1e362c4a79bcb33074a2c1279acba30b1e2d4a799c91910c53cc63918f250b1e2e6a713c5d51c4d3cbe6608e731e5b215c4e44f2b9d3e111c1bb8f2984323502793c30507121212792c72316a13c8e19c83cb1ce6121c0a980a7030204dc066887f11193c86223835a9e3f1a9c3d8893f1382205a78ec57f09f13c6e1d28b409e331c8c3774f17860a342a78ac4d109693c4e225844918193c46066884711013c3e42288bd050d3c360998c029e1721fc4334f0996e219745bf48f59512006400a801711e93c1e18289b29e0b131c008890a9e07240c61b8c870e8d3c0644388729dff0ca411c4efd9d3e3bee49f89c09df306d442588949def1a7c49f4ef595e219745774ef396ea1f045b94ef1912606d2644c4391406322440d4eef9236147a776ceed072e0e345634eed959a0e445744eeb9dd60e141c88ae49dd72b1c1bd8ac894070f945014ee79dce3ba6330866516dd3b9e5be865d17153b96146875a9dc716e425785ce9dc318a45c34edf8cfa19fc00c4edd88660fac2424edb8bbe2b4a76cc58d0b12303276bcb29167e10cc1e54ed596ea2ddc5b9879f0e8d3b4e588876b16193b462f98ace9d9f18a45c54ecd833606f2765c2310ded3b2658a8b2d1d3e2eca763c08f0af23b163af89d305313b0e2be857909693b06021803f0b9d3afe55f8abb1c022ac22bac57501413af60d9869c9d772afc6ef8aa69a131a9c6844eb98c522e0a754ce0f1d513ade21c84471605383e40d8e9f1c1d3abe7578ba90ed62e5a75ace9f1626347c5884eb38f3e1d12758c1a102913abe5d48ea7172d3ab66f68eab8ed61aea754cb1b19ea2c02753c6a10d753a067408ba30ed62e42009c01310b239fa752c9af18e23a6474e8e9f1d472aac750c5f516093a7e223881a9d3b2c7474dc5f515593a6656285f516b53a5e34085810d0e022c0d287d70dce173a74ac5810fae1a1604586888d031a1404686809d27022404286889d2306940844deb9bd63a3e2f985f7156137ae56085f516ad29766f58a5c9d1b06940864e8b869e0c8c104404f8136013a744c5b90b6e154c32b81751d0f013c0934e859d062b241bf8aa69d070e541be8aaa9d031d943b98b8e9cff134429885bb0eae274c30f8787176d39f62fb8ab89ceb298473a87730c522dfa73dc62916dd38de00f81df0a661d7a4d5c9ab1c6e1ffa73cca211cef195c2da4033806613445264a218b7205e42da485990b2190c5104e7594c238de40083f10c522bc26f5c5df0bee2ad26eac5df1331332e25884cd147929866c087ff0ee62bca52ecb790bc22b0252ccaef0bbe2bea52ac3f10ee628b4528cccd10012936198803f00820dc2524c61f147a291603581489483010c02086f6947b1d5c4e9879a947326fc3684a358e3a1fd2518c7590d9a26fe0ef89be945b07b462a4a298df62b62512c5b90b6e154c510c6110c8e274c0374a1d8a6214a43088a0789ae16d24d5c9ab0ffd280e1c489ff83da0cda4fbc43306fa12124f3cb0506520cac4ac49e389a2275e29884b493a71d5c15d875e939b06cc1ca848c937f0adc10349b388660df410c8359135b235424249ab8c522c8a4a6c69d129a1fb24d1c7011bd5266e37d8cca8043282c010499993ee266a4cbc9f3133126564f589969327278c4ca49919426264a4c7ca0f1321262650b898e92fb281c4c4495993de25f24abc9df12b125564eb895692a3280c4aa494793fe25424a1c9db128d25064f3894291eb27ec4a0403d93a623d2016c02d0079024616f89cc809f00b4027404d805a0132025c093009501260498048809700d40254049806a012200cc0190121005e00b8090802b0054048402194aa00824cdca410041266651e8020932f28d40104995945a00824c9ca5d0041264652c8020931f2984010498994a200824beca3900412566514802092af28840104955949a00824a8ca490041251e51280209287) (ReplayFast.packedGroup 6 0x290c5438b87200226d44d789b910e232a4638894f06721fd4264871d00ba18ec0ad8584a00310e459c8447161627ec2188d810c46177c2fb8b6f156e3ffe1d187709ffb18a43308d810046206a466c6351b0226bc63885eb119a206a7fdce4f0892112c1f886351b0217ac4da89af170e283452b8a9b10e2240c63886610b2e0cdc19c88170c0e249c0f180c30ad212b45f34ff9831202ac09b4ff78c4616da7fac35d16313fce10c86e29fe31a7c38086be9fdf062c2864fed82b20f2a7f5c079050d3dd658a8b4315823dd44944f87867a029c0664f75953a283c7a587710cee19cc22d8df498bb005c4c7476f962a1dbc560487787e236043118fe710363dd44e147b98cd20fc44008c5d1b0218e439f87b91096001401b8a2b111e0d6c09b88d711c60f2a39fc3f11f0d13be2fd83f109de1cfc2fd83f11b02200431c8c5d115a3f9c40d89c3138221c469e88e318b60ce41e58867014e143443f8189019a0d6c2fb8b1489df17ec1f884ef0e7f26d44d7887111c231c462d83371e7e0ce41e583c91982206440d81e3014e0b5c3348137111a223c43f88bf019a0a1c39f892710ee00247788fe98bee2a6a277c3510bf60fc46c088010c7231744568fe71036270c4e0894510e2238c62d83390796212c05e80a7110203342fb84ee9fcf1a2c6c04f879cc226d44d7887111c23e1a7f2ca7f13e217ec1f88fe51036270c4e088711a7a26c4471835b1b020f2c0c486390a193f9651d8a7f13e217ec33287b916ba3f8e4d88fc09e1739846668e549de3199c33483f10f7226d44d7887111c231c419c83cb0792206405f8ca48f73199c33483f11b02200431c8c5d181621ac5f189770f7220644e189c110e2238c28683ca8f730fc43dc82d70f5e0f243c088e510e228b2747cf0b0199385e32d86651e962b4a65cc0bd0679325e29484d698c31dcc70b4c03962a283c3b889298d622de244dc79d141e3d2c07f85cf06e20ca4195885900822e9427a87b1173922660f4833c8ee303fc2e7837106520cac2da84af00811dbe32d86651e962de23a1c3f110e20cdc0f18a2d06723cfc62d84490896360473088010c721434425886710c6220445c886f019a003405489270e720f3447389c9102e335c3b8889a8a2b112422583f10cce20544398be3108a302c7c285150ede1ab43a247398e720a1a39bcb0715663d2c5ae400f915a0fc400789b510e20ce405e89b9129e26bc6388ca908721124223844b0bf613bc3fa85f309921c7402e863b02b628dc2c2c5f30b0a1a7465c89288b0b196c5898bc71e963a3a277cb151686013c5ab8deb0bba0e8c5bc80ff024513262f98a3707e226d4438833703c628b419c8f3f18b626e44a789af18e223844db84490896132431c868b0a1a302c4318817079a2f8c45c87b7050d13262fb84390892112c2648c0b11262f8c0da866719721a72264c5f70872112422583f10992205c27785850f6e1a747c28ef089df21a45f188811f0a033405480a7124e1cfc1e644c98be617dc224844b07e2199c3478869109a2f8c440890b1f0a03343b7800d0152029c2648927079a1d0c2a5400f8892112c1f88d811cc220043118639115a003c4388ca918b60cdc79f8339145a078c605886b109602f448688810d161a542b885f7019a00340548927000a13bc5f145718b6e2da2277c7f50bbe17cc38584ef11321dc439b88170ae2271a456ca9b10c317cc53d400f801e1ad60878dea801f1ad40078e8f15811ad62ef86b18bba2d5a2d3c3371e7e0c2e0f18c02801f36043118439088e10c41f883c70616003c52b8a33147628ac7bc83a3148e0ca419580330b690c2e50689f113c23de44fe8c61049f13442da400f938623946c0863907e220047308449089617ec007868b102e1dc412783cd054e302c4358be3118225dc3d682870f02074464b8a2c849f205c21c8449088e112c1f8850d11a2232c45a8925061607a43bf82ad0b4e04dc005800d0d6a335c44c86b110c222b4112824e8d6b01f4439889910be1b6412745a7911a223c42f88a910d2335c12781cf04490c2e605886b1096229c4628be312ee223c66b87ad026e0c2c3c0800b03da1ad411282508a1b3cfc19c884b014e223c09b400f938623946c0863907e22004730844908961a2c40b87710a1a0f34153886b10962304143800b001e169a286c449088e112c0578137111a223c42f88a910ee21a4425800f19ae07a479f82ad044a234445a824f84a2093c286804a9fc326d44d78871124e23841e583c903a21cfc143805b03d204dc061833c98bb3cfc1538c5d11953f7e064833c9f5b199c334865b1f5a17ac56f4fad8c6a36044da88710b5217ec1f88bbb0bd617b452b8a9b15822f8c4458fdd06ee3eb27eecf8d0672030c09b4fdb92d2248a7ecc5eb1f653f5e3508af69fab2be43d38af49fa72bdc3d08af89fa31a9435188408b3316642cd88409f9f3c6427a8c409f9b1c8c5d68b9f1f971e9c7e4c2191f8f350440c4fc583b60a627e1c8cb196e31c4660881b16f6196c2e68fc101fe2c5a7e0c8d713820d6c7ad881a9f7f22c41284f9787ca3e5a7decb4708662c627ddc92512b61af27dcc329065626227dbcfb50466174c3398f889f6b08cc27b8f889f6717a45ab4fb18126025c12c4faf8252186a780c35b1cb63c0407a4fad9e962c527d5c4b70da1)) (q (ReplayFast.packedGroup 6 0x1dbc7cd876110220f8c7b9489b8e3e2cca3b7c6450f421dba35ac439088e10c41e38c030d6a196c3328815113620c458b8ac31eeb3d2c5bd489b955e40b470846b5902e226c3ce8df71eea2a845a28b17077a1ad45d686430c8e347c0378ba713a60cac194853114993dd66fb88170f3a20c47548a7916820eac68f8e7f8f4e2cfc7ff8b3c980710e422383c7021e226c32d8a49168a19144664a499062283e2fa8b58919b16dc81a861a9137205c3ce889b0c86375c323864514262c5c0378bad1a3e2e9c4e9832b065214c44c8489b902e1ad47548b411a3e1dbe59f832b065226542988ec90c3d1ad63ce8831175a2c5c68f8ba706560ca44c885859cfe14c4277ca4909db40ec30c44c9874a20c458b400f89923e042648adf0b0a1fec41a800f06ee2c541c78ac106e6283c1e384ef170e3ff421884ec89df132456f85850ff620d40078377071e0dcc23e84ef138226c46c086231ee913be2648adf0b0a1fec41a800f06ee0e3c3b78b1515820dcc40d88170862300c44d8928801f2b7c1f884ef001e2da446686351b0226bc4708c7107960f2440c8fad103513be56f83f10ff613bc5c38ee11ffa360422389b5162a21c419c80bd0d6a2b041d190029f5b0b5c7d644c98992393e1c88ed089933b442f58e4f0b0a13244e089b11b0218a480044c99da217ac2648e4e801f3fec7ec800e89931614264866120034014277c5a9001e1cfc2d4800f09dd13262d483f11ef23a7c40d800f099218a46c089b510e20ce405e9000a043162428f4f698da21ac64df875c8b0b16143588f691f033ecc5b44f69938632a481083910bd63da2358c5851f0240c43584fab91720a1a358c6b51582283c56f89c51b12270c48a8d3d10e20f1c41c8bab208e1ac45bc904f009e2d5c2c7905f162a111c1ac835b01d217342e784df0afa1a1c0cd811f017a0cec0f081ed048209145c987ed0a1e1d847d5505f874603fc82f8f64a09f283c56f837306ee413c58a505f892a0492512c62b144941765d286a11725416e05e8db6a0b310e482bc3e51ce541562f98b58a06340c4768504f9e9603fc7b285cf08ba410e2be8686a06340c42c24f818b0a270c654904315c22ec41c88f80a08716144e189151a7a21c4322904315be2eac8278b15088e0ddc1ad835901d22d5c2c7871f0bba2de42e785b70b6a137c05e84b70a1e091419d504f8b0a410c35a904f1581414e1c48944a09f40cc49446418a921902823c71f16ad410e8188ed0a06719142db80d30b6a379c07f85cf095e0ca40215031938632a41c887f50be640ca2c5c58b0ece1f92764d0350b6d289609686088b0b407c1e390311036205c21884390f3a16145d88a0f153a3b245a18bab1a3e1e9c5d28b9d144a2b041d18fff09db3d94494400d819a003405284ed0b8d3ffe3228fb71ed60cac1949043148128961e38ec9102e2eac3d38b9d1a3e2e9454e8a0f0f3a043c512904706560ca47ff8a40a08f043c52e4f6b8c8a186419583290a622902512ca250d020cac1948f6b14812896322832b06522904298861f206a28922c2c58510653b6e81a861e8b0b40c440b879d103610e42188e9f203e0f1c2c28ac9159a2b7468f87a715b62b642fb8aa70746411c7a58edaa08f276c8238f650d01411e4ed8a690c8a3edc19583291286410e76385310d1240ee0d0861e9fff13d42e9836d0ded3dae76384f50d0e06942e74585a03e40c440d8431102e3a7c1e38391208e17dc825871d0f5a20e43fa899f134e32dc4a78c5b1ed640ec34090510be637dc2c283ef1ffe298c8278a6e9fff10e4224844b08624064434889520863df45858ab70c463ffa2c2c3911d3e3de419c80bd0b093df676c8f7ca0a3273c50f8a2b209f0e8c7b2503b87221c743fa899f196e347c3228de70be616d42db80bd06720cec1f181ed10222d3c2aa903aa09b06d44348894a09717cc5aa5049846a1bda823d0311d3e17cc6f58bc7208b3d2c58250439db2302c0da86270d3940ee53e8b53083a40a281ac16b016600ba818d01f078e196c330903115be2ec45c38a0f153a191430c861b025240d440c903b207e2d0c5d587a1174a14a4298841d102240a45fb84d7208305ac2dd503f87ca39cc1e5903d91c623e281dc661170e19945bc865b0ede0ddc8179039996e3f0281ac65b0cc22e1c322861b0cca2de4223876f162a043c2e690350b6d40de0f68b94a06b040c0b5802ea063407c2f9903116b13006385821918021fd2818c5f30cc23b441c890310fea40ce38e8b54a063196c1e3899f196e2d34817c6451bce16d42db861b0c3202f40b580b3029212c42a68339011a01fc1f1853517ee2042816cf4b166d40ae55f8b131e962dda652c33907960f24061818d194940a63c288109ca70fbc72950278a92302a812c5eb160d408e3c286d099d30fbc67450218bd62b4280fcfd91c9d3ede07f837106520cac11a8a4d1f6e13d4640501d84f21d6280dc3f310020a9c1e45019889611245f150178872403a80acafb202717cc57550119982206c577865b1e95403e1f581b3090d40367a58fc115c9402e53680150032005c4ab50098bbe2df27b2c0ff06e20ca41958f65149935ee31a8d7aa00f0ce405e8ff71b0140162f98b4ca00716dc2dc85530cae013c0ba8126a00317cc2c2cb4f0b7213444f344c98892111c22585a907e2) (ReplayFast.packedGroup 6 0x215c17c8f2b142532961bb835a8c672f8c4348633112a3df217cc87116ce294c5048b4108720f941c48f8f090a0ce419b83cb07923cfc17c80a703c63ea47ee49eb8bf627ac6528669142610e41f28389060a206424287af0f4223ec47c887111c63cfc19c833707960f24053815503c6315a652c81b0872284e7ae8b3493d717ec5b38a53152e2d0455f843907ca0e2440d8cc11032329c32d8b771e962c4c7e08cb711c63e346524641871e19044f589c910ae3dd24f5c38f1426330440c879d0f4e3e4c43889eb07ca3e5c501833716ba2d8c5b081e11f471c8c7e74f9391f63dd682c89ea9ee30cac19489949ed71d5c4058618942710e44f5c5ed166919065b38b4108723e5a264c5a90992190452d8a11171219844f58b4508720f941c4881b138627044e4887111c6215c19b83391e7e0f241e59059090a078c096813305f233fa4f5c4c90c822e243308a13001e16a41e38bad141e2b0c1de89eb1386271c4388d3d129e013c5ac858f0bba2dec82f87f9162e111c1bb8fcd206e2b0c5088a9f1e7e0cec7b580bd06b6048c58b80ff1ca717745bd49eb801e13243208b89141e2b0c1de866114260f1c74f881b162e10c47b28ffa91370e3c6748f3f181519062d4800f106219044f589c31382272443888571ca6226c795c4391e4f0f94793489b8b5220c44e089c310e2272442b8e53138e253c4e28d891a7a2ce44f48a77155e198444d8eb716060ddc1ad83591e563cfc1078b3d009e2ccc2c7871f1ed607b41208f5f18fe1faa7b5c0e906760cdc05e80a507de047c06681ab11021a74313884a9137198469c887110620eac3fc86f91ee2013c599858f0fd61f947b58761017a3dd419e83e311363dee31188109137163c44d4f758df207b41208f5f0dc6139426f8bdb166d3dc61d587f914f23e8c0f6804f1666163c7b580bd01b60cf47d383e31022188c44dc5dd0d3a226c59b4f6b824603fc73fc5dd166d394e4718b8514a628245a0843907ca0e24243848506720cdc1e583c91e7e06c417c80a703c633fe066887b117220fc7a3828693d719040078831113227ac21c83e507120c1440d84850cb6198477388fb156e173469e8f4b01d20d6c58549eb801e20c432083c7167227ac557866110363aa421883ab1eca2ede59b8a498bba2cca44ccb851a262d0235ac4391035190600788310c82272442b9059180519061c788310c82206c40c8ca70cc219a45218a8716722e141f29059207e1ebc47d886910e2223c6748339017e04da320c8310872300a264c00f0b5217ec26486b51132270c4e089c5138e414c4388d3d1b12253c5a28a0f15860ef43208b1706ee0d6c07487f9009e3f34091905b172919065d688e314222a7c2fd85a91892394c5db9001009e2d642c78a490fca19041f78fec976f394c3fc8bad14261e743d087a7174e2e7c391804f16b20cac1948a491482188c66585b49493163c2ee869d16f6226e0d58d2e9133284454f8a5b0b52206c6608819194e196c3348b7b0b9a03a45078ac31e962c5c1bb835b1f823f0c5ff88e31e7e23dc7b88b45077a2eb462487f90f5e1e847e68be3172a22ec0f68f4d06761a947e88287014e0f3a35ac4c90bf6003c2d488310c8a1ad440c89c3138a414c69688711a7a36245a0889b14922abc2db85b5017a2264581837706b20cec19c824107c633fc3f34899896e0eac3fc8fad11320cf41f188110ec21b0c7bb8b3a94930f1c1c7810f0c8a16dc2da902f017a40d419d83390c3e07b41f1857916763dec40846b58c8a003c41885fb0b520f1c3ce8a490d6a2edc4e1905310e229e45578b0306ee16dc05e80db06723e9c68d4bb78c8a379c40d865b0c32186c2db85b50a9a12c481a80db01a62edc0a48065011a02147c98de88d6b1e743228de70bf616a41e38e7f20a62d0435a87a10f4e0eac59f8b3d0b6e1fe47b5872301b6034c50e8eb10c3d39fe322881b1982196c30c861b0b6e16d481a80d3096240cc19489989493003c4188a49180717d45994a498c8a17ec2d49053207e206c094876f8cb6186a35ac76f1681132600784310896111c22484390d6a270c4e289c710e236244a784c906e60e3c5248b1715862eb46248fff1806394e32d86651ee9300e7298c0307de0cf40b190309ca7092c73f4c03a002284454f8a5b1806394a800c3011cff40b43f54e53871e2b0c5a28a11153e296c1b98ed90fd61a7417a824b035612741f1833d017a013c0934c038bf616a431190010b6e02f41f64a49871e0dcc21c844b08620f1c418864513d23adc53b8a33155e2d0444d85b7017a29241f68899067a0f8c1f788110ec23e6a44cc24b0fd6163c59943ed87da2262524ca7913d61e743d08e7e8993003c35a89c7129e27146c489c111c6270c4388439088e300c5a28b1709922eb46248e530cb619945bd8a491e962b0a729c439168a2a7c52d8449089610c42fd85a9141e3ffc729900307de0ce4818c15b0d3a40b62c78b58a0073cfc62d8ed91efa3e6c3f5869d11260bd40d58c0b093a1d9c1f18339066e078c7c24e539e7e316c72990018c823e6a7ffcac3088e2c5c5508a1308620f1c3d38b9f1f6e3fee5bd8fd98bba2d62601c439089620c43228eb71682300c55783ab0b6e16d43fc80bd1f5b0ce419d83e303da20443618b3a9807191444d8a3314ee3cfc62d810f19d2)))) (q (q (q (ReplayFast.packedGroup 6 0x36246248a1b18c224f40a88ca50ec21d943b98a390b9617343fc8de715562c4458680fd01f21c8c0a48c950c4214c427d4de78ff217342e580ff020a040c55e8ab9029200bc3918c9512ba16e251ccb0916ea2dc41958329133200cc51c8c04994b1994624865b0fca163c558904516953186180877b0fcd286e0138029067924f6224884d127a25dc78987790bf21c7c3f249cf943e28ac7a58a3e9277111c21886651bee188c792868d0c7618e432d88bf102a199c80c8f1312763f0a45fca6314de3d2c54147818cd219841f8838f1e1613243c08fe7136a26bc43888e10672315479f83cb079202fc0f18137111e22fc63888190f5e1e841434781871e3c2c1f887810d1636044da89b7135e21c46c4897511c2316c19c8c551e7e02fc0f189cf13f717d451b49cf902a1124334866112ee145404b8c490fd5272e80c8f13113624ee180877b11a236243f44781888e0e3c785810f0cc2196c1f883a51bee28ac4f08a6f14e2233431186430c8e360403789b5136e26bc150887112ea238419c8c5500af02fc0f1851480130be41f8800f078e002402b878110ee24ec4e189c11a7a26c44718d811cc226ac31c86290ef627e45438ab710c622244e783cb1ff2272c6528b0a939718a44fd804f169a417c4e549cf8c522adc4fd83c70862111c4e74a0b8bba2d3249dc00f05f2002402b83c710363a7c218893b007600dc52190510c5228fc6c0859d136a24d42e3493b8f02205c3d6881b0892112c68f8e9f001e0be4004805710ee11f42d483f10fe624dc4da89af137221c44708903129e282c50d8a3102a721a480c893b1176246c63081532099318634e858f0b1a17e42ce89270c0e12b428f4a318132025434e4a1b88620f1c4fd8ab716163d9450ccb4d0bba2dba505c431078e18a44fd8ab7139f2c2c7b28b4d1397177473d4937878e360473089ab0c7218a43bd89f9150e3c4a43bcf9d077a111c7fe8ab68f03003c17c800900ae0f1c5058abf170a0ef47fe8431088e2c4c7b284cb9f2e2dda02bc3f1071e132402b8f93071e295440b87a71ef9090e3148d8080af11f41f88f931d3e17d479b4009801e16a417c83f1146224dc4e189c1138a34b44388915126a34e44d888e31b12360473088010c4618e4121877b0ee61e0402b803b13962864004803510ce242451b84cb0b1e1c7c287405787e220043bd87650ec2360431c86231cc2015c43b83c90b6e02f419e824d0496188c2db80bd067a078c01489cf0d2a1faa4e7c2790f3a1ebc14388c110d61d64549405787e220043bd8d810c46379c73084310896111c22480571e4a16dc4bb80bd06720cf4126824b0fd61eb43d38fac80af112422583f10b6e02f419c833d0052092c4bb824d0fd61eb43d3805692ef026476c478186e63e7422388768487282454b8abf077a16dc05e83ed06720cf4435824d048607b44bb8b910f0234243fc8723173524de1e3881b1d3e205c2188f9d126e273c50d8a1f14a628ac3d38a4b1f6e28dc547c5dd147d24de74f8f9d103611242258431102e11f43f983c71f4e347c3d687a718c2359c6fb8fad136a26bc4dc887111c2253c49b8a6314de2a3c7db8a82926f112422584310b520fc480c886f117624dc7ee863b1f9e054e02d815b02a60cf47f6c3cd03c60a1a7eec86f126e16a48268fc31f9f1a742c785f89f8737dc31186390b6e3c9405e83ed18153eb63fc8df707e2360473088010c4618e43bd87731e4a3d543918ab9161a1dc45b84f2593c227d43b889d498c33a7c7ce8fa71036205c3d687a71f5a24d44388d2d00af16a43fc86f91f9a40647e1890700ae01742ee8f25169e07b46304fcd8bba29ea7e1c7f90df2112422585a907e24064426887d122217747928b4f03da1dcc19e86bd0fde00327d6c8170f4e1eb440d844908960fc44da8d811cc2200431c877b0ee61fe47d689fd0e4628027d6cf550e463ea62ee8b4e9f4f205c3ce881b08623a7c1e38a9914162c4c55f8f9716ee3d2c3b88fb717361ec442c8ba29f2f17745aa4a3185f20fc41c78a311f27270c4e088711362401a752c0bd1fed28c600782f9102e1e7474f838f021e0fc41e384c914aa1e9c7c98eb5161a2c3c3918a310ec23a944004f93902e13243d3838f14aa0e947be4f858e461fe27bec5f50ff23c945a744c98bea2d5217cc2f9099233fe67f8ad09eeb0e2c7cb4cff8bd22b3a644c123024a25160b881be89930be457083c70992196c330866515aa2b4c32285cd0c3616dc0ce80b7206a036c0a444c98b520be40078ae110622b3421c8a2313b627641e3881b138627044e4887110ae416455384c915aa251456483ab159e17745698f4b1eca03fc2e78475208525161f2843911c60f2c099812d07920dd46a1833706720b4c0e682a519fd13264e4885720b22a9c1f284391382238c1e581290b5217ec32289450c3e16dc2da83750962034c564832912850be600784c905f2321e3208b6a93d70eac3fc48998b1e1e9c3f246418bd22d6217cc83105f21904509843907ca0e24182848511f623e447b887111c631c419c83371e7e0f2c40d8819194e05540f1818d0cc21ebc3d08a43150e3e145f1464196ce2e145298a09152e2d0444c86610b2e189421c83e513823224471893117220f24643860704f22e8c28887850eb90be62fd864113d6270c4e089c911c6) (ReplayFast.packedGroup 6 0xcdc0f183390b522a8c52f8a150b22169a319cae3154a27342468f4f158a06ac74345a787120f9419b81e303c20ce41828903124a18243038133095a1b342d388470df216342a08881129a16ae0d980cc8b2316a452f8a150b4a168c423888116b617d4066458596fa17745ad454790ae254a28ac5eb16d914362c685470fc9129e05280f4873b00241ce8bb287db0b3c12b439d80123d2217cc6450b6d09f606d85b683a3074439c424d874a1fe2007c871067100363bc87e48013002467f800905f2003456e8ffd14462764533800f1036330465388190cb619a456987af0f4e172c2e6887315b213d407488a90172250c0e2832904462b241b08be51362235a007c9d914ce0fc44e189c110e226c44718d811cc220041e583c92036188c31c87650ee6219c425886b1142223c460800f026e002c05381f30679003e03c82870b6e072465c400d801e00245118a6705f20fc43f9844b088e112421c8ac9159a0e9456e824d154e385c3fc800d0df236044da89b7135e21c46c48c71102e1eb43d3886f15b2230c46f8723073a2b3c56b8c550b1e1dcc0f783070fd90936004803280af163c56740338bea2b3a006cadd088e2b2421c8449089610c451189d914ce1fec1e386230c7218ec3148ad5001a27044e289b11b1220043bd87731e2625dc4358ad70f5a232418387eb06560ca401986f91e85003656e89db102e347c3ce8adb06560ca42c28a4c80130be40078009001a3ff41f88057049a196c33486670cca09f431a8d81136a26bc4d88d3d18e2206425383ed150622fc1bb8fc0894f00dc01c8a1f147e0d847a58a2a87db26bc47083c905ae0f2c4da8871143601f44348be31182223c7f0859b0b3204dc0f18fde84fb015c12686650cb63ff45af873706ee1cfc7f2424d87e2206c4e189c1138e21c44d888e3129e286c6c08e6110020f2c1e4901b126e18e431a8d7b0ec209e44338b6710fe1d943b98b6516c230143ae8529019207847c340c989aa1b4202bcffd07e2032440d824d0c6a015c129cccd1b0109361c781531e163ff44f88a3b1de103261c781531e160fc44e189c110e226c44718a1b00ae315479f8d8110020f2c1e48b6703c618e43b2886b0a1a23047f5400d887200345094057871e32aa006c447001a196c332805704a61cdc45f89cf088e196c332902b07e236044da8871135e23844db89751b12205413e824d01921dec180868f0fd103266c089af11c20fc422580c90cce40644458661018604dc1e689b510e2286c4db89750a2a07442d58926849b0cf4126824b0d1e17a43f58b5484fb0fc450d866118aa0ce479f8f8d03c6030c28a42538c6a1cda02bc3f1071e054c02b8a3b0c6a031c6c08225999a0ce20a9c5ed14fd015e1c78f0b0cc20fc40a98d81136a26dc4d7887112ea238450d8c5506723cfc02b4153871e3c2c40a86670c7218d434689f113962d9a006c44707e21ee47ce87431372253c49b800d0c5224ec4d78c71102e26d44388a1b1372253c48188e10872112422587f302a6165c2f48a25124e181c31988d9095a1cf402f8eef2031054e40b8871087211242258b671a3e1eb40a9400d92761d0c4dc894f126e26bc638881711c226d449a887119aa10e4224844708960fc4253805b00be07a41f6889b001a030c2f488d920322134439904d111624ac42f88a90d3a04dc0258591079a1e9c18087dd04fa0894129400d88721124223844b08620f1c54089f3160e2d9c5598b5f0f5a1e9c80c884d209a2d8c43e89110d3a3edc066858f16ba1684006489b8892111c2258431078e18d46bd8a8113e62c1c5b38ab30f5a1e9c80c884d16c621f44888fb7019a2d742d085dd0019129e3a189b9129e24dc4d78c71102e0fc44da88711436226c49e89f900ba032419e81e303da17a425388d92031129e49989070b32249c25385b093f3205c1f88871143610e4224844b0bd218ce46c863316a924f640b844708620f1c54089f3160e2d9c5598b5f0f4e2d8c7db8e28913718ec44d493b947617a451b493794fe18d451848d98f5a2d5244dc6390c6a3c4c3d68b668e87112422583f11b02398440086390c6a18a44f88a7f14762d9c3bd877312ee3c4c5b087ad102e270c4e28d390e86362462487f90fd61c8c5a4824916c621de27186e28f73111c1f8838f0f7226d44d7887118e228b419c8817018e2c1c5b38b61074a1e9c7c28b628f730e3c785844907e2360440086390c6a18a44f88a7f14762d9c3b2877b1e2621ac3d688c1102e270c4e0887111c631547f78fec80130be43fd8009106d1e063dd84e311b2335a004c00f05f20fc43fd80090cb619843c08ee715122e143dc8877156e3d2c7448b0b017a111c1bb903906711ee63308a87148627e43338669071e3c2c7788447102a24dc80c8b0b136a26dc1d288711b12312444d8f3f0ef23e6a3c0c6650cd219841f8878112761ee449e83771fce1cfc4da89af10e234f4470833906b60f2c05380f5191e3fe249ec6650cce19a4330865b07e222fc4e7868b1b0226d44d7887111c231c41e583c910321ebc3d0807d10d22304447893d026e016c0aa828703c60cf249ec00b014e0fb414347b98cca198432d8a09152e2afc5bb902b1e960ddc7f187b89277199433386690cb616a41f887f3078e10c422388151f3a40ac45f89cf127636044da89b710e2)) (q (ReplayFast.packedGroup 6 0x1e9c1f488170a021b746e68d39130a1a343f245018f4e0fa440b86fb0d3e1dcc280856b0a0e26144c18d2d13621aec3ff84a10b5e24342e084ea8b5f151448385af0989141e3d383e9102e15ac280803b10323cfc0c986fb0d3e1dcc4ef87e5109a244428386bb184226dc34687fe8a0f15ac250866509d50fa63d386fb0d3e1dcc4e189c1138a34b469c89b11b12313435d8c65198a0fa43ff880113be1f9c15781c70a8a0b340b28c0b10d62314451830717da07c2280c7a70df61a7c3b98507102e270c4e28d2d1b12140435d45078f4e3d943d386fb0ee63bc428387e49de300ec3d386fb0d3e1dcc4c28983130234b44d88c71189a1aec63287ff1002206415784c102ca3cfc6058ef09ecb1bec34f877313be26144c18d2d13621aec6a987ff096e29fc7a7c6230b693cfe3d386fb0ee60b641678cc512c61f9a792c67d0f9620a2785c19d020d3bc62b5819317c53bbe1ad82d906b93b6611783a904e502fe05f83389d130fec1c588ce993b16dc2dc817b193930263538c089d0f1c5c3fa4e75802e006401f4e1787223de26f3c5cf0afa25726cfc57f12b935a63358b709aa3165c3044c2d985a0ce2697c1c9054a0a1a68dc5d915a1335e0e581f2999b1dcc3f64cb98d52249a655c7730fc932964448ff8992f26bc48186069923239c4dd4c8f826604b40664c7d85fa12125f2c38b19552a2625784d694631c4c5184a39896615dc27c4a3183da367a516c8171a3e1e9c5cc4a1b99f2334468f4a179842248a4fcc0350072291c0f6825493bf026404b87ea93b711244e7c7af1031272e3c78c9092a73ec40f68a8a927b34b435e493793061f92495c99b16c52456353893e8fbb1d8c35d47958bb22cd2277c2f509390c7634b848685f70e5480b4249863a091457f8a6b144e27745638af909de196c33486670cca2bbc575871f0b1e245417d886f11be26d44db89af136234f46c48c7110321e743d087a715ee2bd42fa8aa92022403457285cb0b9a13d427b80e901fa03e41b0900b12ae092414987950fd90bee3d782fb0fb924563328aef0cb6111c5728f4b11fd237e46c863310c618e43bc87fe8c6718ec1fa880289df0c743fd8837048a2be43198aff158e2bac38f858f009e237c40d89c3138a34f469c8d8909de1f943b98af30bea2aa41de85dd15de1fe43918af5122a1b8c26f85cf01d203fc1b08ae4922b0ef4107821915ca03fc697849506e113be57c881b138226c457587fb078e1e743d087a715ee2bd42fa8aa9077a17a457687f90e46298473a86230b6e16d40698ccb192e13ba46fc24515fe0c7431987fb106e2be4575804f0b1e277c218844715ca0e9446f8817138e253c2ee8aef0bea2aa407f8d2f024606ac0dd832b0d3a039c311877091bf091457f844715ca10c418e86330ff620dc57c8aeb14da277c1e387a715ea177457788df11ff17d455448df874a3edc7b248d987e622fe3bd880087d333143b98d5118990c761228aff158e0f1c57e863310622ba457c8439060a0fa432d86610cca2bc4575871f0b1e0c743eecdab10310c7657c8aef10622bfc3ce87a115ee3dac29785310bea2aa47a584730b9a02e407e89572016077c0ee82f30eb20afc18e43e9958e2ba41828439103627144e389c91b12253c42b87b915520fa41b9837d15ca2bac38f858f009e342c3b087dd035634bc44dc5dd15dd1f7634e84890c46346a1f4c4391036272442b89c51b122b1c1828a6b144e2774242848b07d20f9c0d68aeb0e3e163c68587eb0ec21e743d787a10f4e1eb457b8af517c61d6460589bf0eea2bcc39186cc8f730e540d9848a84271aac10986de8e8716d439fc4b10d17153426b4633848a40521ced0350b7509160048245073916462ee8b7c848b2b8c122804f16b617a45b68389168e2ebc1c78ac506ee2c641b98b5b0b1e285c2ee8b7d1e9634bc32d81ab092a1dc43118d81048f35a434e424595c609145cb8a55175d09165718f4917660fc45528a17048a232c63e8bff1376360440086231d9e18d43b08b6d16b617742db85f516fa16d456284d109a6034c06d898900de07ec3668723175e2e843b28ba9051e1d747dc852f163213ec10c8e310b9d091639b83f1067202f462a8ae316b6164432d868f0d1617d42ee85b91b022b145be84b7136a3d2c2e68d3d122a172c58c80e909be0d7412382450a1d164602787fb106e3d245d983f1067202f45ad8baf0b1e17d47fb8ac51b020ef409389b90356253c34e439d80122ed41ce859115c620c45a38baf060a0e241f28633196e23e4348848c8c6716445718831168e2ebc182838907ca0ce419b80bd0d1e18cc47d8d3d122a1cdc32d8ae305f216e477384b70b9617345ad84df01d21c7c2878e99048a3d2c7fa459195c620c45a38baf060a0e241f28aa3142a16445cb81ed14061c4c4688cb71b1222d447c825913ee27342468f4f008a2c6456281ab036234bc5be869b0bba1fb402587750eee1ce642f88668b23164439bcb6d0b4f17a45ad459195c620c45a38baf060a0e241f28591196e23e44fb89cd091a3d3c58c8ac50356013c5ad81250bba03fc5be459195c620c45a38baf060a0e241f28aa314be285419c8337017a078c17c8b8b0b6e188c405863311f223dc47f88e31262253c2c881b1025a0304512869d0796168c2c48435086e2f9a2c8c38907ca) (ReplayFast.packedGroup 6 0x2a543ac8811069a10447e2826ca2531acc89385ed1501449e53e8da91b33375c04f809b0102019403385b50b6e135c00f84af0b9e35846cc87f900624496393823d04d929b605e833901ba29b2665c4d11995448e3eb8758a24318fc401511f813a026c0318127024a02c40734f9385fa3e4a88ec77b06061f9a77fceff06e1258638f8047072a25826e4c61b0642372288dc0bb1b920cb401e456f87d620022b0c5610ade1f9288cc1e11899445e21f8c1ea22b14c430c4bd78e4a2f5a889c305091944463b087db10220f8c2424bd38c8a2f4a3b5c76b0d79443e1fd8338a1fb1dcc87e86baa21b34e436e510b92d227146875109a0fa121a883c6351b2d301e3888c06a20b1c146865103828e187a880ce010c6a260c4d88d96a1ff163c26187e5120e1aea87ecc21136e1ffa87dc93f11ae307a87cc59d1df6423a87bc1dd046d43d604e809b00fe43ce093812501620432878c61911e943be06e85b6a1db1e1c26787570afe12d2875c7250f35305e20f8bf68e331c640f68c17140543a63b187448d172f7434550e796022cc46e88b28a1cb05e42ca903d803a038a4fbc43313ee40f41e4440f852e1d72206c40d081e01ba871c32d065e264a870c7c91051437e16789cea1bb1c9c63b43f58ffe200c3bc83f510c5436e09f817c938f24bc4e350d985e211ec04687d4980f1d8c60350d78aae05ec0374f598b463d6286ac22d0de1434e3be8d06a1a329c400b80150032264a867c1a5020d433619183251d81061e40c8ca7030e0b445f150cb864a0c8c520831f06423b142a884b109661bdc11b8da30f35432601580290d81431e35b8336985f2f546178cf89f6f3edc30d50c586ea0d62861c79f15ed43065bb8b211e4e2cda85fd0bb06b20d6c10c80ef157542f65638af515ca2be45748f0715cd42ee60e8b729f270c0c60649ef93de3e4a73ac9ef1ce9272e4f789ca9f4f27bc7d34c9d93de327250bc9ef142d1dc64f787709f6b27bc7da4f8993de3e22043c9ef010d3a4e4f78e9290b327bc42c408593de021201fc9ef007d29364f78a4c811327bc044404193de0102021c9ef008529064f78a409c0b27bc702441d93de1072403c9ef100d30664f78c1880df27bc0374bf793de2fda60ac9ef182942e60bd816f07c13df61bb8f7ca16f155426b50b58cd6205a859cec1216342bc4cc4ec193de3b02857c5dd12b142b62a68532a06705b40a44c9f93de20b4418898f083602140448c9f102240cc34390a5931e27bc01f8043214942ae15b8298993f20b44c48831193e263a852c5d31ba940ce32285eb132d213e1bd884e993f27bc852897d10261d840438089007a0c8418f89411326111c64f89cb128e00843ea86a10e1e1e84520881912a2270c6968d390d7634442818958993f27bc1908941063e264c2238813214a25f43b08041010e00b404480210faa38343d08a41103225444e189c50d4e1c0c64f8ca91b12250c5ec87e7040640ca854c58f1c154296852834313de202c76085b7214f26642ea8996a14b27bc01e8bf7214a036406f89550bda265a852c9ef007e00b47608123214725644cc85e512a942864f78ec11ba9427e0e68222a13b0fec404509b83ce0cea84cc3a106e1094e1298c54a0231f1480850978cee1732478c4fb0ba5114e4788452a12b0f944d1506987d2008211cc23905de41a2849c7b11031424617a8484a11f19ac40d4ed98e4e3b62846c619211716043ab50898f8e19e44144187830a061c40d50878dda174a842c9630fd5420e18283fb1c3d4206242907f900241f64d888f885b30b641668484a0f718b44015079860a41de2c787eaa0b703a482d4f3d87ee3cf283ac3f7066e41ce1548484a0e318d46c0506f823e3eb42e647398e720122836c8a103e541ae47c89b119b941a61738758a0cf0a543af506585e211e2831c24120c30fec242505f86ea10f4079835a9f170fe47c5505b8356047a673c3750866339a829c7a1103141460938197832e0432827c7731011411e0f68dc0a08b08944005043846e1bda0c8c44f06b6064440d48bf880222fa81fc44f01da0d6a81dc4a30a3940e61de811ca06f24944ce4c9f84320e1464f8a34a0670bd41b9826ca0631e7c3538c849f1f10dc7c7502f8896395a338c7ad0ce2207a816c48b02ba1212815c7ad0cce205a2ccc1e70b31406e3ce82f2a03308ac22d8370a02f07bc1fb8336a0230a543ac500d887e0d62803c71703da346668c87f4a007069c0d083e09ec33d8444e81f0a00303f40df4fff8d461a9441f4df784e609dc170831893e7164c04684fa93df27bc6fb85e913e53fd618289f69fdf13946ad4fed83da3fae1828fe7919e23ec2424fe5824e048c7f0c197037d3f7e3b980209fbb24944d74fcf837e06547d6861a9f871f0c7624fb78af2187a7d6c19b037d36760f78d9c9f4f1e243c3806e9f3b139c2748be69f271084211806e8fe323743f84f8d827e187a7c3c9650dbd3df637d869f188a268c10c895b07f631445ff86df06ba370e1ac818f1b853de61f58f069ed71f9463687f49ecb0b4c0e682849e7f080c3664ef1860a1c743f54dcd87f60e240f688ce942f02d4196804292231c4c35087a10d76243670a89079966260a346c3ff035e12322e0c35b1dde10f443745af8a7a1312283ca170d751406200877f10010fa63b9869f0df6))) (q (q (ReplayFast.packedGroup 6 0x2e72041c03d1979020600b8f88807b00f453e407f840e1b42033c44706b101961fd806386ea0cda01ec067013a01fc040912717a620e44088245151a2144268809d00ca018c2fa85b714ca034c6ba803d065a1092040c067013a20da033d127048a2a3442884d100fe026c54a8081010625746d48dd70106019c2db85cb016a19d401e88211c6d0206428808100ca1f045ee8a0681372a6434c8aa11056369a03fcda71ace2a5403280670f321d8454c858f10a2091454680810106375c41587d5152201940338d670f3220ac5528a99048a2a3442884d11ace2a5436186c90ec2027453c809f0136020403f808319f6317c8058a71150a0dd467a8d43138a083c6c482711ac229a2548c4d5095e2a4204ec06500ce369c04e8d6710621e6204ecda71532027454a912f0d331d9434c409d9ba636b40408065010602743eb8a078eb2077c01e832f053102766e98dad048a2a346d387230d9a20c404f809d010201fc032806319f6317c0ec8207007a0eec197842d140d2a4678c8a910e0a36626e9c245151a214426891269b5b20bc6d34d998d4e2a643cf808100fe020c55287e5130626044328c710e8a347c288865b0cc243c26c9c58f0e0a1e7c6958fee90a321446d44d83930a377a6bcc6651a3d359e1228a8d0ec21e146b34d6b81fe0e8c77f4c99808e32646a348518b7e21442da91269acf1a645504d618e3e3d5a6aec3f12089353e063837906712a761f58ff48d33353c6ae8a9d14fa1a6489b8245151a357e3948d349a6f0fec69b4d4987e2200269ac3bf0ff11a66534869914fa1c7c54c4a859bae196c3328a850b6e1fe46b085cc94eb10fc86246999abe29a453e8699226d29461078c7e8d332a64041808100fe35d4805810f048a2a3453e809d0136163c34c8a79105e0ef4552812501d21fe43918a910f4e1f944c389851ace34f41bb8d7c8d33377c1a3c98313622fb2122cdd714a234d41a382450ec220448968aa0848b1a6452883231a6a0d246a48a69064229d45388245154a357c415882f15422a6453c83eb0ade41f47fa4d5789663b1269acd6b14ca357c52883b7013a026c0934a51848a2a946af882b1abe09145528aa1105e2a6453c87730106020403f900b0d3229c4359806506ea0fec69a8a75065a00c46a48a6903da294419b4d499abe35ac532809f013602041df912504ed34d61fd869914e20dd46af8d6b14ca027c04d80810ade26d44388a03066e29a40f083bf04ee09b439381dd04791a666af8d6b14ca091455286b3013e026c040807f00ca020c41783ab063e0ca453c900b006234d41b6826d14d21a6443889b51abe0914552882b15422fbc54c4d359ad6299404e809b024908260eb820886130a5c3ac42cf890e123416783089a6324c43034a81898618d487e4a6d8d4a071c35e4901803e13e234cc08100fe020c18f83272016280c53a4245848a2a746ab8901133a2ffc4cf8cb70106020403f8d492016091454e869914f2027404d85eb0bbe375c5408a851a6a34c45388a6d077229a40f68f23067529b604f809d0136049409380e914da35e41ad49018106020403f8d492016091454e85f714ca24042f587f50bbe2a046988a84920335241228a9d0d3229e435980650df21c5c53483b91ba624026a4c245153a1a6453c8d491502027404d85f71b0535261228d931539281e23d849c848b29f46a48a811bae1a6453c86b300c6019c88f8a070b6e20c489c8aa1153200bc89687111b3216fc041808100fe402c40983bd0ff243d439382451b593666041808100fe402c03386b31bae281c04e809b00c62a142db85b5017a00bc25b810f1a6a359c6cc8a6903da3ddc63ac37718e944e653e8d49150235d489bc5f514c9447e88f8a90940f00745035135803a00ba898cd3b103d447e34c8a79223e44be4188aa0a23f0fa454c511b9ae620626c3c6350ffd1a6634c8d871abd444665b833e9b0f361c1a88d6b1acd374e89880309b931a7c36f4d8b872e3a1a612c77710c523d621f869f0e02086470486de8d33447c53486990e262a6234cca9911ea447c53483050d3223f46c48d8b0fd51a6688f8a69060a23d434c8dd314e20df421f848507c620443b0913691eb447c5348a990e261a64538911f14d20df447a89c910ae27146c48dd3087e2a641829111225d23d634c8dd314e2020403f8083225623d461286a119ea2a5432d86190c3614c488d4c2594e21a643ce8dd315321e8454a8dc90d32374c88f8a690102204c03f8083201609240f68a75226a30943ac513594d22a6438983050ec21af46598983225f342c53e4dc980fe0204041912b1b9223d234ccaa10d3244b63b98a988d33447c5348a71087e1a6454a8a991a671e8489b469980fe02040418a71154244cc47a9135223e29a41be843f15321c4c6eb91370f3a34cc3ac8531225a44bc18289c1138a27244d88d8910ae1ffc6ef8699091544de7348e14a26b1acc03280670f35372667a865b1b91447e88f8a98a26718a41cd912aa263027c04d827703aa09d2897c61b0cb633d2896c07f00c644b400d8297029144b60408065007a051c14c512b8cc233d2894c4b309f5449e2f48a80a23f11f4409883908fa204c359809f013a026c04080650106375c8938a81225229941df8127223e31dc41b86f90e4e29f454887d70f4e1a7c87f87610ec6) (ReplayFast.packedGroup 6 0x48b6221844517c548ae10183ad069d48a64328964a3bf005c8ef52279f6e37a430f52258f8220a2911c4b71e9d488619183250085487e2c79180a43b08a48f3521b8dde1bdc3928236a4330c9419191eea42f2f3c06e85b70aa638144f7921583fe0d3a909c5cb0b9a13dc07e8e748e7306c40d98738a27b44f424552118e4a1bc2786c12d1e193d061cb8f40a41f0bb411b520d81b6482e406817ca4130cac19490b2a40f28c43b1890ca40b41f479352038466480633f867d104202741958235065247bc37b4233865608cc41491ed065247bc2e9423388da11bc411823323a2027404491c306df0dbc37b51ff87e235248fecc9107950e8e07f83a306e147ee1f88e4ca3f316e4510802ea3ef03fc7a583a723eb3b7c8f9c22b06e1470e00c84f1238547c607d8370a3df13d402151ed820a47128f5c5f10bde2ac28f4c3fb090d479e39286f2a3cb3d344cf51e389ea1bda8f0c4b51d8614da8efc015003226228eec1030ba5476e3e287c31ce947664508866a3af14c48b651d587d61d948e9c3051c3d474627a84f7002a010a119c233002e1f2c73551cf8032005400b8998a3770fac80791bb11f1473613a8273057a0c628e5c7c71051472626985b4a38f26c471e4c8b9916326a8e2c7cb0f9a39d28e1cedf0ba547062338828830f071c16982a5030d25264a4869ca37f07740ec8270882f106420b806ea29f16dc2da81770aaa01ba830c61b0c3204fc294806ea04f0fec16c8485066e41d412081878446453c0f9415f87f623ec4da89c320c2121c5f68cdd055a061c0af902687330e64557838115550e661cc8387160536e63d88db91a1146f63c387231e321bc48b181db0ebd46ee4d88c68a3730c143dc4fab88663eaa149c293002d46de27c8a64a36b267c3fa44098812101c03751b3902246c620a91af882601ba8d6c51718193c763788f1d0de541ce1579072a3570df4108900ca3530f748b34c17982e2b5c3858b8c982f1bf438b8ad8807b00f460b50d7807a435a4f7c03d13dd272e01e89ca9f4f00f47d34c9d807a32727dac03d1f69005e01e8016802b00f400a4019807a006276fc03d1dbd381601e8e04883b00f420e4807807a201a026c03d0099137601e84dc80df00f40374bf7807a2fda60ac03d1829469e01e8081002a006400b80430de9469634f86fd0d75468e01e86470c8601ba8d0c0dd233f05d42db519d871a2f6281bc38d206e2f623b5c6a10ed5466e1c580be98bb00f400c8c5c9beb00f433c867b1be9466601e91990cfe19f400a5199807a19fc33e80171dbe263a8cbc03d1c0a1e628cac5550aae16ea8c9cbaf087e2d028c8cbff06b9463e182825719aa23ec54e4fab87023eac3fa518d9ab630ac1ad440d807a10328c5c2c505860d3a8c4d07d0add461e06c83af1d15461601e8bf70eb1460e01e806f100e149430c51818eca365c8bfce1b0fc945f63108c6b0c3245ee0b790c2a2f302c408351778de61bbc8bac2ef046d45ce40f8d3b1b9144c63d39131198945c6321861ea2df10fc40f4d198e1e34628b6c75d0eae0bac14c516b807a005c00a8019128145a643e8884a2cf0ba414c51578776398c57a882f15fe2be44de883122ad459610c870d0dc1458e2bb84b30a65458639386f0a2bf1f3441450c3833a430a8aec76515ed456e0d185cca2b31ec457b515795e60fa457e5155870e2b928a9c3eb20f545462c487e4a29f229444e514d843208740f8514b87fa0c0c242514983e221244514fab9352215c4ce8bff133e238c4d883eb193615bc46c835907960f242a481590eca218c16c81cd1f5504060808084a28f111c1b051459ade1ffa8a1c24915cd45061f48af8a27f1754576513d835a25da89dc5e915d544e66b78de2a26f1ec4678512f8ade008c35a4eab8d423aaa896c54f0a6944a61ba8d00a24f3f743ff512596562c945658b2714e62c045178da8a23f2c940f68acaa22f0dd41c48ac8a1ff2ba457383eb217943d60d18470a1e3188430c816f029143b60348658a1d32cac3b98b24a18702dc0a450ab95d22b945548ae7212b0dfc219900ea09b1bfc37d8b549ceb00f400a8e749fdb1a7c7f64ddd8d3e3772818c5ed157540662f68abea00f2be48618af49fdb1b7438086fb15b93f6e5b38fc58bd22d527cec5e916a13e2621486210c3205bc2a986589efb03f42e64f579fb6356a7aac46308d62d141f28b2e9e7b00f400b8019002a2642785c7610eae3a02763c2e304e93ab65b88b3716ee2b4c1fd87730712268a6ebc2ef0101374e2f68ab4810300f40404dad9af61ffa6d4c7731ef9369e1998cfa9b3b1c1c8184d99847e301a488c7631221002619980089aeb0dfc88b4d678e663ab2688c379183d1f463b68d9c8f9f00f40b5806e8cab1f3c04787d08ca31944035865499f708fc1244cbd8e2243fa62fc3891fd9301e409824897a71dcc70f4a818e222a02552c03b1f392a8619982488013204c00445218a4243b254cc391200d2a5604a904c940328047aa4a918d4243a2546c38921292a161c48f3c94fb16047634a798d4e3442538c7051fdd29a63508c0694cb1f0437b45af87424062153c4a30b5d074615381d0940f0b9c7e248518aee44a20ebc1d721551a6605b8f0a848b00f400b80150032254204fc03d002e005400c8994813b00f400a8019002e290204dcadf045e)) (q (ReplayFast.packedGroup 6 0x4c949a9847b010e023c6f482e305d2187409e933b00dd4d4e992935308b64c94981929aa6671e849995353a61a4a6a99dc48f058d4c5699d929aa603429c23b8a450d8e4c0498a87230e524c84992847b011e37a41d8848f26854d469a5881b1386270469c89b1269a4d3e5d38b17173e3744570534d900618d45b28e4d16cd4d2e5d48bb516da2d6c5d7910117414d164cf899d136231c440d931796624c5c5da5315a14e4c04522924f08624c5432d9345268e4d2637c9015266e206c4e189c51952362496b932d96d22e949968bb0a5af4b5c3fa837b24754d1e32d86f90e4a4a64939899d049231c440d8b30a68b429c992930108f6023c6f48477148a1b1c247849126870d3c955861ea66f3d245d9531f8b964a6a873cb2721ce2b2a980c47708b6429c9928a45249e4cdc391872926024c7c18f92a8a63f116c3398f3d063e4c7a980c723063e4c04954534181c2160a99bc477264a493c99b930d17754ce63ea809ca66f4cdc5dd5331a6622cba7e9cfd315fd4cde9928477249e116c99b9301a6024ce299fc54d09621352980c5cd2602172a99ecb270f4e2caa99dcf4b1bd54ce673a895d0ba54cde99291d10b954cce4cf899d136231c440c8b31262f2ea45d791fb15fd429e23b8a45249e429c2699227264a4aac23b845f148a1b1c92780bb0662105c248834ea14f118485350bb961242ec56950a7a64a4c5433c8675003200548534477a64a4c5c2398477011e37a499988110c3e05b419581489ddb3bb43fa533587962cb2999d317106d4cc60048afca65f2c840048aeea65b2d5c5ce910117554cae69d8a78a62f209498b5329a2022d02993cb3716662cf45388b40a64b02346f492b2a6470f941e55321a53a4c7e98d931d00122c7c5948b1d164e4404595531d95f22bd45758af722022bb298dc24916614c660478470a62f493c98ac61b0c3202ec9884a45948a4c4e1ed9226a62337a42588088a4cf2ed49338baea23f447c573530f969e2e3c56b8d6117214c3622d9304a2b3456457a530b96320dec57f530989ca33c2983c5f3169d4c163398019002a3b0297ed2fd0b6d4c0e2e685cb1cea4c0608184f100854bfe5958d5d15f14bf69559226a5f72d4c97cc5f515794bde977861ca5eb12bc27c52f3974e1ec45cf52f1969e2dc42f28ab8a5b33a045d18b2b17222d0496c876a948b2914913819f25df4aac2db52ed98e2206a975cb5325d317745ba52e79d823a4a972c72720854b8e00a8020948b291421483db0c3d2f3610c8c0897832f0458a837516852f065e08bcca5a717ac5d94a4588524acc96944db8c3e006400a8a4509b54b861248b1ea5bf2e5c5b68ba916b62ed45d786a115014b768198810a5a710a4969861ea55702cc9554109816e04249558126a4f7493439b881b1386270469689b10fba3a0493d47dd972a2e9c3ee8baca5b73a0440052d997be15ba96bc5eb16d54b565a985ef16c93abe7578bb4a5a71364106801d14894b462f58b60885701ac036842aa49f0cb492752cf9a5a1aea958cb3b07f62bca927d24f25964ac400b52cd9636420c565529196062c045888ac907d64a42965c1a7033e186a958d2b525614b261828b3aa587116c41b52b1a562022c00d92c2a58f2d64962c5f515854b0e2db92ab244d4afe74092bf1729334e66986c1164a2e445868b8f169e1e8485452c18bea2b12958c32d25614afe5d387631759176e2ed8ac0a57b2b5c5c68b8f161a424c95dcd3b1ba124465cd8b9912222cf295cc24924e62cb295bc81b1032496c3d3925ea56b0bc41748758a563007c26a806b0a9a4ac4959c1a7033e1872958c01b0292187a957d29d255b09245988b25164e0fa459552ab82d60522954c729254f0924952cb1d2547177459052a195de4a7e2ee8aeaa53b0924597529b978e24a294cc2491659493e927832d011a006c7db814902d616da94bc9631c014a5657a8aef15ee29c4575527583ba1bda927c01f249e1b1c93a852301914a4e56c8b27167a3c9c57a5291860a1e7c3b28e1ea51f048c092817101cd4a3635386dea5172c9c59e8af520ae2aea944cb2b16822be47ba8abea50f2d943538b62a50b117c41d5275865a023c0469275065211ea941cb1d16421794556528196ca36e45b1527f883a204293ecbb5174e36e45cf5275a49e1b1c196808d003e006c93a814900d6032293dc6bb0ffe49e631a8b60a4ef123c40852758cf21872939ceeb0fe949c640c8b8f0f622e32937c2191b7149b67fd926ba49a3a0489b9267145a270c6968d390d762e3c934cb71171a29c45a7526796b62ea45d08eaf120e380289bce81175e2e6c5d18b9116ee494c89b5265976a19945bd5263a4be0fa4930c66516e1497e3328b72a4bb2a8c52f8ae3172e2e8457f8da91631496e5d7866516ed49469288b7ca4b32ebc5cd8db91745495e5ac8b7b0bca2b0a92acebf1579494e5cd84e516a949465ad85e51589493e00f84d8a49b37b45c786a71719492e3328b78a493334435d52478f42261a922cb770bbe2eaa921c811081620e2920c5ed157148fe5d68bb517622e9c50d8b94a47b28c45684dd39ba617542f08ab29ba7374c5ae523b960a2c4c5888e01161d48e61909034a46f2fa41ac5069a0d2251a91ac19d016e0432919c6470b6d10b6035806d085948c609389bd009d48be0f6838904a9) (ReplayFast.packedGroup 6 0x4c3439187290192013c32385b30c8a468c9b1936f1eaa118c73692b89eab10c423890f5084e0c6c0cc82c7023e09e487f90bf26c23d549af50bf96022cac5658b1b155a0ddc85f937191aa46e29b0d2c326c2360287fd0ff15f94dbe927937ca6c710c4237845f063e4d54194832b1ee245ac79e92c312ae00844a18f27267741f440148278c22209c3ab40e3869e0c94071530d892a4a6a95cc3311b8e324c00a4c01870a3002927c323064a021224ac491256a10a423b8595234617340d180b91cda00fa23bc01d0a6211da248c3690d8e10a42a992b9092a12bc26893630922493c0d3930ca49f493c99d536d8bea2aca9a4c249268f17a458e534596da17b4562533b8e521c8c32c817902f64c8418f834f076211ca248d29b06d2125495c81a708521b1c339801905d20b8c2488807101e0b1a248d2b926c64cec1b4849509a212bc32d843109224d1c9a4449188520da424a84d10aa619640bd817926c61b1c1a7849110694cee9b18369092a134425792b90e4a47ec80481a7063e4ccc34451fb834e19cc041801905e21bda24ad2b9034e10a41b4936f0b664d8c8fd8723092a4c3634492a9063e4cca24ac1a70ce613ec2e7836b0b2611cc1de8495246147ee94d9363261a10a49b78645234616cc1b492b9034e196c36385530c4610c437c867309f61cbc9a3847308f64dd418a82e923f64d14163933b07c6206c4e089b1100641529a3cbdb1bd54c3694d836926c610a49b7864523464ae40d386c7086219cc041933905e20ba417186f7058e4884213930d268d4d8e41292b8a6b7021c238530da61a116c3398016a57310a49ad92b8a6072d949818b6ca62b360489fcaf91b2e2bda804d29920124c549978009227d4c5658f8b1d0bae2c82981d09316c54ae61b484290c461be49b7864526064ae43918729262a4ccc9b684fb0b964aa298ac31f0e521c8c1248b29165e2c9c5958b1d26f2365a95cd2b9262a4ccc27d931ea66702349b152b98c8a10c437c872526e243649b9824925722ca45978b2b26662cc29b9c325064629029b8d29b06d61732981c42926de191c992930326e64dc42e5929b1b8e18846f4808f26fb20bc238537b9b2e2ca28fdcba517622d5c5ce8bab23f64de670d8e00a52b4a5457c5377974e2d645bd8b9f14e22eb29bac41724554dce21491a30c8a0da4363872310761184249848f058e077c14f530388da4c0a9b8c8511b8e18829b7c59508514db62188325064649da2f8c5f10bb22ad29aed16b201600248ef53539046160a981d35526a50da6214836926ba069c308930326b22f749b5c58100314da619493689cdb0a3c7368016a6d30cac042536587ca4d7a9b0cc9107914b0e1f883eb15d149b65928c9b167535362a98d4c86d310a42a98a890df24acc322936126ba196c0d392c30d12023c2c0847b096e0da437b926ca5874d949ae81a708524d8495991a30c8a16cc2a98a890ce6020c2e78e7505e24b0c2398a8909ae1bdc00e801f0e5a0cc41dd81ff26cf105c1a75365a6ba196c9b08429256619143118431096e1be491fd2bf247e1ffc4da89af1a5a31c440d8eae9a9b1cfc6a684d68c3b18747fd5363811e11ea9b0c82526b94d7e5978b17168a2e7c5d68f0715c137d695f87ff09b626d447c8d2d0d762c945868b3b17222a7456b4dd59bea006400b80151ba94d76214935926b700742588476a6b310a49abc55309ad4d56194832b0111136e95f84daa6a74c946f4801508ed4c96046819f1bd21882980cb93176243f45d552b3885249c62a9820ca49f173c1b5883108e539be4f7833092232b644888b8c9a9b007423bc4770c411876926861c93132dac5bd85d9176118763ff89b5135e34b46388eaf0d7649c226dccb313621ffc3ee447782de067c0a44429a49e11dc2148989256a136c26892cb1cde353430e808912b24c0439187d7256539be9928d4d87b6186a26dce6f034e10a423b8989256a18749a9924f267e136c2c0801912b235349805353885211dc7379325904e4ace1ec87589cdf11dc4c486c7222a186429480c8931310a423b873f0c3e0f743ae44db8eb60f7430f44298852136c268924f259611dc95a8e6f14fa00544ac916b256611ec4c4831f20164c04989c72900114c0600a9300a567136c96584770852493c26888251cdf4ad4218861b0c3239bc09481490a5e2504034816d22ce20443ac89910f3a208c23d8989063e402c66d88e31382206226dc477256a493c95981a714fa006426d52b388ee493c88a84da9cdf39bc00a44dba67e4c4c26a442989b6493c23b842925964acc00a92ef1f6d4ace927847725961cfc30f814900d245b2345d2ef0c35136e23b82f10d164c0a214c42925664c0c26d8a7d0c31136e21484daa62701b48b6530385e21d5a23bd31308ed4c062f9898ea4ef264c4c4897d0042250c4a89103979a429e69d9092948b308c98886188c3b00542bc910288ef11dc93b8477264a291492790a72602134430e8723260611ec04780871bd213ec97b86890b6e02c42e7530388b60c7c954930526051876522930109a2429c23b93250d8e493c21886f926a611ec17682e3010e0c9430e865b268a4ae499d881b138226c48fd87f506e616dc13680d3009947ee5968ba517622eac8fd8afaa6772ecc98587f48c3b291436384772602134c92784d1214e))))) (q (q (q (ReplayFast.packedGroup 6 0x17662ec8b1e9a371fd41cb8d1aa84b0da4a11d41d253537f610c8dfca8430ca41958990a83f200c9618ae719ba2c6aa0ed30d1c5615fc27d53e1a5864f845735419a6ee4fd640187ff1bfe1d945958c9b1681346e68d8ad2a7e73cb46d045e78bce4e6c9fa881128324cfc30f84ed27e550662699418a8372c742f18b208d6b1ad47d28816a833107441c45d98bb22c829c5d34f1a764e2a70ec5eb1c39505658e843916654df640d941526f9505e0408e7506e150563d89406a8271734a08c57d09f5503e6a48af4a7531d943f353959d6a4ea459450bf965a4e5485f47958f2a2cdaa06cb2b00122be2a05cb2900122bda05bc0b7007d45768ae8af89f7b3ef45985409965e18d458f5407964e10e459e5405887e2c6a925d24b1765500e0ce85d2a803477c40b53a99a3e2caa413d3a91b42209a9ffc17d00dd05a60b48dc6a11b14bc84653fd851a4fee18882c6a7f300fc0209098a11714bc84553f78cca2c827d2cfa516814f369e692aaa7eb179c41953e986f630b297ec08d279a19dc30d4fb99f720ca419589410012255a2f3d2fd1022179c9f493f127e705b46e353f18c36187c33c8de88bcf124c2f353eb879217c60c581368bcf2fd497e881106d2186c912816d21864faa156c7eb055a1f922edc5db0be2179c5ae53ef967a444c56c53ed879a0f2c16a8286a5fb4bf433d861b06d24fa40ce9225011a4fae27d8c6b25354fa633d808d1bd218629f2c015027a4f1c03753e187f62c6a97ed3e125fa4e6c26983691076124c9f253e798b62772526c31f06560e8452653e597ea186c4149225255602ec6eb87c90e5e005c73a937521320cc297ed2fd27c142ee5908b09166e10cc85d53e38376047a9f0cbbb0cea4cfc30c53dfa3b207c29eecb4108662c4a9ead3d5160d4f6e36093d98fce4b269648ad6985b30b43fa45db96f2176c5b453d7816200fa9eac4331669286e5868b11162a286c58953d38eae0bac3ae53d186f60e4c55553cf964a2fc458651dfa3be1e9c5898e9f1655477e5938e9f161d41a600a8f3d048a005c83491de9dcb1f2477253cd81161f5c9d253cb81161f5a9e4cb2b1b022be29e3c7c9051a1d629e2c14301094f0e3b98d48a7834894732867b104229943ac82e701394efe3e6822d0ded4ef658683e916254eee1f48b40a07340e4913939f0b6d4ee62bd8de8a76f40e491385b70cf64aaa9dacb1b087e2c029d9d3a70b6d4ec61f883cca75f173c0588ec0a75b0a4c3ac53ab851e1d729d2c13b02864e9403753a9968e343c59b53a78c324e7c30f53a59f2202129d1c447160d4e8691382f9273f0684955539ba7364e0a9cec32b06523b029cdc73f09ae13640359171273302ec7585397958217b45b45395888e2c529c9c249165a4e462f98b1ca71b2cbc2238b169d573b4c2238eaa832f049c192819702453abe5cb8ba9176a3abc5ef8de294b329648778a5ca7172cbc5cf8ba7162e1ec45f84eab9d562c92769ced316193aae7558b289da72c447698ea6853b08ec14e82f2a7071cfc26b85530c314df65948439167d4dae0f68afc9bab19e433d8dd4a20700540a450398c321a2c0468de88c3b4b545d244938cea4a6a214c4331675103693688031bc637fa1b4c6f90852154c1b48493220612c49b593250c3a1b1c26887230e520c9c93b903900d2103423c88310cb14d665aa8b770bca2afa9aad3550f4e1e845cc535597361ec45d152b3a52a358c89f440d88aa4e5420684131ce140e6027801d0c4610c4403806f027e05e40ba862106424d2c32d881b1386270469c89b1269e44fc66e8a1308aa0064339810d2072374a30ec36922064dac99284af0962007c24984290c4610c425b86f92566191495f927726aa00649b1861d064e4b942c0938aa6ab115441b5277a71a4e2a881c49306d210a42a9927726b21b1c39187290192468c9aa9102a4ef10a42a9849306d24d6436387290192468c9aa86f908621c8c3948327065e0cb493b53638b964df42e75353a49a26d44db8d2d12ea1aec5c78b911d662e3280ac32126c5124e1b484290aa64e0c25884af26d64c949c886c7202a201c2099395003203849a9883909260b1c1ee93930c414d4e9c69352a02b4e0c9c884d106d24dac99284af096210a42a986f920294e5617482e3058d4b5e2eb8b78a02b10c432c813f0c420c84193865b271a4cdc80a8f8110362eec4e189c523f632a46c492d6a72719cc94d5391a70612bc395939125354dae258875d256a2f741ee8621034e4daa9c8d1fb0b954c065c98ba50d424c029c7c6bb184232cc4db89830fce2eb46f18ba2a71b11a433c8018a7170f6c31053898be62c129c3cb0d06f62bca9c2c2910eb94e0e1b49381a6f24a6a9bfc66516e94df63398e74a64b069c9925379865e4dce1968ec0a6c70cb4105535f96f62bf458b8d1115854d5622c846906361242986c6750b95440e95a82910eb21d7429787d6a17f2ecc5d28adf173a2eac8818b149cdb2c443b28b12892b1e7c841449187b20f4416343698852154c1b486c709224ad424a930d217e1ca406491a31cda11ec23a924f254d39b639492b526d20c7c7368fb926aa0cac4a0800920154c3600f847714fa069c00c52b98c221d5c2c087d6a17f125421485951eab191441948279a1e2c8224ac49106d24ad436384290aa6188c413849508ee) (q (ReplayFast.packedGroup 6 0x50bc9fdc4af003e12dc37c84d1064e521a967d2dd105e517c258861f027e13b432d908d25ba12dc37c948929164fec95f948f0e4e4d2c9268fdb145a52044e192cf2919523e9fd92bf096e1be419092df1fb6523ca40cba716b22daca408b94a91f5234a3d895b184231c44db8d1f287a1ffaa46cb8f24f21e848a2548b803219cca175489a8be12c430f813f09da196c84692dd095e007c1b484b70df21344a338327003216043399487a5ca3ee2a42d2bf1386270469689b128f62e54a428b90a8f751ec7538af6a90b2e3c579943f1675519e25784b70df21344266806f28fe1c9c187865528aa0f8ca33547f85161cb41ea9015058e0b9417086f6a8f73a9c7bb8adaa7f71b1c267840927f601baa18d43104194b76a2f92dd0962186296ed45f09620074a3f947b0c3e13b496e442988522c929bed37d102d520e187882128a9520635087a1197951fea2f84b10c3e51ec1ea8810a8fb2bb40f68ad0a35f204426691aea8f7124c4195479880e4feaa39c81b28e6347ca2753fb85164feaa3bcb15087e2d0a41ac409106951d62f58966a8ab0a2ca2a82c697972f2c1c08385159951ce59f8cf516214236276908d27a60062113c313044d36ae5d48f3517464d546d58816a8e33ea45b8546f96e617745a85467a49a519c9aa881728db270c4e08d2d13624b6c3ee546b8fae1c8c39f50b1865e42c2a34c3df0eb9448e19783d3010e448a1ebc61f07ae1d72113c22705e5519e5cb8ba928662ed2a32d355102d518e30c861b0a9a04fc0375461962210fc59f545f89320cb424c832f216538fe68f87a11c7d51762be85810ded516e1188016a8b30cb4a295457a6aa35ba994c6b307f63d7c59993291669515612f82f2a6d74dac5705453810e02240429338a8a32eb43d08bb4a89f464c5895441967a10fc587542da85a2d9aa1fc3fb1c99444e5d18b3f22262b6a95ecb0d167610fc95e543d8c6a2d92a19cd6717be33f29e6cd631c994bf63cf91d2a54f1e84589526b881e0224931c75727a61f5a85ec249281650345928acb15ce2c6c3d092068d0b023c34244d98e7e4eca24cc4d9093250f2851c11709393ee69338ffb226e498c9354f91810e022404290688bcf0fa4592449ba87e2ed224cc9950bce1acc3918729009e1264a1986451022134c41887f707c627bc2db944902ee02d4846806f1f9e42cc01793cd024a0ca47c8861b01d242f424d879d0cb63ee45658b2716362c0410c916f087e34fc8624fb99d6e38444e189c91a7a215c7dc91472252428c7af4fb99f722c4a851c21922522b327dccac91e4e2c0a24dcb3117422ebc5718b471e0e2c6224cc5e70e52013c39186c7132a1be4a1984d32146188c2d991a325fa20dc7dc931b254e3504a2083bd024e048c24c849b01f20b1c760828f0492502ca0690e71ac6365a6a0cb2f173e2eb45708afd162e4e3410c87a717e20ddc6a054419d3a4d9e0048af915ea2b1c5548ae504321e9c1c184471a822fc27dcc7291f714bf641b83b126cd209e7fd943f26aa209c4e089b127e9428ea1984d30bce1ca4391899506d2428ca2090391f7216dc84693cd0c36196c05e84fb254e4bf42e793af26c645e408b93ad05ca0ef43ce849d07c64c6c40b89c310e209245658ae716020ddc19c544d958e3514572544ba7162ed2a24d3a7244e37a4a23c08d2555428ea1984d30bce1b1ca2083b1064a105c1a780dd219a0c8c851544589f6173aa21cb3f16222e647838ada9aff4f4c8468d7ea883265441b543f96622e845d78ae3168e3de458c539b8e521c8c99049958bce50fc4ca8723273550fe41585e6932b13644ca943ca24b4494573543d8e7e135c2a993b2a8732e3456c8b3d14062bd2a10cbdf0d754a4e56b8b3b1ef22c324cac5e7105e2652860c5dd16ed279e5a98bcd159d26562f384d90e521b1c1b486f9132a109c4f386230c8e16cc8d1941d287a4a948608afd28424d92860d0c117362b745a093c9136a34f46fe8b1325230ca41958020a1835074213943f21fe36044da89bb1a7a215c860943b252543060279439066202ec05c86210cf619e47d68015023e4f1c8609290a873013c00d81df27560b1c948831b011604340df811f218350e4a2090c115a551062ee8d11156150fe1a8832906562662a1ec61110524ee43e4875506360b1a4f3c5e709b21ca41b4899513cd50e6941943928772cf42198b0ea8734a44219943796662cdc2f28aae93cf50742db92a5016a279c57e899106524d924f3c0b5017a4b0c4f38b9b15ba2d040108af907120ca419c8b1311962ffc6fe49e7a58602d405e89e715b22cf44a88af507120ca419c8b0f196e23e47fa4a49802a005c19849e7a586279c5248ad3166e3c1c5844a49949250d62ee8ace9493292478385dd1609279e05a8351065226664f385dd1331265618f83250646250c4a08021132626544a88f791321136626c94338b2a4cfc36380c9286301ac850542f9c4e2d2c2f48b5ca85750ac5b15365a6ca2d12a16c635175950ae31a8b9ea143187c2768dc68bcf179c85086450b2950962f592e0a1434e6ca128725285e50b4a17939b284a1c94a15832506464282a17d42506d24a6c98686e71c5550b65968249064a0c8c4c7542b84924e42a14c9b1283d509e64d80231b415096a1288329a371e9c6d045db875e176a645cc8b1a35) (ReplayFast.packedGroup 6 0xc84939899f13624b546cb92448193038411d8553019208324caceb71f791e565698b7316ea2c2410c928c8bb3176464587948b07163c5a440c98d8e0384342823b0aa6032425784fd8b9650ba26dcad104322c1a070c6850476154c31183690df2191c2d991a30c8a429407088290fee20bc3ce84fd1512172c26d8995003a12c4310872d0252430c0a4808d011606543e98121180a013413c82b9056a0adc1a7826d041e3fec7418fb917362cf457a8b2707f6160c8274fb99b9250a44b24e8395e62c94936858399224ec226dd0a50d0a08ec2a984fd1512172c070836910521e7441786452346188c37c8321096e1cfc3109469064e0f541ef92bf0b060bd416381e109b62dec5ac8b9f26122e5226dd2b3257e493426d87ff12ca260c4da8dab247621c40324583a57e49349c78b4f16e22e445c68cdf12c6342a27ec0e106d21344a0e901e81c31a1411d855301c22a242e586450c8e188c25b86f909fa126400e84b10c4205240469263249a3fec89b90fd28e113f6342823b0aa6038454485cb0c8a0da425b86f91f72468c91f82911809038611d91a30d0a154c1b484d101c212648918e83028e18540a2858309fa42be19680868b070cb485844fd8caa13f42c18017215e473a923c69f19bd429639590a506d21344a115191a32226ba852d0a50e5548fe89191a2a14b08ec8d1868506d2134424c9123065a3a0c0a390a4a2474e1414886150a5e0cb489183e0a31f17cc5a950b1808600fc2e84fa990a2172a741c621065a0cbc9884cd38e46083241ac2b90eb91a1666986850cee19cc33a88350476184c308865b0aa60da437c820d09aa1b1c39187290032498c741880710622eec7d4831f1d253ea67468fa921172e845718ba9168e2c645988bcd185637f27d4d473138634f46ea85e91d9b2b445b18b0704324a02746cadd17362c4c10c92589d071ca439186f90cb205e40bd8e8327360c7c1a783b126a13a0e0bd81752696188c37c90b9064e0b7c98094651386270469c89b1269e4b3c66e8a1299a708ec32291a30c8e20d434286750c2618442a9862306d212dc37c8e831512135c99385cf003a007c9e98e8d0e4e30c43fb88371daa20dc1888c310cb63abc66983e3082e0cc4824879d0492502c40b8b250d4251b2755cadd175a2e445958af9157e07b41c7825299a74afc32d849d058e3b340f080ff19a64e343ff8bdf1d553b5620483e09d1b1be4933924d0cb648fa741c673106a1c8c268895d09324c9c429c32d065e021a342c8350d0a20aca1786850cf24bd433d8369106a08ec30985530c4612dc37c86470b66422c42987272782135c02792bf003a00643e6882f0dee41247d6820f05ce3a3408f8ed51d063fec7d493f51d4e3b4c4dd8adb17462ca459f885715393a0e5928ad7172a2d3c5c88b3b161a2ae47418047231d3ea661089b70ffe3fea76ad2bf06420f841f18ed528f651c276acc21136e20264048ffa90a71a14845823b234616cc32388350cf619e41b486130c22154c31184b70df2491c4ca801d003e00643968ee5061e3b541da81ff063e20bc1a78e8d1f5a0f8c42990b09dab4afc926833109b608ac4b2882f283220844da89b705e634b44ba82790d763ea476a5247a70a0cbc1938e8d096e1be426b872d00320a2c1f083e308123eb485890bd877e0482858d2bf249a495c97894211011422e268901f89320cb48584e95a17a4c6a342c23b0d0a1914a174e93a6924b82342c23b0aa6407c10686850476154c80f8a89106a1be4749801f1d2a1c9c845927b25ca4fec18f9246a11708ec8d18e93106a0da4602908b05720ad4344819b268720dc980c7f709393a5611d91a3203e196c31184b70df23a549808ffb24ce4bac9aa913928e14c0611d861117ba1d6c1488498a47f519426d89c0a03f50bc2688e9389320cb41978e929bab2c745678b51160a37f45994835906a407a618c2eb05ce1bda2f7cb550bde2d9a5ddc413186120d65dd8dd5095e08ec32d8623096e1be42688645106a4c0494d930d0b9e4cdc91f93911bd6111c07f8a1aa5bb3b441c29388906b0da411d86132346154c3228dd5095e4a6c9869329051620d41f04f559b9a26d25ddcdd5047618449e993291776375411d861127a6422c00c867b1ea9375624c832d065e3b040438dd525cd08eea2f801d09623ac411d8618a0671be43969247063e4b92758c8110c3e13b41ea90328477517c258908d003a08ec96e934327e23ac403593b704194d0e33a84d1285d4b7611d865b28be12c484692dd28ce022c81c93432861520695f948117594d0e25886f90d8e1c8c39484cf27364d0c18f9351a6964e2c9ca89c3138a34e46c490e71d6e4d446ff83eb16822cf47008b32a6870ec420b9342a8cf40e4a1793298ce619dc00c5247a57e4c6c124932f281650349238b1ca64f19dc9b1527b8b021f5211dd45f0962187c09f84ed06d208ec33c8675003249eca1752cf86424c7293dc4af09a2133403783d5290651fa6d5d327167d08ee967945f0962187c09f865b211a4b741b484b70df2521ca33823b1b561c9c19392df257e49eca27944129020fa4a464dab8cb612dc37c92df064e0c84a4294728477007c37c87230e520c9c32a934b04760c841ef82f328e60bd44e189c11b5634e44d8934f263a4ca49a65487896213b400c85810ce6))) (q (q (ReplayFast.packedGroup 6 0x212a48c54f0c41523e26d8359160d5236563821915e9522e30d94898b76067c9555467a8ce186aa43d2b5290b1d640eb86d0a21b44344da53c18a5e4f02a41cd4d0d1540761f589b111c615bc1e48761203951fe00b8019128d440e08385cc9f533ea430c4d15a206006468a515b8cea456aa3bd2c3100151b62978621255616e2a33d2ab0b754236298908c9daf01a476b545f8766048c134834ea86303e401f542984d2049aa12cfad21e5508e41291a90c41508685880f90b9950663228a4ca7f725a46c487ab1b920b343f353f9a74e16ea097c12f0e554fd648f88c8a23316dc2da9035244d36e63b194651b7238fc4e1820f05ea34b488c826ca7b734ec4cd53d98a62021a048c78d01220c3c8c2875d0af61f5a071c3ad08361914403864b03fe038a717c0d91c5d4f064e98d66a76f462c8d14d1b955a2abc68d8abea7372d9c1f48b6aa71f2ddc1f48b7aa70302a4066537f8c8a1452888d111133d4d461d681ff04d94d2645c8f64a6872d4471a8b52a657201c30893848b3332cc49f85990d7d4b66194832b27f147ae3328b4a8a8b27b453d8b530f62205c2a2932a97bf1f445ef8500a3af18e43be87fea307022429a5139a346424c30c852925b144862f48b1ea1c7007c8eb50618a62274a799c45508ae2ee2711c1ad0d39359e8d190609a97037c2db49ef812a025c245455f8abe1b723dec9ef1021085e10b87bd1b9130e601d80390dc11716201912081931be425b8d4b0191082615b82088ad7159c81d4545902e270443289b1138634b489c876b1ace33f461c8545055e05942b28f33207513ae2b585c5095613aa526c0e10b6923c60f6876a8edf21944d88de3190230e228ed1eb1c4504be097933682930524478412f906648fc3b7812f0f0a1b4428e90e3165a20e452682488a3b48fc419812f0f0a1b443b7851d21c707e4100916d100e14a4684d27f1071147691f8833025e1e14368876f10721474526c41b11e3081440390288a3b1e144df875d0a5249fc322942482930b043c281fd13de14a48b6412f8ede20cc91f86f90bf64d54097835111e22e745d58b2d174a1a9c41c847d268608fc5ab858f149a270c4e089c51a7221946c481491a12162c3f582ad09c2138c16683071186229448c82210a3a0a0c3a64a4d88fa2e945ce86a717564d54a3288190cb610c452691830ec2202c3f2861921c6260a8c1c6d10402201c8c1806b24fd4d0e478812f063e1dbc94c50bf8c8a16d2854cba31e6a1f92097d3550ede48fc37c88f1173a2eac59690bf174a2c54223823f0d4e2fc45ab89c31382271469e8d3911c636240a486df1c72162c27084e3025e4d0c3b090a8a687080c368412f843e2cb454d8a57141a2bec976858f0fd60ab418388c3118a21bc41f8c0b025e0fbc99a52eda64644a40c480ab17d140ce2c187e4a02b2cac5f88b1291e320cc80a923f25d91dbe19088332066272c20a864b027e1e143b086f9064e4d543b78b9d17562d5c5d286a70b1e1f944c1898110ca31c43a3881904f223c23b7c76f138632a4967476f8ede519231fc975138918f631f863d10c54c9e310816f1f4d474e1f591d2a63f03641a7530f8d521b72984c5610ad6261469c8a789123004444852ed8b6a3872526c329149a3dc296cc7cf0b754b5684991a307394b3e3fa92b38be64a06575837b160949ee576837b160d499e19289929daf037c76b525991163fe2922c3f107910fb610b83eca47f1b0c0644da795b22bd46d38b26a26f206c40b944f0f4e5102891d355103143b66c48e00a1c714444328744a14b51dc5d95093a346186a295c52b0c4140ce4199033248619147c05033906640549214dd184323744615900ca03f31c4976925f21264dfa80ac6451c39402629884b50eae3ee62bf926287370e6c40c4ed7a34616ea769c5df16e93a0e10091a29beb186c30c813f0a4a01ba645c4df1ab5320631185110c3131768d185b4847726fc11d820698370cb41034bb9802a31724c4c32721c523c621883e08d0b006473a88f08bb72f3c6f545d98be62d421b4c52b00310ae603690ec84770b041f04149973a29e45d240e18476154c06480e10e46135c00f801d0d0a334c32291a30c8e1c9c39f862306d212dc37c862102521764861814901160ae49128829053e1fdc417879d0dd20dc418d92bf13122e9c5708bad172a2d1418285da93134afc9fa8df5136a26dc4d78d2d1b122384769898903c20b1c1f18ed70d424f645c84989a7b64b6215cc0c901c208ec2a98cd30c8e1c8c39f86850c42176426b801d02920654045808d003e2a242e5864523460da44c48c0505720ad49a149898e4e1c8c3ea90328bb30324070823b0aa6334c391873f0d0a188426b801f0c8a468c54487270c4612dc37c9469064e51fc190901507aa0f7c95f92e509320b1c3ce87cb05ea3abc2ec87ff174e2e542edc6a1271d17664da89b71a5a3624a3d930e81c30da4064868501c220a4373931e893300640a2862081c308ec07086450d0a154c26a84af18350386342823b0aa60384544931e81c3038426893810931038606487250d0a08ec2a9862306d21be499f84d5003a007c257862102de01bc07090c3029202340458195190226246458c0505720ad42ec849d0bb640222ecc5d91771322e3ea9009063e486a070c06f064e4e142e589891772) (ReplayFast.packedGroup 6 0x11b4237916b290651b2110c7730d3e08fca3b89b5136e26bc6968d3927f623848648ca318724a7c0f381ef124e167c2d08845108222f445382210dc21b7c60484e50ada0a1c53d8b3310e610dc92253659ff651c49d1872d047e14ac41b869f0bce1be423e93650c46468c15084cb0ee60fa487e8a61142a297c57f8b7d16b612ec4da89b71b82163c4938d8927f6079c3f685a1108223164628306a6cb1a2c3a184eca6a74d945975279905e176a7f7cfef269650b4a4083e924f148a634f83e916da2a045ad51eb86ee2952876d40d175d3fbe95f934b29021ffca6b89b717222d3c8768b8e9e9f2eb43d38bb49daf2e443d38b96904f02349e545458aae1e6a295d3a30a8a48fc2da85db0fee4e8c8d18545247e176c1028f830c86209c8bd83231dae1ca418f86f91fde20bc06b91eb0a561b4427f87611e2a14444c88f4f29ba2e9a7a7c6a71d661e7c4b98bb99a722ee43ca499196562ddc5d18add16aa494c5898b410d4e5252413c5db2746151491f8ed70e520c7c8bd899124520ec47a78826a45315149d1923f0b6a176c9d18545064648fc76b917b13221be418f872929c65394a258643234608147f780d723d614ac36884ff0ec23c5428892291d6625cc4328d39130648ec70089e6a4532ea45a9898716e93fbe102918b0da1264691f8fa7290915169d185db0e5a0ed4a7685b527460c7c39685450bb60ed4a768991257e0c9476b917b047e0ccc37c86230c86468c150882f179e0c8c8f5849f0a5613fc25a851126a63fbc5d68ba726ee48a4759535397222d3c5868b7115722cec5c7842909ca03bc8a4c37f23193fbe92687ff224e526c4da89af26a625944c18d2d11c200ac7f78c391b5648ec62683eb086647f41e480af039245228f5c0850112021c68a49918bb60c8c8bd86f91dae0c94a74808513220224043802112b2519c4a3858f0c4652f43ce936f1051151639693a30df253ac8bd924d0bf651c49758ffb29de4d542a291eb271d53be5d78b5b16fa53948f554eb8bb60ed4a7594ed8e7e4e0c0708619099a1e6c2d9918aa9d745ec76b94e9064a0c8c7c854e993ae14ac27f5293a5262c92a73d3cf172d53969aa879f1751538e92d8e8ca9c3127441b54df82de371a842c58f060a421437152e3802e4b8aa6ecdff1651536e58385831c154aee5d18add16264aec80a54d98046361aa42c6d1201208140fe916d0a5e52141928086a90b1f5ca4254d7a6960fa47e2939aa97b45fc3ff54b795a2474c59a45e78bce2cc2a3fc01528fd179e2f38b2aa96b23546fe419781ba0edc0cb54ab9e9a25929d2c1d500814e8ea17917ba2f617329bdcbcf258147ae66f876f12c915168f58544a5af007408352cfa7462c7a8bdc5cb10a244e28acd15915fd35665b287b116d92ee669e8d3919be37524c7c37715f5176e37c85db0e56263c5d58b9d174a2ee43978b571ab24cb42c794ab278a52da6accbb1173a1e7c5bc92971ab144e630c917b0c413f7e10082c697731caca5a929a931f1cac91f898f0e5e1e1436894ad03f2201c8b685292979263e397812f259e186430d8bf5222a20ec2ed872b247e44e45ab8b69131e1f247ef498f8a524e947d38753027604f45dc898f08c2089a967c72f025e176c96787c70f921cac91f913916ae2da47efd2d7247e44e47ef52cf8bb61cac91f949d16d220ec0978b5725ae4b3c9bd53e5986e26029d2d3a527ca2ee2a6ac8e50795534e2308463177147f61f5856f086647f2a68c2fd0f562f4aa67c8071016081436854cd96562b2c6928b1aa99715ec29a4ca18b763b5c4e58ca1102153265cd8b41162637f456e54c797322cfc5888dfd15b50a7600f829d06d1176e2ed872b296a2f1aa62cb75183e2af2a61c1b315793fbe5938b2b163a2ca47f78b20a96b04bca6194b50c31530e397880b100e48fca60c2010da14c660469318a97f11b4414452b811a14aaa5ed0290c360b040b6c16d00dd315e24284870596060462b54bb95e61a7c57a544396820f9457c4dff9bfe510aa5cc79f0eca420c58d54b38afe15ec25a8088a78b023404587d2a2b718849d593c49ccf1f1c73345db9c3a176c8ad94b30fa6022c3958bc7296f04bc91f94670c8e371c31094b590a24c32a59c5db025e15fc2bd917d178d52c699387891f0652be15b8c04a2b71cac91f872f227238727efd15b0d0a0ae47ef515b825e1a148ad941d264f14c488a932721c544e689c94ad84023e0aa55c79f247e04bc37c8e2b22b6522c32391a304021b443b087e51306371c43286210a223aca2edd0550bb638729f2d3ad27ca021a967c08f0a5e521c3af81df0531176e41d85db0e5604bc91f92cf10513ace3538eb2a93b191c8d18fa71f060adc3ac52cfa916118c23086470c864b3c68a537b9c5652742e645db8bb62f1a98ad31526f64f22a43c52f13a54b3e7d394868bb704bc395923f011a519c8d186230df238ac397928504021b443b087ff136a32a42ed92cea953358c6e454a78a5e28f27d5c9fd15162e445928b3b1f562c32a52c19903460492936d26d29471ffc40190e90ee60fac5a053f5a7ea0c1a7efc61b033a17324a3c015002e3f7c4a354a1875a07dc1a7549f862a1272a4ec46122b639d2a4dc9b110ca20046ff87450f3e5266595856f1681525e2ab8618a92b37f461591648a57371c2955493865e)) (q (ReplayFast.packedGroup 6 0xa5aaa4c82b0f3a1acc3cf87a7232e548414bc7570eb24cfc14882971831508e61f94230ebd027e85790892a6e027aaa3c3fb1e75551621d82fd09154c3e2c78f930fd5216e273930e83d3216c431804b03d20962aa1c3a9137955063f38daf091954fe3bc858d0c721f94a9ece1b213924364868c44aa770bf43f35539aa6e51fc857c32f215d54de1969493811619eca999492aa6b11a4235809eaa6714c424c50af8f920a548578bf38a621d7a1eec679211214bc3e38bf30c420ae42a283dd0eb554c615c8544a0bf34e469e905f124e167c2d08aa5108a1b743d48872a71f4e3c5b853bda77a2c5a9b2d36516d954be3948f3eaa5b080c191952a82931e140a494f3247e1b42a95c27704e60b8411e552992ca4592a93c3b5137954965668bcd1605548e37d8e1512c635128f9c3a723e554865cb87851751547e4158b9eaa3b008c74f5511802a0064a88551b90562cbaa8ccefb0d69545e3cf94e2aa2b2c147838ace92b3005400c801712b1544e1c58aaaaa23005c4cb4f1186ea018c19c81e71e21543e3cf8b64aa1b218c433883f1142030c19c833d071207caa85c437264554263bb81ef18990fd646c83f4a56f204c95b4d338ec634ca9b0c33326c13286a678ca0a8b30cbca2c53a18c8a4e82982c67726091ce604a8738a30f10648c355078f1a4e12923c6ff248d47ee27a91fa979b1c1c5e652178766485a8a7d0d7229d48de1ad80f301e248da7cdc9df1f3540e681c85b49cdf46c47375473902651ca7abc6a71ead456e602915a9ee31b547b849ad86ea26b293bc46b24ed32661c78c98a9a31beca6853fb8df64fea6e8c3891ba13d860148f60a8d715eca354109833a04229d0d3a1217d41a600c90688e73009439c518780d2461a6ccc3331b31086e355821a928f00644a342178e02085aa24c5b32891541600f9176a2fb19d48be54e58c8e09f29a8c31526a1465e36a94e488ef11dc88a514f858a453a7dac557232d08d611a8fb4932b0f1c4ca548388fa520a2b5c53d0ad52f061998bc0a07714f481d50e58b6643920b4c19502d142b625890aca1af0b1486b5503812a025c24655018f0a1b3210dc7ab04361b7aa7fc7ab05b21b7aa7ec7a917c51ed63da821f251953ee05393eca9f33f74a0f54f796662bac82c8ab0a9eb1e1436594810d9949e693c8b2aa9e71e140a486cca9e32e345b194ef97362e64a718b508c6f10e46d086372645422e5d0908b0e0e2b8aa76c5510f2d53ae59f94e3166549e65a0843924f1523e59a8aed222e523aa74cac515fe3dd45a34957975e255c5cd54e38ec632f2a6bcd3f1e4152e6a5c870d0e0a2b72a5ccb550e0e2b3aa5bc323040609dc1398313047933be1418ceea9630ec43fc4d058b423412a4dc5530d95525610c837d06b1520e9cd837f1551520699f946da7a6075c3ae544ba63220a29e6caaf08662aaa8eac1d90d9937be30d86210a9e14d48ea8deea7972354681c37f1a054e6e1ba8379155d4ddea5a91b8a6df26ec42b9094a6d30ec41dd92aea6cb4e6c5b042fb85f62c7a007c00f02bd4bb637f9432a59b03a46e752cb95c63c8456452bb894a1fe217dcb6b16da4f545688ab3166a523c46a82fa894b12949d186450b6e186c2da816b01c22fdca24529f997650e294bcb7115de2cdc569920716e94a56579876315ed4a265798ac71c2a2ba293cd28916cd475600e94cb0c4146463c29484a2d72c7c5768b3527aa2acc70883e5188d3e0e5b3944f2511365659d8b2515e62e5c5b08ab908723dd2649cf2d20b129c65ad8cbd16d9255e9aa92ba894b12945a8917b114f17745b945db8b1e2d42295cf9d16c512962ed852b094a1ca46498957114e14ac4ab85db094a48fc9d18c9322f61ca437c8d951ee23e0c93c94dd14e21d943cf92cc9f0745ec2ed882f13213dc657c8aeb252a4a5c57b4d95894a255c295923f274616d42dc91a3016a3e0c0fd833092af45ec7fd85db094a48fc9d18c93105e1ca429586f912ae36545388b2b159652e45944a718df245ec6ca83f11ee245ac5678ad315b64f34538516b87e245ec2da85b90c4602f4a0f89b510e234e419c83891b553dc61f88add16820e242da85b90c4602f4112941e9b2b2be48038d9492af52c4194832b26d23dc44a1894112ae519c1c486232346094c0f08f82a09f0ddc1c78aaa9c6738cca5b4d9595ce2b1c57b91d515d1229e4538afc935b26b48624d4d84324642649d17b0bb6129429592a8894b45ec25248a7905e4d4a252cffb094a51c22b6d13906e1129626585db27464d942d4852b0df217ec34f87730ada229c59089f5147e2bbc58483f1100220bc4da8b371a5a249c8fe8ca30d76129405781e71121229e3b986f919262c0458e8ae70b1e20bc58d83751a9a1e744534d4d87f620a48b586231a9a3654827516ba5961a2a649c7730d3e1be44179477136a26dc4d78d2d1a7a34e44938d8927f623848648c390b3e168464992470dba1b7c4ef8b0515d62ccc2748f0f88664bb2649c9b51a5a328c3b986f9219226bc470879d0f3e20a4218929f248a079c0f78f0e8adb132c3b9869f0bb64e8c9b2872d0a561be4417856d16422d2ca3b858f136a26dc6968d89019238043f28b750f3a20a4236846f0b72473c9558c928adb20bc1a887730df2088458e858f0ada229e69592468adb1e743cf88291652) (ReplayFast.packedGroup 6 0x3d8435f49978a561be498192cf16c22d9c5838583163e1e9c70587611b76038426f85cf13ae03e44cb53039f8a4d1c7078439138634b4448869f1b76137c2e780f9007e03244eb48918bd22d3a2ccc7370957284c2cc8b6313e228ec9678b6116ce2c1c5768b1f0d3e44c43d39519043a18dc6dd84ab015e22422cccf9d24f22cac5c893dd28862a5c5298a0916262d5457c8e0f0d3e0dd42618781138627044e485991a7a215c8628f8f05b22f8a93cd3471c1e270c4e089c910e234f469c88e310ae44ec21c87a707ca18dc1e4957119ce44a40318e3906ea06c4055907318ad36e641b8db9009e4c0c07393a30cb650bca75831f24f1554e39687f8a4f34d149ce927926aa49aca3289c51b1253c612494ef963a41e456554eb863e03fc1d5948d86564a3a040c081239936e61d480e7260650bc9d1865b137a1fe49268d590df24d547379465138634e436e84df0b9e03fc18f804d1ab24d547378d9524f236e4a2ace0716c94e761248b1aa607039ca179303273a0c7c39689eb04923a729cec3a9285e039c98193a30cb640cc3fc9455063e36549a2927929d652349ce8b62a9d74e7459e548da73a3dd6a038abb15ea3dd4593539d8df21e9c34f8817138634b469c80c90dba137c4eb939ca8ab03fc8f985cf05d20bc4995c8510ebd4c0e9d18673063e1e14a7a9263247e0ca430886d118320b0481440e781ce20da935d4b917362b6438f8b50a48349ac746512d85360f8286dc621225a186a818cba715fa2d145d6920715c13fbe9b2924d25be555c7f7935529dd039e19780e69cdf4934a784d599cde2db234cd0db160d0a2e9aa8b8d16762e445868b4f087e1c146ac40e7a6560a2ca1780e7064e1a6432d8677020e173c26f90189fdb4d5464c89c3138a34e46c48fed167a38545cc5019a68a32644e18d3920322d8c5b0899b16cd4066920903113364062853d24d0df21b74a7846998b9a55a434c81070c42186c046912ca06719cc33b8017260938268538a789c0f17a45a94d59971a2e3c7048a7881cf0a2c99580e716c62cd45b08b6716da2d946ac87630df60c9c583843f260627146c4903281cf4cac145942f01ce0c9c7034e1597362b643b18e14a89b0dd41be8ac6a8532b945888b031626481c5644e07a57a4934469872d1cde1fe49aa8373076e3f3c86d843f1c0e196c64c89c31a7a34e4a77944d0dba245c6e84e07887e17340748e071ba252341af4e07a6aa34f470350dba49a436c58840e786424cac1458e6f0caa039a94ac8110ab246c2937caf915d6545c57950db961a2c3c589951716093f3e5a094eb1675390694a8af89ba30dd41ad4491961a2c443b18b1281cf4d54a1783bf0ff20c9c37c924d065a3b046e8865b0cee4ca464c89c1138a21946c484910ec238344058e412152039c7e785110e8e049c30f827904d6098c1ed82f289230efc758864b100e184c07381bf17760c3ca1484909cdf49345d08b97175e2d6ca8b8ba89c834d5464c89c1138a21946c48745215137461968ec10b9617347d484b309e203f473a8649100e39bc4058621061e0f6ca2a4d4784021b4a64cd5532882554c71a9460852f15dc310428b86424caca17832705162d8c59a8aed16da3564583843f06ea3f1c86d84da851755bca178327065e0cb4190932b1d82390432d867326520a5c32588070c26272c5dd828b08620b8c24883c103c21fe437c8d4715fe2e8458c8ae316b62b1410c8c989a8f554c4e188711a72351c9378dd124d717a44f38b509a8f2b945818aab222e351a145d42f265655bc1908327065a0cbc720865b0ce60a2c14bc32f065a3b0419383210d663ac43b089cb027e187c6f484b31e86173c37c80e92ae62e845a38baf16322b8ca90829724d555d64b18bccaae74d54ab9926f2aea37465cd8af915ba37445d1526f967a2b349378b3eaaeb45bc21f89c3138a34f46c4835b1a4a0dd4563557396222c0c589954d15910a2eab7804f285e0cbc1968ec106420c9c72093290cb64cac324864b100e39bc30980e71f5a0a2c1f09231023e10c41b980e9064255ccaa98ba1168e2ebc58c8ae316b60a5ca5c835b20f2362446d5573938634f41ad95718bd22c12758ceb1102214948d84e419d82172c2e69569095e12cc07e8f430c3218843258e41037e1fdc918556fa85e0c8486d556d8c96201c4e5956b84021b3286dc729065e0cb419389bd1d820efc07295690cee070408385cf095e1b2c4e5880d1016436aab4c5cb0b9a12ccab3c6990c4155963fd8836aac70b9413a420d8aaa0832995c837285e3e36196832f1d8214c49958bf710163e32995d08d26563642ab0c5c9023d556e6bf955b0c3d552eaa59384aabf0894401555d8a5e187aaadc13f1f4d55661bf80f4939b41f44e65113967e530c88952fd971a2cec56b8b95171e1c1c97e555797222e345ca8b4f22022e3aaaac71116a14af65c68b91172e2b5c38392bcaaa74d5440f5365a6ca2d8a95cc5311afe40249e992b91f11554603580690f31553e6c98b32aa9b0c1471f526b979a258c69245218f0e14a49e992631afe4ae42908621028e49aaa11c6d101c21b32733d0af2a9a11ac8e78e670a5e1f1c3c49422aa9b42bc8449537239d552e30a83e0a0ef1c1483b4245a15e4224a9b8244931300644c4554987ee25da14bc79d105655245d793550f0a)))) (q (q (q (ReplayFast.packedGroup 6 0x19d41264d95a85e039c33a93a310563564290868508d242bc71592bf249a19043ce8e6f209a172c26f86dd12ca34e44c290a90ede36545b54d59811a309ca9b93c491eb50bc0738675064e4e8a320d55716c11486a1780e70cea4e8c415832d1f520ae4290864111ea3564a49868491eb50bc0738675274620ac7d482b911e9356684483db1929298633a930d0292173427894308c8320ac85788f48a4350bc073867527460c9c394824d9a6a052208dca612791039e08d80e7049a20c47f7424d8a42046c9d1865b01ce20c41268c4f1d6d09360738831023614846d3831f2641046e08d8d5901ce20c4a1785211eea433208dc11b0539089e57a8aff15fa4504579411b81ce50bc29093a30cee19cc4188d5920d20934957831326d24d9432d8db90662007c0ef81dd03b213ec13685cf0236190431a8227093a4ad43b087ff135e31c4a008ba1175e48a45cb422787c6123c113879d100626bc638940129ce2e849148bae9b73007405c94449ab350bc0738521274619dc3398d591d260ec419183251f0648fca428fa70d8a10641a78179274e14c40438db89f07039c2908d5929623a4a126c0e710621484126832b06523e447bac531257254c48508ecd80d601a43cd424d81ce0e94a178521274619dc339831f06560ca4766824d247e4d74043845b0a62275c2e48f74849b09340734f7586e20b9c7b0c2ef0ebd3b360738da7874a26f268dd4570ffd29c65cf8ae1162e086493e45218a42369c68d832714e2196c75bd26b269651944e189c51a7236249a7923b24823b3274aca05149e2a4c6064e0f93fa291c5458c0c94e3369ca178fa90572148468d8fef11eb19641968321040e1b3491f8c188cb3155c3cc45219b4e1484a17936511ea196c3398677065a29c2290cda701ce50bc1968521065e196433986771c1e11546dc4e0fa85e369c1968521065e196433b867301ce10246dc8295010e0f8429886132ab536e600c92e68cb350bc32c8fa89b4f20c40734d1b81ce20c41dd8d1b1b4e26f47f74da7a85e039c33b86730cb620c44b3832d1ab229c68348295065e3e442988c050ebe1d843ce8a7117422e7ca15914494e3365431a9145175e2e5c34f8a709b2b2e545d68b590d3e32f26accc4f01cd346e073883111ea3fbc627c3bb137923d60738831065a23d4a178f891f5254c4804832f1f2123d6a17832d01ce20c41978fa90a42196632c813f0c421734298803e903f17b455e45759d8203e42e744ab83da34da24dcd3505390bee4da8cdc853b0a745a485ed15610a762f4936c8293172c2e688512acd039e0738db909560a740a48b311f7a2e845a38baf16322b8c9bb8ac4829312ac6dc8149053a039c9d1865b103e270c4e48d3d10ae19546ca85750bd237520a4c4ab1b72039c17d849b26362ebc0a4908a85f712ac6dc80e72746196c40f89c31a7a19546dc80e72746196c40f89c31a7a12ac6ea926b285e0a744e28d8911ea272442b8d391b2a1e9c6ac8373189e48fc68d82fb1a1a1d84a42938b21ce4404a634c4f8f4e3754935883729e6439ca63907714f2549418284df189d365659e940715b246e455d4d59853a50bc0738db909564e8c32d881f138634f44e28d8911ea34e43fc88371a3748fc3d38dd524d6464487394c720ee29e4a92830509be3a14627cd55259523d6876939d189e3dd4a5c87a729e11956a648b2a8aeb4b3c5b084db226111ce58d8acb164a23d4580429d895636e4073829d09364c6c5d7908b076e1fe40a4872c853b12ac6dc80e72746196c2fd829d0e5a33ac40f89c31a7a49ac74a90ed273a313c39992791b4d0a766dc80e709564e8c32d881f138634f46ea89c51b1249ac0278575285e11cc33b8d1b076e20dc3fc923f06464644a6789570caa4d542c787e50fd61d8417a88110f7a108c2108559037e0a7409393d70249346e6dc80e709564e8c32d881f138634f46ea85e9189f2d8c967948e98730d6c7909404932f22740f9481fa3be383c9da881e895712ac41b476d966a2acc1bf8b068b331ca41da952c895712ac6dc942f01ce4e8c33b865b0b321db480c84df0b26173a3b6c6b3137a0dcc1da8f8318724e544e488570eda2cd45598b0715da2c7c0d98ce68edb4e544e48857138a36244e19355132e17b44388aad155e2aa44ea8a63143e2af45558ab1279a350c1f290751f161c142c5821d1f3254322ccc0e70eda1ccc25593a3047e36e4a17865b0b7e17ec2cc8c77268a38947ce8fc50df20ccc2f687a7155a346c50f8aab15722ac49e693028b33166461ccb311f7a53a45b645999f0616645b18b070f4e45aa2cccd95132e41342cc49979eea2cf23b6c72929e912ae07393a3047e36e432d942f0b7e17ec1df87f9137a1be44cb8d5919321a649aa89c31cde34e485384df0b9e03a425583330eda2d845b38b65163e1d8ca6d476da6aa32644e18d391c72493461c8d2d13823adc5c88b551746130c627893f1d4e1db47b04eb7a6aa32644e18d391c72493461c8d2d13824d1c703889110ca1d8c61e8c4d04fe3d8449f44ab9932270c69e93551cde1a6492684ab1d6e4b3c7d2cb351ba22bb275bcfcf087e374493749978df208fc2df85fb0e66166419983230e6e1be44cb8b1b166a2cf45198b4116062ccc7d28b3b1c1e3adc981c4c30b1e45cc705869f138608743bb8efd1a5a) (ReplayFast.packedGroup 6 0x3348948ca510f5340e1db8bcf01c21fe24c9c991077e357c3fc879301c240e45e785b90c463dc405e869892ab2c1430bc5dd161104465898e6d1b262c42009c675105e50dc415867524ae19d49418675105e20ac33c867b104204449b78859002607041f58d030ec24eb43ac875704f214a430b899308660f2447088f7212a255405a85b6932719ec33c90d124ce264c9e38427016a4ffa681c04d280a4a4c84a837f11f623e469e89b11a06352485d859915dd4dbea1b925726de530ea6390e90ee62ae45b893cb16194dbe941936f280b2ad42ee8ab0a6df4dbc949cb050bca2c2275dd4c71d0a531493592930ee64a0c2b783eb136a26dca8a8d3d1b12163c85d8ddf1d76340c56441118cea20ac41792570222373e5a08b3f0eca5012088c675298e20bc4158dcf25063dc485381111cda1d942198abd16ea530c07794449b9f53246e78dff809a16626e7d28324ae26446e78dff0f3e531459e54c9a57e495ca0292830ade26dc4dd8d8910ae48ec84a9254a98f2afc5898b7716564f2e9e59094a98b2aec56c8b73164e2c3c9e58a9ca6df4dbc2b754918ee6304a75fc9b5137621c442b8ebf2155523e34f8bf8a6b7493c9ad5485a8ee427457354598e7e1d7aa02cb41280a2cfa4b1c96320f151161ad88d523d150a6a1c8b26a7e313448fc4ebf87f60cda6e7d26b24ae4a0ca1489911bfe1d94a0286a723a62b62088c6752506495c4178f7128ee04444da89b70c4634e46c48dab24760dd48fe8d5d025202f49f84111a506495c9618f71283e26d44db89bb1a7a34e46c488571b5648ec67383750d3210cc6e794c502223afa9f8d3f10b753dc67b88af4a857304c5fc8f1b21062b3aa14d28324ae26446ff8765280a0fac7428bb8a80b2cf4aa78b36932326445cd4bb9a4d637fc3b28bb915762b6459e8305036655025dccdff24d62ee44c28e012a2a2cca49bccb30b1e24da9dec79301c14eee56d8acf1b262b4a9d1c58f1462241c3f250d58f8a43529cec7c3294d4e3e27c90eca6ef31047a1820700da13529b4cb1d16561c7c565535da28212cc8764cd3849a334c070512d8a6243c2738c7c50ebd02261268853011219ec235882f244a20ac196814508d619ec04583210c3639c415c912c9d97007c00b84f90f9a3b2a044c853011235ce33a942e8113214c126918d065e35cc1968088a3f7260c6ef4089849a1c8c197824d10a646340448019013a5444a3f895900421e743e0897d1f131a84a71408990a609340448beb10563e228c6c46922bd35ce6b98017049a214c3e586ef1d6313dca174d7390a609340218c3f2572457c00c4c3f8f9613cc3774bbb9a7a3742429d18d1d62214a4a3cd73102d214e8fd824d10a6251c61f8016928f09348c68bbb23f620c49ae872310a61be49b4809d2a223cf400c801512b21e7431a89470042163ca5e536990a61c9ca2e8327046d4d767c690ed0d124ce627a9378a3f72eec418832d049a47ec391879301c22eec8c69459003a2fac00c933923de1a2299cc455186212d430b85251da947ee196824d231a3e34197935ca2632d1421f8b169f1b15f42c086ee97770cb441b918d22622eec758c677285d2eee8c68bbb1f1a1a225ddc24d231a0cbc9ae945326721a248f791fb18623ac45dd83e1100e4da48d84eb1849a0cbc30986171d6212d4669c55519a54da6292861e90a71f1414a875f0a62214a9aec68923de43b2170c2e505c21bc29a5cb9714d22d6a175c2e705d61bc2898d18d049a023ca2e857d0b021bbc3939130a6430ddc588531d95e64c365b88b0d1a222ae2818d03117294a5e94b8b76a48349045b35069976a41a458b530396aa1e845a952fd9f422e5a834cb45087e41a26c7c1471b1e308a738ce710c3530fe2978c3ea5971a843d0863e987f1f0c61f4d178af615dc68b4d8fa922363a95cd0ed0106137437852af865e010a953c2f10fa949e695394288c7f1d1431f88188087010402186f2a31b0cb4126918d285d2fae2798beaa4df13dc2e5516b865a45aa177c6f30dde0bbc3ea52418f422d92914c43f1f8d477e32491b1100e192c5fb82912a953f3e59d8b3f0d423f3a8c8cb07160a2c4458686a1197943b63798dd70ddd30ee39384f9187643b28c6c32f22d747bc2e551418af615dc3775131864e43da881c6f10afe1bca876c4f900821bca873c985136a34946cb8adaa14f520ca895019a0324ac26d3cda715850d561aa9018a1171a9c3a34d3b973e2ed45d68b4515c22c5c5d383551a762f32834cbb5172a2eb45a28ae11a662e9a80cd3bb16793fbe13c82f29f23206c01188009f0703bc5574f75803e3d0a75bc2911f4e1d72737ca610d9615440374db9a71e2dca6d3cabb157e0fa455c4d95a882513c21f83e91675298636782c30d950d569aa835491eb2c649de8b0e8d330dd4aaf4641865e0cb4042452181160234a9943dda57e4bf45c8424d81ce20bca1780e70cea4e8c47a8d59065e29841268ceb22050936a1780e70cea4e8c47a882b1b2a3ea429083dd14c20934935924d0d3219043118da694c31484a1780e70cea4e8c4158d9507ba190447a8699249a3ea431186f914c20c8c6d3c675261a173426f84f101d250742188db91b4e2cf457a8dcf173d36e659a8b6b1b9e2bb26d3cda7263a17a45aa8b3316a60dd48c64da7975a2d64a8b8ba6849b)) (q (ReplayFast.packedGroup 6 0xf767008b4a829319e433d88250c2213fca0b8329096a021a088c013064e004c417882b1b9e04447b8814907524aec122c6790cf62094a0b822b06e20cac7484149a57e09145f689b5136e37346c48add159e2b647008ada82230c7c009402d8cf219ec00c4013905620bc009802d168a0f7408886750b96137c5d68b9f174e1e7c5ac81490e0a163c6ad8d39130a1f9483c92bf1abe2b821eed0af065a2f4c6098f3c822320ac7fd802d802600b433a85cd105635643e985cb01d220bc0a48fa910a2340c197862302220cb46af8ec124d6134493b85b91c5602f408c879d07ba2d04599921f167d0f764d189ad17322c3c57a876507b926b64d683fb222e557a4d6cae5158e44fca268d4c93472c4c4c88af88223172c2e689410b7202f408c8c4902211f4e8578c131ce9044695f8111167a2d045998b3f0b1e1e7ca5e411182221f4c5878af513230fec34c47d38fa62644112c3fb213a0dd4112499195e6401c5758af70ede260c70047d3960a2b94588858f07f61f4a4a0c4af270504464d98af8805b004c016832d022242bc7338bd318260d1e2ee895882230444a3742ff973649ac6ef8ad8822300b417f8f71105e373c0888d5f099626441a3894116950d1e1a3894116a50d1e6c9830b8bc22ac2088c2ff1ee204444178dcf24d60c2c1a389918eca4baa1a3d3bb060a12545a983471a150f761ba83fb0ff248fc5dc430b86ea0fec54b8a5314122ddc5aa925317462b74353916512ca26c465b89151006398454283370b42167c31c830a848b4ac41ee40c59a5a328a04fcaa70bc22b4a016c013105e00b46e7809f104a208c9e09534805b004c415882f018a2644857832d17a63044016882b00260314681882f13220cb462b83fb13c61cb493587f908e20dcc4d18b8d048a2b642188c5e93470fec4178ead135a1dcc2ee89a3159d26b6a9c92c915ae422410c84311359315e5e990af1826402a4f1c82f00260cb45e98c11215e340c5cd8b1316ee2d549298b9115f20dd482689e315ba00b61df90f3005a304e33c87c7278100b600a8019005930460df8171233d2f4e046949293c71a7c8b281ed2955264668192bf1ee20fec4d989e317322d445878b8d0e220dd44c849e3a57e340c7b889b302220dd41fd8793257e278c1df87f901c22ee62da85b90c4602f4524c2252139278e95f8ead07ba268c5678d9315b526ce1fd8b9b16262e445d18375209a2646a198c112089031600980c5064242bc751948313222ac45a58aeb036603bca228431211254dc4ac49918bea177455a4989a9262622062c0c512872aec32ac5f516a1031641592bf02220bfca418f7107f619541fd894113da28dc53d8ab116962d4c5a781b301de1e7c37d9445208a54fc5e98c13087a03142c48f9292830fec382858f25f21f4e3cf8c128cab493454b8a5314122afc5bb8b5517222e8c8268bdf286633f482284c1136a0314467892710c6079c6824599956217845a54111960a04445844471960a2b945868ac90b1e1dcc6e68d8285ff0c8400942e595762dcc2f28b5081032af45ba85e516a5004e009917b105e2edc0408013094a1fe41df882f1056340c87f935324d60fec1728b21164e2cac5808b1d159613941828219135a10c4414879d21090b960408013094a1fe41df882f1056340c87f935306e617ec172946f07f6545430b8f070bba2b4a172c3fb17362c4c4c893dd15ba195439989b311ae34f417f8cb711c623ec19b82e506710206009917b01010b961fd91e9248a336c0d881c9014e315a171c71321f90206415808124ad09c684991a31d9102064179437009a004c252882f010216644a182e3105209c49e289410c42424c3a7956a84e3004c41784a5009a02044a182e31052166413890890f922922138c04d094a3dc41fd90a705ca023c2bd861921e2188c8d1801b19ba080411e89b7137609c46c4885705ea33dc92a42e5894a375c3e98def05ca4aac1388e830b6d0b8e171819f2126080423889938f121b32238d32514c10b8e98c847101060b8c13882012126468c97749438b32004c2528dd8928304ec0a18fa723aa0cc22ccd4c7009a20bc2cc8323298a264c1928bb9211213fc4f1926712863de44a04bb9864a0c8c98c84ff13c64d6a4c9d4c7298a3a14a6e86a70f3e4a0c1f58bb88103531c0268013105e530c75d899310521e740408df127063afc5908b27163a2c94382948e9d7f0faca3b89bb10ae42ac8538c0f2089020625283b51d8e20a425280810af6188405d90f0810302046eb95629327530ca6384a5086240e44c9819f0c36188ca4289b5136e26ec4388d3d10ae42ac94583fb214e39cc19b8c5b261a540c5558ab5143e079c34f86fb27f6417a4c9d319086211c4041899305c60dcc13881e11d7e15bc5908b01155a2b9c07781b3288940e625283b513263b1e04591cd064608f24c9d31908e2020c7634013905620bc33a86790cf620840098ffb13262eda187c28d061e0bca4c9cd03132640e442c85b701a6036c1988fa7275940e69528a1d12aa3c2c8fe812910b2187a652c0d30b71264e6818f7107f625544c98375194a357ca6e943f136a34f485d8e6d8bba3752652d2bf194a2c845938b291b262c72681d0ef01ba0edc9db8d02994b0fac08785a90bf64afc3c98d031ee215bc8fe8375208a26d405381551a7a) (ReplayFast.packedGroup 6 0x1c3c5ca4297802630344149285182643dc68a8dc7052e1bda62fc01f03b2532c2a886d098931b0c0704c3b8c32023c0458de928cd304e046819f08de436c310801f0966410a606d15f08c220ea5e9cbad174e2a445ca4a4181161a2a4d1cdaf1fe925065998b051fea2b3a404c4c118191f4e190832d0026134400c846b028a20ec11d8ed505761b4238cc32d21651bd62038311093919ee57c8d0b15d519e6268832d255d11de8a0861888e30cb43658a611f6a37d4957436b80264a6a1b1c1b91b7d0c3e38a8717159d015e1169210805b20ec009c0130daa20bc02b86750b9a172c27b84f5105600b412287c1244a433405c8ec1086211d41b5808325724eb4608810722c21c8c3fb868b0ec2013c0938623017a0d8c5d68b45162e5134187436386c62d04589944d25fd0d8e37c836316362c0c7af8acd23d62ba21b1c471289a1c646248ae7158e163c80e91fa848b44e429a90db00d6430a016c0130cea172c27a84f7065a00b46c78ec080af004c417824500ae1f04016840d0cf219ec1b1809d25ea30c478c9458881b1f0491289ad08ee13e453286ef24ea0bb4972436380ae00b400987c10cf219ec42c8ecb013a16ec9d380b527b100b600987c1065a42bc1978c13148200b4a994057848a004c417836300ae1c8c20686f509a21f4c4d690db25ea4e3c05d86f3011630ec87b47d38cf219ec9c746f594c21b3c8d1834103b216ec369c0b5066110360098723065a20ac190832f0086134453086cb1e86468c6af85bb2aa200ba02bc6d300ae0d8c12280130fee10344a09383003a007ca8283b506611b4e02b873f06c6004c3fb840d231a4e0c61f8498881b0d8c02b87f7002619e433d92f521d9015e02b8363048a004c41790bf0b6a16e43c991a3081a340c1df80d3084e0cc40ef81d9058e0c6c047808b1d9510362dc805706c60914009882f081a26b41a191f9206a007486d440d8b6a188c85f805706c60914009882f0cf219ec2068727076a47e4410801d002a13e411686f4881b119c95f88d30819015e009832d06c60dcc122882f1012463485f85b50b724afc31180bd0fa6340c1df88d3046e1fdc02b8bad168a2d645708ba7172a2bf49b5858f1bbe1a847a6898280af015c5a086d31675015e4d18c7f00ad1f4e4178363048a1f4c5e94c578362121a624c71915d52f4e19083c090130d8c12290bf0b6a16e405e8bd31a06184c31192bf0cf619e41b1837300261fdc4128821234e0bac1f083e3101226d4438833925412f4e2dc882f13321f4e1da87d293330d0c1e0436380263e141b187f910564ef21b1c01313320d8c3918a610d96468c41585bb0f3215449d34bb98e223432542c829033e436c31084b30ddd29260458829033e436c310801f09664b924d6c7cb28950d8e417801306c6398c4cc824511a642fc2da92bf0c461034233cbad298e2d02206d2c7176e10344db89bb1b12215c23383051a162c1454e8b1c9333004c7c2899906c70914009882f06c6398c510867b009e50924ccc3210fa70cbc8fc471987f629221b1c24500261b544178d031cc61fe485f85b50b724afc0278623017a0d8ca5288290f3a40c438c89a316811c6602b8f5f0da72ccc59f8ae9159a13fe350904680af234c8738d2d00ae260c4d8909d227d0d8e60890f2848b004c19482450f820cac1938a410a62274c8d1882b19964fe2122c013065209141d5839f06c61c8c19593f100850d8e122801309fe1cfc19383630cf24bd4369864327651b4e26b802d0f9a41221b1c94106c61fdc37944ff873e0eac27f424580260ca438c804d0fa61c8c18f832b008613447a182450da51f4e19387d328921fe417c93bc8fa71f4c38cc0131f0a1c62088c11121e1015e46990a90fca1f9c94492c91462015a4c4c22f23991f4e195831f23f11c66009882f1a06398c3fc882b257e1e4c07085b50b72188c05e83270fa62d145ac8ae1174e2e545978afd0d421c623e9cbb708ce4a841c487d288cf50d4569411186d2345c8c14013822219d4009832722f50c3e5a28ae1172a2cbc57e8305045707b40a4c3e51fcd04464158ffb00260d441948111063e052419593f113310446009811108ce0c3c1158821143a21649d94951955217d457547d39aba42745928f55159508ae4158013073e0ea493583730456119c1a8882f04e21f4c25b93830e7e007466591150c4244b43ce862302523aac4c4895116363c6c59d92c329212626a5d90fd15e52546150873307f6200c4da89af1a5a21c44708337223e50e499193b1086a09e40e48d2f22b622f43b088a1210637740f947d3802613fe19591f8861f0444115801308ce1fe43968245094908ae009846707561fe439684a50cf219ec4128821143a505c9d9822b061e468a233c35108ce42bc196908913110446009831f0026044427f8149105e373c7b883fb06520d44542837307521f4ca2484d10b6e188c98a89b71376362442b9113135a1a9c1958950950b0fec4de87f9247e1f4c1c589e387122a9a369d2d5040209dc15f86d2935b132c3b2926b135a2d444d9c58f05fd26b61fd84950f3e50ac56947d38b6a16e431180bd2abd13fe19380128293004c1d587f9247e16d42dc80d3064e129433c867b104a184427f94171e2a0ca40434111802620ac3c9811107561fe407085b50b72034c0a483270949))) (q (q (ReplayFast.packedGroup 6 0x196c4b18c3f178a19cc33b808706f631ae32d90bf274212dc1908af312fa2bda043c64500261fd44cf89a5133a32cc6c48c71272a347c9218b8f010e1d8419084550c8a42fc25b922728f60f7c8548313045a406a5e2cbc50c8a31ac1bd8a5898d71fd44ce8c711a3e3b4a61fc64500262c645d48b97187e4c2c1c390ef158930fe6178a9d896e42fa28ac0130a2926b65c98b9725fa4e1c6da42ed85da2da24bec6a10ec6492468f4963802620e232cce3316cd18f61bf8ac089870814366447180324b8a206c13727d904ee3e494be82231c9479f409daaa21b32043c019002a005c4be4013802635cc0438e67049a022404e9225105e10340888ec921ea173409d440d9cce35cc009824d013a20bc91289630112021c20690f50b9a004c73380871ae6093404e896302761036764852f1cca525c9ce413b8026399c6b9824d013a20bc044840c813b35cc7338013049a258c044809d0e46345c30c86210276537a15ccb6b163e2c1c5b38ad1048b0fac54e907d10090446009824d0e4630fc881811118820cac9d2413b8026399c1268963013a1c8c68b8d730c32188415c86590276526c037411180260224126882f135902760098e67049a35cc04e900b022231ac4b180131cce35cc04e8111257e1e74417808908e2004c7338d73013a402c0888963257e1e744178089048a18f42618129188538ce7198b6a89f312cc27c44718c46502430d84ed0252144423884c389863f3a542c0e906c12926219837506ad130e95f8e6f257e130c8fe8ebb174d09165b58b6716c2160c80e8b48822320a4237808d002609345248a84813b004c7338089049a021c122882f1046402c088809ca03b1c44a5e500b802650ba122ce67002609340438d7310521e743e5824492c720ac733447196ca2d9c5b0858316921c442388a908a47258c6a24111811a13dc088852322f93e9659e8b5120f22b627b8cfa5160d3cf615c854521c50f9e1f38be298d747b46358f1b86520cac8f7463d96522cac5928f8916390fd646c863d07e937263d58dc89d97076c11b4ec9a44a1f04237809c9d8f086412b4ebf8d261faa75dcb591f122e52756c13707993aae816913c9d470c0c3b487e69d2304fc4e54dc9843e37221f3d02d07cd3a0e11792109cbb2ca42198b10885310a45864e2b9c562ca26face5d167d1c6e38d871d159d091600a82449a2b08a48814c7f92b22eac5c887158e2a2d524accd1518fe2d5a261c49123210bb65ab84c317250916a888019002e2564a3f897d1f120082043cd730026399c126808922be1f34174882b010e09146e692b50ebe1c8ca9885510f36173430d8069218509167338d73010e004c126808b0f9a02248af82ed1bea023c12240879ae6022c0098e67049a1f34044915f05da37d404791b7011e004c733824d0f9a35cc8af82ed011602246fa808721b539be5d691fd1625021e045808f1d9602ec0434c438c42310c2e54e6780263e040098e1c9a2b1c3c68a4e5d966629a459d4e2b963a29a45924bc987022f222c5c58b261d0f9e4f78f9318160f9c2424df5803a1bdc25990f09bdf1c9c86a4de58f0a540462486d09ae7004c6b94907920e342a6ecca311675160e2c18b669b9f0c445a8871b17353736045808f257248926dfcc11023d305e60b87f49b1f29ac4a98a669b071dcc57c4d5995c21dcc56e4cf7955a33dc58d4cc78ee61a7c88687fe9787358c6634bc197822f0c57d4d4da7a245545544d05816a42ca63dcba7175a3acc5cf4c5fa8920be2621c5770966436a61dcc7b0fe930365d68af907e22caa5fac2a7188640ea384cba70d422e52342ce03102119d658e8b25248e2c822f8cd4515b90e761ce861a88ef17c41e6436b91b241f48a543118e061c245aa42978b1e1e7c3f2401386d611dc14b801322f500b618a8e5c802700b4009867506d6468c23b829708b2101c7158d591bd6172c2e6941d0afe12bc34283110b720464851402d8cea19140164bbd977a1fd2520c1fb0d990da638183688d17272c037881105821b3233ac29708ee3ea41b5449381ba0d3a23bc0130925118e23691f286d31c6c5a84297852e0dac33a8a410f8219d48c693c1184e027214bc47706d619d414b87cb0f9a0da423186450d16345c3e9d1390b991a2e1b582970cea2fd2238d3e50fc9118e30c861b2772317c05d946723de500a1b4c675065a0cbc19091ef2162174c26884990a4a006407e847125aa1c941b486450fa50a5e23b836b0cea004c715868b1876191c3218645052e303441d8725242208a423191d10ddd30ee71586750c32186c61d948b033e027462491408d1719d40098de50c8a0da2088c675011e13dc4d691dd0221050e0a190da88ef11dc1b5868b0cea1f2c2e584f5048b09142e6468b88ee0dac345867524de19d46828013013a30343228c3a88ef0dac345867508ee1f2c6c7916a88ef19d48c68013184e37948d3864508ed1a2e1b586750d162fd4322801306d619d46068e2b1076118c937809c97eb1b9c2e5468b86d619d430c861b0e7e0da45fa86e728061a2a5fac6750c36522471543698cea186c30c918d184605141b48718948329043e092250026468c3229487181a20ec231809c948348943e08bf50c3629040cf809c9a2f45046f486cb2aa239ba68ac71b169d34160468a8498ff1c445c94c13975a) (ReplayFast.packedGroup 6 0x2442da8e051016351a14fc3e51f2a339a056c0911a6a31dc3fc83a901590a2e5958b2513362c9a136c1a522f108f65728aab1606416458040ad8162417c6f34091906220ac39487f70e4e024490b80ad01fe3d2c5ed8de70afa288485f8fad0d0e359423a826306e102b641880ad1c0a16d42db80db01a601bc2aa84cd1d820cb434240ad90561be441880ad0b9e172c07480f901fa196c11e826d26aa32644e189c51a7a3624248850305162cec579829f1619140ea278b4115f23744589428b85163432248caeb16662c1414fc43f1ba10a2e7208763092251846e88b3e84db2ebc5cb8b5b04da2e8211ec06917ee50640348bf70d0e15e4a83823c84db1a7c2c78ba9232e1d8c3f289851a5a34e475385030db902b6036882b021e1be441884df10a22a2465285b90b6a42fc05e8623101602b49c2924d04da2ebc5cb8b5b17422ea42c791970dba1d8c695426da49a4d54145829f102e2064136866116710a7e4e189c51a72362436e8b9b16a22e642c787630fc909b621f944f28c22c2c58284910cc2163c71f8483129102b60368a890b6a202c42884df10561be441885bf015a08f49aa8331003e13ec2be85cd01d20a7c926826c853f2c6c59f8e09167909b613689c31a7a34e436e944115ea3744587426d902e368428a423d9be24eac76040ad94be2a8c5d78b47172e2e8457f8b311f7a2c6434f83e506ea0ce446888cb196e25a45ff892511f21b7489480ad1f1e1ea478040918e4e1ca437c8831105642142da80b1217e188c702880f10160c8419181ff063e02442e685cf0cb615f474b84df10a21a1c3ab808b249a0a7c16382f5047a09b45d78b47172e2d6c5d481b30b1e1d8c4a6426da6aa195211ecac515762ae455f8aad132a36ea048d0850b6a381439380b10fee07fc18f804d06460c8485f8a210e521be4418882b01d2164c04581a5047a172c13684df012249347088ac515762ab455e8e09932a3822708d08926aa195428a8e11138634e436e90a78cc22e0232acea9138634e436e8654a1132ebc5a38ba117523ef48a48b18a10b1c9c3948de720be0c7c3938de70e52417c08190850b962a24035864d005e16da842c7290e7e3b6c3938de720be041425b87f70df220c4415865b1d2e1a1c04790850b6e193440584d717ba0c9c74c908915722afc4be8abca1134df44e48857211217d4a7b50898bea2c72842c103009a00bc035806909ae0c6400f803106da09b2831cf2d20ad3b6e17c86451db5379e6f385cca0bf411c824c08d034a25742e55047a2f2041c2db801d2087193426b40b18b7247e4058801d20731734a0885ce96fb17845be503193ae348e69190609fc3049c09185bd02ea3f82612c7751849370e5d08707163208641bb8aa314be1ffca5e89b51a7a370c6becb191afa2e8280ec1d51e391c661978718a03713842718be6848331343f38a6d055209049ef500b96c218945bf4f619af62e243128b6a9da720948fa400f87f6003a764d2fd29cd14d68a08534940f281c7b04cc3834a1a0a344ccc317ae117426e46838d06004c3444ebb8cfa172a75acbab173a30245d24e7d8772036408b8e7c825f004c0974e7d882e527c0374275845a0c4c13a4e759af6200a737c417242a01ba6dccdb916f9043600e810c9ccf2d6c6b992c09c6713445104d739abe013c650c0df076e46840934c9f993e398c1264c9f877e4d12635cb6d0b6a1fe47c2923e987f1e14a7a8c3f0afe1b9c3eb885127a530fe3ab87590966214499f87250da248844df4bc583be38dc3ac85510ebd2a761fd830520d6121250dc3fb087e33740af89bb10e234f442b833720c6403226cc4d90b6926b65808d4915c91ede0ee91030de21f143a784ed002d1c565968d5d15f518764108823035100fe2e585cf0cfa19fc05c803f1cea1f2471b45ef8f8e1f0427d41fd9f4e1b4410281fd22da153c03745158c8a0e1e3308b22849752bc871416b802604bc62485b50499021e043824b1f022ec43228013217e0be49d09227248605ac4e5424ba096092c70e4183830a060c1ad424ba0aa021c4b1824b0cb60e1c1b486450be614543fa85f7156243bc9404515933a31c49a143878cb614541c386f9217e19e49d04387870e4e2228acca109a20c941918c9e870f463c3d08db506f6404a125c0131e91021e0438ba500262ecc5d587a11726092c5b48f8916ad092e5c98ba500262ecc5d5865b0bf625642d487a11a3e27044328a91138a36243b187e50b12163c5fa897c810f258c23e865b002617ec0438bb5174e2eb45ca8c130495021e4b18087070e17bc1c392d1070e2efc28a4387977e196c00986450c3a2ebc5899355070e36d230ec645177e196c009861d135a43bc73e461d987e4d545df847d0cb617ec1258b110c3a0ccc635461d95ee0dec6da408792c6021c2f7861d0e1e4b4230ed2d10a2b145423e865b0bf61874125c7a11a3e25f435087631b6a270c4e089c51c7e34b44328d890d7a2a4461e87e504960aa42ae903b05964fd2043c08717221c5458986450cb6177c5bb86770ce611c43db87f5070f0e1c1bd8abf21de2be23dbc2c917461a840098baf1626294c54b86450bf6267c4ce8cb310ca31c49ca8eb5102e396492187b70ec20c845f186bd1d4e2be445d891b0fa2079c81d82850e95021e4ac865b187e021c54e8a1a810f)) (q (ReplayFast.packedGroup 6 0xa4c3e282f28a3b173c89f85ca89bb1b34365820509a601ba23dcac50f422af2177c015046e5172174cf8d21d909ce28e939684c340545d7425f8aa2458c2e1425b8cc254720a7c727075a1fe208ec66116b5034686489fc8083053c0688041064642ca020c041007a13d4a174041829e034401e8083023a3e9c106825b0f861bdc1148e210081096e1d6825f0dde1bdc116826304b6529400a425f807a020c08e8fa7041a1d3c3e28015096a493a0a7c3ad069e053c0dc826104be1f0c133c7c5002909860a781b9075a020c08e8e6f0aa2462c01e8eb1294200541308def10664894341832523dd053e1d68083023a39bc2a8834f1f4e462c01e820d029e0994093414f864a053a12fc6ef04be1bda130c2611ce200520a7c3ad093a52840a74261a2ce0ba40ebc4570029053e8598321096a459c3af84dd0346048208ec06b00d2106406c922b0f35020e1d6841b04e6020c5fb878d037603641a794a1063e0c8419290b3105a202c0be811d093a46a40cf847b029e14c4738411d8626099c13281d7033a0472041c3ad04e6106c01e882d0106462c1a7922b29420c7ca76820d064a06dc25a826123de09a4828945e84c350bc8f786ef29660bba041c03d04e603644e5820d01a20c8c859882d010609848f784b50aa239f42e74261807a50ba12dc22d04c20d8c00a408381a20c7c19090d9266650bc8f786f704b6020a161c6f122061f52139c8311bd5096e0d38df283af00549ae8fc2836f0c8c192945281c71e845d540438aaa096a01ec03d036e0c941918043075a038c6d18e0d04b61e5c73782c301ba075c3cb40e3875a13442aa8e0d0f2e39bc16180dd04e500f618f83ad06661c9c39280e30aaa2a24376803d1c1a39bc06e90e50caa296201ed18300791bb6392855509ae1e4c8758ccb007a1ba406e804d26a1038e071825b8aae16d2071c725064a0c7c1908323075a105c12d87931c1a1e5c8598e6f062a037402693510dd612d441686ed0a6e038c2da46ed811a4ccc0de849c84b70c94191803d01be03745fb806f009a4d44375804113ae39da0dbc03d06920c8c06f8bf701ba035c1d6804304e606dc12d45c38e9e1bba139c55504b701bc0ebc04d0b8506de86a806d0aa2432c25a86ed009a09ca01ed24921aa00f48ca83ad23164dd43cd403da4920eb48c5878517ee00f4702834f29420c8419290b303ae16ec25794590de61f0c12d8dd7036e05f40cf849ca4930eb48c5924924a6495c4168bf7007a381418f834f02fa0c84133849d033e11ea924c725075a462c3e2822d2492462c3c58e050dee2a242dd52538e4a494c00a87c324ae00f4a508321064a42cc2968ec4a4af1c941d6918b24931514924879aa4a70eb48c581b717ee39bc2a292498aaa16f264acb690c5a2e1a339c66b171105be64a852f0ce618640b787c31cca274c5fb8544a473004c5b7522196f639ec55a8aef15a6337483e9546a43f2dfc3898ad4a3f70ea473151f5a74e48e430f4f5b9d3e3d6c79051f3803a47e284dc5f316653a3e0f3800b21360cdc0b08e8ea3db2d1c0098b38a3d719fc33e8014a3bf468c9fc51dd806e00e41ae8a2aa3ab205c16e881aa39f1c9c00451b78b1e18a4a5e51a78fb612328d0c46f00294646a878b668383053c0e0817ca313135c2dc4479811e11e28c1c0df17ed413682686dea2fb16d42db85550f9d1b16362931ea2f71dcc71e4f69969e1d8c5a94e439c862d821a3c7851ed10c6615f8318835f06bc1674019a3be005e5fb8810802b005400b80191d820d1c8e7400f887e0dd4007517580d20a448c2516b8b6a458630884b4a2b7476c5f9515599da5514aa4848ca29316e42a985b6a27f17240d290eca0030edc65080dd2186048c093883120013b768c48edca27b3c648ba86f2a2732f5c27a872506560ca4021512d8a321ecc3a24c8d991a1fd241ad0d702f6154c258883500dd443626885bb21ae1b42885ca8700262a8a87ac6650cba2c640098b0aa1e316dc2dc84d30cad439e192832306423b0426881fd049d438e0d881570919436e2da85b71bce34ac8bc86770b9543465878b190f4e4336330881699bf442c66f50c39942340c5e790ef0aa6195a858cec30d0d42be78c84f50e463e8c0ea825d26ed42ae0348656a11317d45a650858bea2d4a82fcab90bea2d3a823c28107913ef65da866117113e567678bb49cf739ec5bd4085a6224b9c0428a4525ed38fe675829c932b3ef44ca93b49c232c2c21f8b389c1328840374dbb87d620126a3d3570b7134ae6f3895d011a45e268acbb51e9e205a5ddccf5087e2eec4e148d58cc22c2a248c5b70b72154c26b801d095e3b8c08381a50b9502d66018aae815b20ac0488d3518ee02b424888d50c9a191468a8f8d0d0e06942e784f509ae16e405a91f89a2b172c2e684f50172135c8fc4c3991ee31c447d8d3d1d523d6c61c48d58922024469a87f9075231dc2da85b70caa12bc26b806b016a00ba32ac5cf0b9606948234491812234d441587f9075202b40268c771062124426984d10caa16dc46a85cd0b9e15f468a820103f201bc06a8ec09a2b1344a8086cd1ede272c3c88edb01aa1a1c76091bf01160c6246ad3d722f207e468a8229011654043ea9210815b02443fc83a91a6a02b42488de70caa16dc82491788cab3814405956a8a2b339c46a91288923) (ReplayFast.packedGroup 6 0x41e263ad1f115ad317e5998b4f16a634cc5674911810a0a722b5cb6716da160c58392411c15156e27a86ee884b2d6c6c98ba0869b05dc160834d084902160428c5f217d021685f86451062021459f8b4100262d1c2ad8b370cca12dc913813f27422cec4be87111665156e3228831002602145a38b3f16820c8457480ad0b6a16dc566856b017a036c9d08327167649e40f68c751461021632288310642004c0428af7175224442da82f9017a036c9d08b8f0ab602b456d838903da0c9c588946118f23f022add2eb010b0c842b5808500262ebc1908af90c8a16d417c80d30ab60cb48598a45095e196c19385cf162603a45dd455b865a004c0428baf16ee496c32285b5244e051417c80db01a612dc1908af919a22e4454b8a09106242cc522849f235e1a0c19387610ab651cc589944f13860dd46968d3d1d4e48dc37c8f8d1735334632289110b6a0be406d93a092230c842b5c645223102169d6864510620c8400985b5096e489c09f93a1010a0c9c2b580ad0e7e186432d9465138634b469c92690ec625f46ee95548ad74af43b19279122210fc6ee8cd12245021632285b5244e04fc9d08145106206fc17c8321206a051c9d687a1078e004c1968a45010a196c8d784af064e1d8417486f90fee1c9c027812501d24ed4563856b15e54ed6aa68bbb15914eb6190864500262bfc2da9227027e4e845cb93a515c6241c5ad53a5815a16129d0c4d3139646ca483c71f060a1d8c4838a30a73b2d4c83c8adaa4530864914539b8bd238329c1cacd1b3a2cfa914c7a724514df636a8ae9158e2bfc7ea9375887e3f2250dc38914353f9e21f8fe689570e242558bee9ffb111c7fe4da79b4e2b124f1d375155e278c5545375a6ea0e3c1c58acca6eb2ba41ca8ac6a6df0024556535d8f8e1f2400a4c3f970a19847464107a6ae1e149248723020e093461f882b26b7433c3c28851068e367c3ab50cf8b96173c0d28e970d0e15e43ab4c3f820e0c844158c3f063e07f62e585cf064a433a083d2490e461e1441581070b6a02c4510832103f9041e39184d11bce02e4760832903be041c3ae8759011651aa924c78526ae540492486b10ff20d040ec8d050e320be48c546b18f0a1b2ca8094f5267e0c8435852498f0a1b2ca8084d1099e12c4a7a832124914d5e056849b8e52126a9a1c6870b954ccea41939b15d137fe3948d351bfd4c962f6931f8bd22ac2986c6611c694bfe5b1908b16c94be618f832523de45da8d6c519235903ee00a80fb08ba3bfa97bc66116bd4bbe5c0859716c54b3e5a68597169145965bf859716c13fc656a859715a119562e585cf0caa06948bc85b891b74b3c5b6450591b625a445a88d719661a7c10c916503da48bc2828ff0a0c726545908ab515de2cdc584906319e94b9e578859715d94b8e59c8439164508f611e8b189faf3f5c57952c396222cfc8958b829ad32dcc3358b8093ff35a45bf491f95ca2c344ff8ac88cf70c14575871f0cf515ae9038ae71a6610fc1938ae48acf159c14288c1123e01f4337856a927b24f44c252bb8f42382a957c4391a263cb43dc52ab80d21e14811924f8646493a949c3b3263d0f9e21988db1a7a362447d8d0b19da1d9c1f35289a70a45d42bd90ac9deb2bbc77a866500262bfa6fbc3b50406044413b82bf1bed1b163628fa69bef080c6fb52858e3e47c2940d46d228242b293bc323064a42ca937c6611a3d130e3c884c2a4cf2d2483cc71f20f1495e2c08682a4a735b468f524f86420c948b684b1216549263ae946d137e46c46d19028a3e341e46b68da0a35335b440b5195874e47c278ec01f1e3941f683e848c80c72cc45508b310b52550c58c91950d961b3426984d103c208040fc806f216603542db86230c9e2ed412980632351465659886b30e661d84a908bb51a9226ec42b9194a3530de45625195976a357c4de8ac516620ea41dd8b19212a2d1a8c5c6cb0d9a51b44df9183a15a15ec3ac50ed86662e5c87690e4a27f0ccc8724dc38b1e370a876c333172e357c196832f27e242ca872c32d1e860cbc86cc4d12165435633c8f429eeb440c3798f1d25ea3dd22afc6fb0f52157c3f24479811a11e225ec841097a302a828c7f106b1409e3ac857b0eb939ae3e18e6aa0331d643af85510a65405633e85cc9f8715dc3af4f459df633d2758c5530b7139de06d817b0b6d399e182871304a135f627b8f8d0b95018e5b6806303c70ef43fc40639cce2bfc5108b1902ea05e43598b4707f60dd466e89b5137621c469e885700c6357c571804f03c6047c0748d7d0daa19e45988995204e292262ecccb20c23172635c62318d63b3a6bfcd7f0a9a1a2c39f42418df654243bb82409c1b2d545ac8b4f07d22d426d1c29d1c1a0224328882b1b460efc4de8e631cee169c3308e7c9cef02242d38e771cfb17a45a64e779cee0c9c89b4e778b2e38964e185e9169e2d4434f89269c1b0224328882b1b46188c51d8a7f13e22cd45af8b6716da198471283bf0ff22d242c189bd1cc61be45b08b630d3e1e9c3c08949102e06b40d889c51b123dfc9874df3877e398a6ebc54f22c511a623584690029368e04488310ca134563309144992f191c1264c2381aa42ca52cd115184642ca4ebc3fb20311f5668a8b9e8f8b18a43cbcc971c791bb63548f448b872ec45d98b43284e2cb2179c0150462)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c4193802126262caa265cc4109961a6607f8de688e32eb426c8b41188211c45e785b50b722be431180bd07f61a6458983ab1e962f6c3fc8837104a19f439691f709f511c66208de701fa346c41b87c70f9211c226ccb9116aa31041de882f175e20c45d681e30e5a136406d81bb0b6e049c311864702f609ac5c293010cc210c440d89c1136217746f18b77174621642dc4d1b8e7e346a26ccc410e5a0ef426c80dd1cde3ac48774d2381c2332c85b44d9905e2ebc62084d91a4503e607c8de71949348e5d68d95257e4d545c28d158c52345226ccc41105e132c26c86f50b6a216639f88591a37332c85b875690b33a5c6cf85ca8deb195c2a785570eae3ee486744d9988220bc01084cb175a2ebc5cd8b910d3e2d5437f86f51656303442c84d9088e1e74311911a8deb0ef4196832f1d8214c468d8fa90b6e16d430f93291bce13343e783db022e1bd268dcc5d0f3a14c431191a3270a1d848a287ff0cb626d42e58d391a4521662528a1d10b24282010cbad188220bc5d78b5516260ca4195802121820c9c194872d105e03fc7a58bdb1bce16bc32d93051d2e12cc2da8f0b1d8a188c68d4e358d3e0ddc3808f529c57004c3148b8493370df44cd4df5975e2e6c589944f1e5244da211c4231d1536f6042864505f2036c00b4d9383da3eea620c4cb12ae2c4c6c98013170a3104391872717222b740278dbd175a20bc5a0837d0c5237d459594a3136a21c47e28a0316ce400457c4df586422be44cdc1ed133536f64158d929883364c4158d3519d62be44ab8b13175a364c0098b85105e2d041ba862907f6333c0f08699017a2b7402781ed172229e436686cf188215546be85b721e205d4aa8811f0f8238dca184d939b26437402790011fb5364e57c8d931be62b741de8f8511a6013c4188bad175e50347ed8db1170a18a46de4db1877a1fe47c2883117d60cbc196937923de36c42e7936322d630c4070915b0f2536f63fc8f85172207b44ab8b1306ee2eb46de833b017a16dc2dc81270aa605d432b4dbd91a221c461089b511e21ffc5d1876126f213d48674ccf999e0cda6c9cb41175e255c6f9940d065a0cbc8f785cb0b9e196c07481689a6f49240424c539afa4de427a851c986b13d4a824a79803e13d489e499b9a6e33724abcf1b17b522560568c7a857b241448588b910de20fc0308c350cc61694512402f849a1fe437c8085002631242da8623005e2ea45da8ba116b62ebc3b2858f232e52f2017c24d0ff231242da8623010a004c41b89bd12ae1be40178327094a4aa432d90330162116c1d1820f28ae4c5493e402fa6aa093462485b523460a842dc80bd0c4611f451086f9010a00bc5d18a93140a2e9c5cc8adb1e6a2c445a98af70bba0ddc10c8b752abe3f1ca5e80b10806113c2268779021e3a544258667112a06d44a4402fa6aa02f412691a30c46312437c80851b7a1a9c53c8d9312d207844df82c1057a07ec4e2899b28ca206432d8431094a0cbc1f09301005e42cc30a8117096a173426f8aef193e314c5694dbd8df22e7c5cd8f312301364e009935518921be40428a7912d234e44e289851336519440c865b086212941978407005e1b4415f9301022e17347fd8b4b1c02496a53cc01326aa02149a78a7909be364c74687651a35364e32d86650b961e524abc24d0ff231242da91a30b72004c4de86f91b26035c1029355063e0c843688323094a255c3b090b30cb645ac9ca84df1386271469c8d890fca42a453c8f309b2b0a5c3964d93849a340c66fc0131d3125f606e8fe492df340c960429798ea25bc04287931b261be40708013010a4afc4be84251b7216d431187ff136a26dc4d78d391b1231c466f8ba9175e2e8414b8b5a99bf4afc9aa8e0d215234345cd8cd19c6a334453c4425a57e493421293551c1a337c4c38b9a9b2702140098c7a92fb021495f924d12f933c62ee8e0c884b2ea42128bae93af36544eb8f9098f71fe4516c3bb106d266e332946492fb2e540428013176a16a42fd897d133649924becbad173e1bec9798ba7145a25f44e189c1138a34e44328d890abe31ea4cdc085175a2e7c37d8013176a4bcc5d385a90bf6196c98485cb09be266c67889651a7221944c28c7b98f61f942c78bf499a3196c6de4cc3a6662aac572838b1605327e87a8b088287050c310931123f131d673183bb010a15aa5f5c0fd212d25be14e89119be60932018c72707520ca40268ed912de0af4018456b802620da0a1c01d011a050a0dbc32325f104260098c9e810b021414e88310212201c2b58085049a0c8c0098325036e24449388cd123de45842e549118e46130a429c04f1fc915ae042856b18ea50ba2b5c085049a004c4298df3132a092463c931a82d32ebc5898bbb15f104264888085049a15ac1d581091cc6013a084c56b063e15ac48883ab0ff215ac042824d06520cac859891118ea0eac009885319a62fac9478cc30c3605a40844c75875609346f980ff18bf0c7c027948c8ad72444042824d0026214c6f9856b0e4633ac6f88c4103b24dda2b5c013010a214c4888831049a37cc6c98fdb11a631d462f8e430ad62c7a63ac8d3132a256c6598c7113063b243b19053168e2b8c78b8b5a98bf2654715934b1bea234c62f87a114d231d26c9c08528a93346042942e98f32ca45958b1b15962c743d090531ada) (q (ReplayFast.packedGroup 6 0x35744da89b7137621c469e8d8910ae11bca2693e70cf647741828ddf0d3645526bfcaf5167a3cc484e8e1b05fd357684e8e3d15e119465b9870715a511be5648f1716090d960b980e50d8a0cb438c8f43095e0d94a1784279dbe172a1b2c0c70f0e023c3e48e3726ee3d0c6f884b120cd039636280e5285d0cae18281c19c36342a072c82f0f0a031c362865102e63e9c1938329084e0cac85983651e861fdc07c80e50382022c23781051dfd0d9636184af0ff20d942e746c58d8a3e9c1948a2106564362692c9b519aa349a64bcd0d1a4a2cca62fc5e115511b160638fa70f0e1b145108de709a202e4760803f03be458c2f7875e8d8b20bc0b980c70f0a1d84362802118be2dec5b98aef15a639ec5a58b370b1e54f42de4c5f8f0a3e9c0638173105e1b1406d804f0ec2325c1928127246a1fdc872842718be05f44da90ff0c464d4c6a5d3e11009325e3c28fa7018e05cc41786c501b6467a62fcd3d1cd91b1618586c497a302e408546c596ee488459b430b8bba0c2a192c0db023d05cea938323064a42cc7d3817301be2f420b9c29d009e05ca15cc2b9166905ce1db8fa701b21fe409381730d89310621991ba981f3a145578acd07062c0a516cb0916f62dcc5908ad31ef22cda488c941163923365b58b5f163e2acc8dd8b348f6f4c648e545c38cd62c2421f8b368b7b1c1c6ef433197362c9c5c08ad915762cf418292ae81cf198456a40c79f4e004c06385bd0662039c64b8d4a866316f4063833107623e12198c0130f0a20da06ac20f0ded031e46685c3018e1e2426c8c0f2412468c7d387230f6e035419848cd818e3e9ca72801309b2233498d8c410bee4a62466c789018e468c2e187870f0a43ac3db878909b2031c60791a31f4e42cc06ac0d50b6d031e4668911272e1d843c2801309b22444516929d18be2cc45b68ac515c62bfc1c780c71ab9317e97085ed188128b63c280130b8627465168e629223244426c80131d25244646689d112222da24e8c9111f65233600987851b95170e00987851b9609c6009878509b21e243b08271175a2ebc5d58b2b15f2039c6a48009181e26bc394889518e2496c948940084e3004c3c284d90f123e9c13894e5049a50bc5b48bb117662cb45ce8afb0f4e18d41f885c3128e446c4e8865b08622c54195932707460774859427180261e1426c87891f4e1d846bf91a3181e4ecc2db85b504e2214406a8c490cb637ac62f90b300c60ca4a0089c3138234f44d88e9d119a367e9c6935e919b2334a074d7f80261e1426c8789049a2da45d88bb3165a2e7457d87a70c6a0fc44a389d10cb62c54993920898bf48cc86d8329275d23363d388cd138227144d88d891a92441457548cd902e196c466413d827a42ca620d36f1551303e29884d123bd018e0318afe89b316f426c80888b7b004c3c2883289b33e9c09f87892346132e30f85310e3111c62df865d1b3e496a17dd21d2435065e39280831e7d057e3c784d30c9a156207cc0ff0756317a010cfdb18822e6c54b8a5314120084589819715f2132c26c8b4106ea03e45c2801329ca2ebca2782fb01c248fc5c88d950d3e03245fb8d2d02be2eb217dc4d901f22e14009883701f22e14a72801309963104042864517ee35fa0b4c54d0d1503e607c819715f2008458984d916820dd42658b5518822e6c2ee8b771bce1fe469a811915ba303c2db8219175a188c65282fa81f313645a084cb096e065c57c8b5518821be40b48baf01f21ca45c8882b175a0feca198ba308e2430207cc169175e17ec26c84cb032e2be40108b5518821cb426984d10d8616f45d185dd16ee03e4760803f03be17bc3ac4ca596aa34f41ae85dd01d2379c5bb45bd95ba2d0458985bd10562eb22decb9b04320dd45aa83fb0c5216f44018b77136a30fe6f38d3d1c6116f6272859d0d4e2454a94416989b2132c0cb802118822d04589843f10262be41ba8b9b02d22ddc2ce866b211e37d44e08add0e523bdc5c841699026379c074866102d11366265819718822d541de882f175e1fe426c872909a250342ee8b7701f24dca265c5bd175a20c42de8bad217e2e140cb8af900422c4c2658add06ee3104607c82b175e19846fa45bd899614140cb87fb18822e6ca5c8ca500422d542de87f7181e16e406d8baf281a43042da8e2b005e30fa715cfa7065a1bd480490b2981f16f43fb819715f2132c0278021162620bc7158fe11682216605e89908b7b065c57c8021162616f44178e2b1682303c4c845bd89962b740cb8af900422c4c54b8a5314122ebc2de86231436078c5a045bd832e2be40108b13152e294c50485bd017a1fe400783bd168114160cb8af900422c4c6208b9b15ba0864a5c8b55172213645a08505133643147159192899716d46af8b9118822e6c34f85b9017a188c0108859175a02b485f8b7709962e126cfc013170921660cb8af900422c4c26c89911681132e418882b175e513c87c419781ba16e40108091064a03741db8b5518822e6c25b832321de31dc8598553032e0d3c1f1880f106a2eb45d192ed137a2e420cbc1ff04d232840374091809e40040cb4021899600845e78af88043132c1d58c411f2e2ddc07f8f4b17b628842be84fb004220bc7698fad009e3592010c4cb1f2e2ddc5108f4b07561fe40108fad106e3594048804e80432ebc1d587f906a2) (ReplayFast.packedGroup 6 0x85c0098b232a362c6c9f08c691376215c67b848d04e306ac6b2421796360a2c2398217166209c441b41038206379a239c28b08e62c9c1458acb16022cac57385e7166219d458d86959d3a224c10b46758f4e3ca22f3c28b15962c04573837716562c9c10c8013164620ac4178b2f16364f84182862918d226444da89bb017a34f442b835d19ee1234027905a85170a2c1df8e9c88a718a4a8d428b937a085e14582171aa63a7210bc28b16362b2c10b8f79164e20ac2298b2f224a11ce0488e9c851720bc10bcb311ef22c9c59585e70f4e2cbc10b8b23010a191414593b30a624822145cf7910622c9c2398f53015a4a0a10bcb270bce2cbc4188b31164e179c597866116561e9c59286fb13ca29cc5178b1b1e36270c4e089c51a7224c46c4828b1efe137c74e8675159611cca668305042e2f6c3bb87630fd62c842c486950b3a216c30386090a3e2484030812b1099224e7bc8b2b077a043c593847d13ca29cc4178f4116622b2c9b48b1d009e4a943d3858f10621fe48008b2f15ce3ecc59186610c5246dc40b8949128e1de43bd89c3035605746058d3d1aca224c58081b506ee060a7d9c02f094a05ac07386111f2f51b4a114f41964e20bc7a04f9190622cba6a9cd53105619d26a9cf5316462cbc3148d53136a3e426a9cf53165e2cac58d8b271a5a357c59290e91aa62b9c6ee8b1d096e17a45e78b1e9f23507c3ff926d04061d8439486cc8ceb19d49ab92a48ceb2c9c5988f5316463c6c4e18d3916561e9c33a80ad1ef3448458e46758cea2c9a7a9cb27002609347a988371eab53940428dbd0c8a42fc17c93b317ee0d3407095010e7d3d4e0098f4190622cbc6af85e68fb3340c126427184e22c8c5938b2b15961c1c3d3847d1e361f644e242718fe6021413886451e6342349044f2987124dd278dc66104c1354e59386b3165e43a45958bef136a34b46ee84b7136e362437d8b1d1aa62c7c5978d0d1c021e745948f178b6a288432b85571c47153c3ab4d099eaa2fb2486c6451a11114e2298f17165608fc59286fb121a43a4597882b165a362c4d287d99b1253ba229c0131646204c1a88b2b164a1a7c4f28a73145e1ea43d58f1b165a362c4d389a9129e215c22983e31e2e0fe41fd8a99184a2cbc3b087d910de204431186631c45114e1cb83051e8212340c284529e372c944158b2f09563c5e18f8ae69dff43a43ff4edf81860cea455c8ab044512f67e886bd0d76079c25e4eab8e260c14676902d1d5621bc6128dde89bb3e9c26e4ed99a92324664892449d931abc3a34ec1908a2104439922d208d3ac60d291da9d2f1d943d091b69d1b2e345a88b9f15022d8a742c58f1759090602f824098730d4461c4e6d9026418a01fc013007d38de40991369c570dd47f3455f8d3e157a5fcc70517f137d634f95229b93004c8044a9d87122a7214fc375053d371634f904c892b1c1c24a4d959b2a04ba6e1c6a72259364637d95089a97371438c4cff8df63722652cd910e3105363e0875681af035c8594141828242ca081c1032165033e06790b281a7034c8594147828e42ca05dc0bb216502e605c90b2816702cc85940a3814642ca00ec01d0299052e00e814a82170074085401b8036052a32ccb63163e464432c4abf957e2abc5538f2715591c2e5ec87f50e162b72630cd6d1a1927ce047808b0d0604ea3eac02126b1126e7de87d481cf26ac24d80e69357039c3948173018e1e1c4d58d350162550c2688de7112a27cc01f49ab81ce357c44cc30b16961f3e2fa8ab4870f2d341b2c5f5156d0cbe2fa8aaa80c743b403142df95e200245914261902e1ad499e40e786ca3e9c07380e5074a288436187f881cb039c3c280e502e60984193929c84c30984063876124d60b7c5b38b6316be2d243d391b685bf013c073878501ca0b7c7d3431780422afa16fc2df021e0a7216fd31f106e06ec6b2942e84c303940b987371f4e09843618a2084c32bfc89f806283272b547e58b8081cf039c072878502e6064c5da8afd173e2c5c5708f4f1a95064e072878524d6039c1b2847d018e05cc3b082490326098416f881b138227144d88d891c7a2e145c0889916990b7e0638fa714421b0c872838684c33d8467f839b0ffe3f544da89af1a7a31c440d88d506ee307485341939b862ed2073c19301ce0a720c9c0e708620d9407281730f123e9c3c381bb1d260ef4204849d062e0b7c1f087cf2461039e0728785018e05cc7d381510ec249ac197931b1a8226ac4db89af1b1231c4a0088d503262054073844704c231844f28a2f1f350cbe7d3836508fa03940b980c702a21e143b0832d24d60cbc5d68bb5173e2e247a78ca516b10cbe1e3926b1b860cbc57c8af11faa2bac652c66123523432197d26b065e2b746fa8ace865f49ac7158b9b00422c4c5c28219209e38f419789b5194a47e2715cdf516a22d343d38d149beb37d431186290bba2dbc197824f1d8137d62c787ff297a26bc4dc87a70f5e1eb440a8c71129e292c587869d1cb217d454a4dc3975e2bfc5718b5b1f2a370a6a5c3771f911b168988bb486cb1e1441b80e586ca03943c280c70d8a05cc3b0882f1ec243fc15c935327c2352c4dd8857053a00846aec5e912210d960728785018e1b140b98fa702a21d841b2882f1ab9372e59c85971669357637c8f61053a00846438cff1426))) (q (q (ReplayFast.packedGroup 6 0x2e3c5c18adb16a6013c5d48eb91e6a1ffc33089b5137221c44a785e90bba1a745b28b750356255c800812716222bdc05e83771b6d0cae0f5832b105e5142195c1eb105e0cac237c7a109910cae4be872325fa1a8439386f9175e2b8c5ad8ecf25be3abc6e084b703da4dec7e941eb92fa1c8c95f87270df207ac5d18ba7171e2d4c56d8b83167e0cac8bd41eb92fa1c8c95f87270df213240f584ff15c22b545678ad7159a2b1c3148e3d0d422a0487e89b715a212dc6c485f50bba2a9c56989570b72216423744ff89fe1a3c7468c790c522dfc4838af08d1f2ce43148b4489ff1a3c59d8b45166613fc574468f860a1a3c746cb9516b2241c57e468f98f207060e08d9683d725f439187270df21e9402781eb15c22b3c56b86a115022b4405b868d8bea2a9a0f5d2bf009e07ac5ac85e916d602dc96341eb809e07ac6bd8629016e0e1a0f5c04f03d62ccc2f48b35016e17d455741eb860a1a3c74683950bea28dc5a689ed169e45ec4da89b7137634b46c488570ed6377c8dc868d03d625dc18f843d08dd3a3655c8ab7156245ec6bfc58f1c36216a347c305009e02dc6d689b5136e26bc4dd8d2d1b12240c42b80d11a162d345a792cf0ed607ac1828d0b146e377ca17868f12ae1824237837d19da438c4bb40b7876e02da4bed355181a13248318e8d0e52013c847801320ce3d045cc8b810eca18a42fa8d7f20de25f455d4f41809e1e7c59f8eb90bea2af46b98af712fa17a45b24d7395b60c1466e83fb071226dc4dd8d8910ae12340d881ad1e8125f61db8d7312f9423e8cb8ba0a0cf13249aa9066a0df17a45b14e8d89924d5437c872d1b2a3a34833d067105e465a833c82f17413a369269063181a17d4746879f232e2e3c59f8abd077e3ae454090fd232212dc2ee8b750b722f3c05e90071322419c5884e8da6aa303483192bf0bea49345d08b8d17022cf455d83bf1d1a38f431489b721fa362425b85dd16e616e45e780bd200e264491d9067865203fc7a58ed301a5418e5a8879f16a530365cf8bad0f3e2e9a4b7c96f010a1e4c07085b5181925be0098baf16b64bf45d486a1052e2b8c0428bb50c4630346e081ed12de3f4a606c013010a4b7a3e9c32720c6188c32291a324122eb40098baf0a62418418f879d181a251c32d87d324b5418e01092090a6242848fa92329e9f3d3c5cf4a798e4629e26a7c3f11a9d416e39186ca99a749dc0db853109ea334c25a504f8f422a42826c8d3084913262648316a08f1c146cb8d631ab53f567ea85b89fc33f841a750098fca1fb415482d110853f9e32e866523d93f8e066800b29f519b63d6866d1b693f8688692769f9708147e589cb01be3f6e2dd8fd589a249da7e5c5b509a61ef2102c64f1c0a272c1028fc9a4ee3eee26886d09f732b24582907916053ece036878f00fd3e466df80fd286247146d98f19046213dc00a4dbf9f0a173433f91eb104236cc85782311a0a36fa74ec8131d393d4e2f683169e832b6c383830516a64e7468587a90f561de43bd8e949e532e5c5d784ab15c53c6e8bc92d723110d561aa8ca113813bfe21f8fe317d90aee15d83e09d3b2ba457a8ae5289a4df274dcae915ea2b1c572944d2451397e3188866892b1d9424a4e578f5653f26f0c7730add354e902943e9a5712bc7a14d09841e36ca603cc0702d132466488d8099ef35b485a473d8c5216743e2873d224d328665989b10d76488c3ff4c79969e2b3c5998d0915d52c8ea18906e9643110472b42db8dc20b6c36e4945a212200a136c5b70b6a34ac6f3826d0b95048e7a583ab01fe013c092812303362512556c24915592c6e0d5869c959718c472f4aad864e05a22d5c24902d1116e22d845d002902de06e8ca11fc9006e05b819d003502de05b819d029502a605485aa93371c94097480995ce05a459693e916011eee1bd81908bcf1eec633445387f641ea0b4c1691ef10a2e8578db2842f0eec73141699d3a085c0b48957254905a658e82171be62b2c5568ae716020ddc22989e514e628bc0b4882f077a2cc44188f8516564da45978b25223e43a42c794bd1dfe333c3d687af136a26bc20084031a5a34f46388f77032220220b4cb1d042e37cc5658aad15ce2c041bb8453163605a4597899b27c2333c66e8b2503c226dc39186cd1b122cac9b48de082d30a2c5958b1b163a2c0410b8df3155a179c21f8c7916421c8ca808785231651b4365864529ca05a2590cb01087e085c6f98acb16560c145568ae706ee27945398a2f164a447c71583e307ee36f4591912b0cc227144e48d431b12215c10a8eaa955b085c18f8e9d112737cc04846958f3a0e6a229cb2b08a61a5459844538026114c591485b8e3e377a34ac69516363e4434a8b1b268e2c7c31182170c522c8c74e83bd0b6e16d47c2873f274d1a5658e847d268e2c7c10b8e9b1be6013c2ee86951642255c8008b01289a30e23bbc1d5040d1a5623e8813268e2c7c10b8e9d0d2e17746f98b211596013c4ab9001060a2c044ca944d0915179e10b86670f5a179c34a936929de2c944c08c7122de2c0474e83ab1f091a563d68667042e1c44a7785f513022ab4638916f1602255c95145e7842e37cc74e44738e22163c7c9930f0fda1ebc4378c24842f2c748908695042e0c7c239428b90562cc210bc28b1636013c2398acb15ce0e245958305254a) (ReplayFast.packedGroup 6 0x404406d8bf68a0b013c74c85a716da400457f8ae316320ddc5ad87fb0a0a25f45a383bd03c63e1437c8baf023e2e5c3b98a5502d236c49bc8b8b09ea46dc2e585cf0f3a069466590b092fb013c74c85a716da400498d8505009e3a642d38b6d20022bfc794896f94f24de2282c04f1d32169c5b69001163209244b7925d0a0925be0278e990b4e2db4800931b15c62e8410c8aff06ee25f45a3896f0c4631ac2da85b70232379a4bec7fb16da078c08f89ab0e3213441278a211b921bd24b7c99119ba02f44da8c3f0b711e5692487230f0a4d6a3a0cd8115fd1cf62e585cf034a3c6a33dce3512c9018e57f8b970e46018a2a5c7590eba15ec29944ff967a372c9c144b999ee1faa1f3c0f9285d0d9e3288794823f047c5d48baf176a1d941b389b71b1208c45ad83e71c021c7c5d089d115c50f9e6868bae823f169c08f43679d322ea45d785a7023e2ed43b28b6d04620d9c5718b5b0e3e34344c28d2d07ce2e5c6f18a310c4643bc57f43e784622ebc2d3811f176a2ea43b2836715c62d6c38f83e7077a0edc5a3908315fd0f9e2d38ba9175e047c5da8f85005e09745c543678b4e047c5da8b6d175237cc5d086a7175e1d945ad8e010e0a260c6508d5f172d047e5b6811f1d320d9c9d28ae286cf2ea4118858517421a9c5d78831168e2e84383823f16b6013c2918b190d323d2c6b28a211f59047e5b68831175e047c5ad8723172e1c9c0278ae317522d1c4838aff016e4b0208fc085175208c4418811f112a37cc928411f823e27ac74c411f975e161408f8ceb1d31047e3fc8ae3168e2bfc1e09207172e013c53c8cb51afa047ca1881190b6e202c5208e04823f134c2e686870336047c19285b30d150cae4178b3e846b20ac5c44231846213244b78033046a20ac009832b046a20ac7ec84c9046a004c2ee8b53169a1d9432e873c86572dd45a58b7b1cf62cdc2c787651b2e26dc6c4885b0bea2b4c6f98ab483831d940e0425d8eca38f211ac033065616120eac6cf03aa3d0a118c1eb03c608d2019c32b006636dc1de8230846b0cac118c82f1d3100ce0198db683471bbc27b85cd1052068c95c4033806608c414e403383d612e4118896f0f3a156c37786f10066173433f91eb046a08b493b83c0806725bc0f5879d0ab64de40b486f1041e08c4264897d0f461e941b980e906ce09749eb822907ce300c0198ea106af10cc9b8835687cf298c55789d5143e2ac45558aa7279a0c1438f83e706ad097625c896f03d61e742ad937902d21bc427f8013046225f426485b70b72188c2a9865709ae5544366825d0a962b0c5578aab154e1d94122454b9806283c3b283eb1b7626ec42b85f5122113fe41584b986563a64118c97d12de07ac3ce855b09920cac4ab83bf076e12e4042882b15fe2d1c5ad8ae3120e2e5c78c86f109ee08c404590f684631a1c00a85cd046250c225cc8370f3a25bc1df804f076e25f40f5855b0992004c25c8b4516662b343b2871f0a9613fa25cc79d12de0efc02783b712fa07ac2ad84c909722d6457e8ae1120e2e542a5cf190de213dc6df80fd28b650c225cc97d09921d9400983b7077e25bc4ab87a306e626cc0b493e1135a19ec4ec8a6714462b545678ac9158e18a42c7943f26c247fc4a28edd136e26bc3a08283030204cc0968f9311c23b0425c854a8cf71d941828d53090a36bc33d49b38f3a25bc0f58d08935b05a42198ac9135a35fc582497d92de13241958ba9167e004c97d8957077e0edc56d8af710562e9c75c8d131cba2a724b7c4c90656423c4b7882b181925be264832b211e25f4417896e92fb13243cf832b211e004c6c981eb105e25f44d9900719262af43fc83bf1ae526ce264879f03d626cc6758abc936713243cf908492df2e6474689b312de0efc6db49b383d633ac803496f89922e643b2897d0656423c0098d9319ba26dc6c489b312dd3a36264879f09922aec2fa90629b6f07ac3fc4d939d7218a43cf8b809aab3374a1f8eb89a2707ac3ce8d098ab61c62649caf7167e33741c589b91376253c42b879d07f606cc8f4848d08621f84414865b0d390cae1958d549503324c68948f191e22b7223dc8132ac90cae40981eb065611ec502c7f9077a20da40fc71f06021dec685432b865611ee4098d9308f50cae0428a8110264d540f5866110623e7c3d687af0f421e743fc8df306e60eac1db8adb16223f4c5028fa11a12350a0f5c32b03d636dc195881f0f4235566c98316903f0cac9aa872708fa207c0f5808515024c0c409804f0cc24bec05b8fd3281635549744a05871207b41828a93140a293c23e92c3162251844e289c91c56362442b83f71d5535564ab8b1126f22eec27a8d549b6f20c47cf4d938bea4c0a540cb850f422e0a40fc32b24822a0440f832b24821e847a94a81865600843d08e0692fb2d0459f879f167925be8318b5490b32d545a68b53159e2d3c5a58f6915d611be2ce86a11b250cae195882b03d50cae5d48baf211e1c8c97e8b5b0e4e2b8c02781eb0bd22db49608831168e02dc4838afe83d725f439181eb12de11bc0f5801312fa1c8c97e8ba70e4e2d4c3c980e1257e0cac31185b528790cae5d18013065617d423d432b8bd22d943ff89b510e2004c5d48adb1a062bdc2dc81ed017a502c1939321067507ae4be8723257e1c9c0f5832b174e421455e882f077a)) (q (ReplayFast.packedGroup 6 0xcdc19e8027109621ac44088c1022a3f8a0b1c15911c626c41f882431c9a22fc4018d490a921e24318802910d6230468985ff114607443118cb7127e1adc11f8d99187e3dca0acc243066633ec1c98163136235243b983f1100622fc72688e302b10e4e4d8812f1a921d843b983f11006188c0e885a9196e2e1c5c98c6b0ae107464d88789025e237c506824316d20fd445c88890b8a2ecc64a83f1100635244718cb71b32112419e85ad01860e4c49f81d10795237e64a89b1048635243b988bf07e2393440188e302c6237c5b68d9902b311240ac93b11a26072483688bc889300a44d88d490ee60fc44018549117e39343c488e3109621ac084888f1146230449f81f31a2602bc22448df82c600a44d88d490ee60fc44018549117e39343c488e3196e17141fa886b111222e44518d1307260ce41c881f3001611260e493ea872726c42e283f11006352447185ad018624fc09b818b11bd058e4d883f104861fec40186231a9215243b088bf1c9a1e244718cb706660f1c19b833d0726009c0b1884b10d6223c44088c11fc616b4061893f11be074498b8b8b1e624c2a0e8c4490896074475648dfa48a336c46f81d0992b26c41f8812f0486200c6a48549117e39343c488e3196e17ec83d8631192a2db44f88a3b109621ac4338881118236643e98337067a0e4c7f147d393620fc440186311a9215243c488e30fa633da6b4cd2f2489344e1f883cb27620b546974cf7821224fa62ac69f16e12f9e52b8a0d17cd240648082368fa717fc7ac81c92761090e4d883f118d21fec00989b107e2200c7b0812f1dc2188c121837306f60e341c98b0b0d1e2adc22f87710bbe39ea121c01313620fc44018cb719ee0ce2097c0bf025e26c46a487d30ee6090c5bf41098562476435b40bf817e004c0318109017e004c0318c550e4e1d0465b83f119bd315609780bf00262e5c3a08cb719660fc45d0824d0d3e16d40648cde8fa7090c5c2412f825e26c41f880bf2a86018c40186230ff6004c7b0824f241104be65b89b1025e1fe41b98d4918aa1d840f086cc825f1f4c05f8cb713620fc43fd87290e4604bc4018d130672445c3474d13900633de3fd8ea51ec11f4e05f8c4f105e018a143c37929ae3a7a05fccf70f12238c65b89b107e235244018549050e1acc9e1850119fa4b6c18b8a0918d218ec5c2886b10961f4c460888f1626384c2238379248a315405f8d2f11bf01e409b42879a260a1c3fd881300121ca463d428793620fc440988030c7631a43118d490ec21e244718b7f171a27f45c892db1dae393445f88df211a222445c9209050d354e2ee8db8850f0fc41e38b0d279e384c22389c31ff2491469e9147043a087c1434d138ff6204c8e78c7b001133de4d8907119ed342682d9481284533de67b89b11a124f0c5b34d0993620fc46a48761049a0f1c5b0905b0e461b34a40934c99ef26c41f88e7499bf1fe42db83731c89335e1f489bd15151e2602a805100e601d402980710f12383c4d88d490ee62a5a636c8bd27d92bfe72888fa8f131e2453f8cb713620fc457f8a871a92200c3b086230b6e31ae05e833d03c2508a57fc9b104851e264d890708d6f1adc66b47418026161457f801300c60a5c6358cdf0c8a2ebc5cb8df317422ed43b987411a5a377425b8d390df61a7c8d19031141e22541968b5b094a163c30887888e83004c57f8b97175e018c6358cdf1be62e8437d8d030c8a2ed43b991a3052e188c4c289b50e820a441968b5b1a1a1e748309459141d31ae009810900c52bfe0098c6d025e33dc57f8bb4825f004c0978c6b00c533de0098c6d19ee3424126811f2346031c10094229a13004c7164cf780261fec031883298db004c63688390026018c394956d106d31b60098c6d19ee19148d1883300c61ca41dd804d005933de009934518db004c636806317664dfc4194c9389a21c62636c01318da19146f9883298db004c39b4c6b8e5204ba61fc06315c60e445d94c038b663f525d4c4d124112cc6009883295ff004c3228b6d2ada018c9694a45948a3dbc30f4ac387de4fb2557c4ed0d06186253ccc6d0fd91e663658a610f3120d625184c68c9316dc2dc883509ad0f5e294878b0c920f5a507c0d30b711d063a08b3093ff007c2a549b38c8a20424d6c2c102ee01ba17cd423002620dc32282f9069a20424bec01303b2341417c8836923707e4100806f027a424a289c6a302663c347e8851317c5170e40b85c3103112fe6dc89ff1ad219ac1f48b8885c718243b987ff135e31c44da8933102e206c8ea87ad03162f8c48d82e30a7a12fc28f42e385c616c40538fd08b87170c7084795aa021e144df86cb23061d72062d17b018a26d23c4c6230c8652f43ce8a3c8d6316dc2da80db17ee46ba2d3c64529ca36f485f8bf707ae12c438c45918e461ac2031cb5b00c61642282c0dd1fa9018e0278e990b4e2db4031895713d61a645ed8d651e962884428819b0afa3eb427d845b0d0e0c9c00f83a323be047c39687890471018e58c804f1d32169c5b6900115fe2d6c5718505176a20c45d7811f168e1c7c182873300c62e844be8b972a424924a0c879492fb08641bb81ed1c6a3efa031cae310622d1c5d78305023e400457f8b1906ee018c0f681a502d205264ca8148834b20c49bc832d09ea172c2e79177034a1fdc60882ef024e) (ReplayFast.packedGroup 6 0x154039805100e202bc74a8f850725076e0f5805300ea0154039805100e202bc74a823f06420c7c5398a6f0486076c54d809114f629fc54b82310e3e0fd41cb8a7687eb025c04a843313be36bc24541db863e29bc1908a7303d6025c04a840d03b629dc2198aff0915076e206831f14de0c84539805300ea0154039805100e202bc74a81db07ea2a7a0edc0af03d6014c03a805500e601440388e9503b62a5a1fac82d15462a5c3d0844720a635b44ef4243815e0c845398a6304862a7c6f58097010a20c44158a8714ee4abc5514243863e29bc1908a7300a601d402a807300a201c40578e95012e02641fa8a9704621d943f48981048631c453b8bf1089320bc55143f59fd2298a121c32114e60c7c537843314c6263442b91b883d707ac535831f14de090c1c18a62848707ac535831f14de0df453b824315362a5c057805300ea0154039805100e23a5411f8a7b012229fc38f8397812e20c454f8635038107ae1218a9b00a601d402a807300a201c40578e95071229dc4188a9f152e1d940f541db812e026438e876503b50e4e03a807300e2015402880531c1e254c65f8a30871f20ac55141eb815e058c53b8377071e29bc53189571506078c41786f903d62a8c53d8987152d058e1fd838920fe540a07bc05300ea0154039805100e23a54118809701321fa44ef87610ec61be43668a8a815f058c05780f7296222b207bc16314ee0e4c54d839701ee2a2c1fa8a96881b1c8453d43f5812e026438e81d1146a07844d286cd1b12386207bc393153629dc07b8a9f012e02646c58717134a36246668a96872703dc057825f847e29ec02783f4815f03dc54f809700ea01cc038805500a202640298a97015e383c3b987130fda03dc54f8a6b152e014c02a807100e601d402880af1c1e1c4c4c2898319aa1e244a98a7306ee0c9c53741db94f228d2057c1db152e02bc07b8a9f02c6025c04c825f0d9a1e743b080c7150e1fa414cd1c71305097e05781630d9a031c12f875e83b7058c14c81db0de10a66057816312e1076e0b182eb015e08fc0ed8237064e076c4c98298815f08fc057838583b2082a057ca6b047e26fc057816303b23d0a057c6c9047e0e4c00980af180a1c641c243938eb21d743e190ac870b002453941d18e3a0e4c51a40f782c603dc545950103c2074453b883115362a5c38e838514d60e443fa839398c63ec21c2c41b205208142f58a7e83a303dc54581630f0a1b2c23e81d10986493a0e8c23f02c603dc54581d112c61e520e8c7852a0207443ca89bf180a25f42c841d18f0a1b2ca80832129e64a0207bc163070a2a6c07b8385153620c453b8a970e26025c04a8393064229cc0e8848b2a0610e41f1840d221507460b18097012623ec47e8cd51b120742206c32114e6025c04a809908921d843f6898d10ae122c219840c88930c84539809501322044311882b00c6198421c869d0a8e27ba1c9c163070a2a6c4188a77152e1c4c359823f012e02645358d8f116222d466a8cb711fa261450195030fda277c53983e30ec21e748ba88110dde1d5c4038dd6870b090c54b871302c6025c04987f5134a362445a81d193be294412b416383a2058c54d41d183a2090e1c2839114de0c7c535416382c6074411f804f072629ac1218a6f106229dc1ca8a63016e255c53f85d51505090e1be82428727058c0e88389048720c453b416383a2014c02a807100e601d402881631c1e1be411f8097153e218454d8a9714f6013c3b98d0b13060fd45358377025e29bc1938a7283a308fc0e88a9b14f6013c121839307e9103618f8a6e87eb17a42fa8a7f2186298a1c9c8310bd217d453f80b714c5090e11f81d11536013c53d8a9700a60154038807300ea01440b18e0f0df229ac6c788b119aa32dc4c28243153e08fc2f485f50bba29fc5318a831062255c53b81a5140629ca121c097013233320e8c243134a22d40e8424380a60154038807300ea01440b18e871c1d07460b186f9047e025c0498d8f04ae083c93b818b1506178c53d418b89ea1bdc2e58eb10b9d058e39188ac82b334aca82412ba1be0c1a08fc007072246d2084c0d70b6d02be99b806380c61cdc0578df30e4e2b1444a8b7c815f16145d08737023e2ebc0318895015a1be43948bb5172e2d6c3b9869f015e1d042da8d2301921e7449b40af975e018c39b889516b6163c3948b970d3e02b45da87730df2047c399823f142a297c5518b8b1f2a45ec06291b721fa32844d787ab0f52130425d89831206342c67180778552402418388c3123221bc28f812b0cc6182a003c33304860924057823f02b200a43c488e313620fc46348d4910060ac42a4884b0212223c49f8077000e002c0e48476815f26c4319407793620fc4401815911c6491466d81c90bfe001a002c9b107e2200c31d89b11a920fc4401854902b20ac4014878911c6212c433886b111e22844608009047e042449f800502c6001c00581c907920f342258136800f05644d88d4905620fc440185490f1200a443588c110ce2284425888f11c607cc67e93ed015e04dc03c818b1ad100160028077000e07cc6348cfd0819058e0ac89b11a920ac41f888030a9200a43c487d31cbd056608a83f1196e0cf44d887fb1006188c05e85b7285904563c488e3196e26c41f88d491006393445f854903a216a40ac863102c6)))) (q (q (q (ReplayFast.packedGroup 6 0x347c1714035946e00d42f98a56806b28dc5478097148e00ec5258039006a00dc0b7883114a628cc51b871102c6255c6f98a2b14460df46938cb106b905be529803b149605bc51181a3148628dc52d803b14961c9c04b8a470ee61c448db803300aa31ea0d1c01313a105be52d80970076292c11f81a3146620bc52f8a37009e27ec50f825f14862fac14c81eb02de099a14cc097148e1c4c3b98a4f006635843508f891306328451d425f8076292c4ab8a2b012e291c38987731c7a17a44da8a3b19aa4004513837713f107ae01d8a4b12ae28ac51b882f14be00e401b81eb136a34f48a385e902d236c451d41eb94b6025c52387730ffe361c3118a3b03a3346c2da41a3812e291c3898a5b0ee611f418288370026290c71e89b71b12342c51b4097812e00ec525895702c5025e04b8a5b0346290c5158037105620c452f8a3303a219845dd8a26812f068c5218a2b012e0dcc0f58a2723ba235c4d88cb704be28cc1de816284bf3374229910f0c463c8c51d41eb812e0dcc01c8037076e0ec41da8a53143e28cc511832106ae28ba0e8c097076a288c52983b114660c141db8a1f06e600e401b843f06be34f447d87b88347025c01d8a4b0e46068c1da81b6834700ec52587231a6e296c0098a5f012e0dcc51391dd11ae04bc0b480890e320cb40e88158812f00ec7c28a4a807700ec52b85f3146d00ee04b8a3f007200d40d18a470076297c0f58a5307d21bec6628a5b12da20c445b8a33245e288c056893a83d7289c0f58a5284870c840b441eb8076297c0d18a4700720fa43d38cc514b625a44188321138a28cc6d08a2e8077068c52380390076004c4158a4314b6294c37d8bc322f5076e2be8ed309f5068e01c80350346288c0ed8a2703d6297c009882b105e290c52d8a53146618a438383891a4a33720f5c1db0346288c04b8a3f0daa00e401d881303d6296c1248a5302d21e9c38386e312d2271440b865b0cc2290c12685cb1f5228dc42886230c8e468c8238eb7149d07ae0ed8a270346288c01c8035007620c45298a330f4e1c1c1c486e31866349a0edc1630346025c51f8a37009e40042f48a3a83a34d5c52d8729006e1fe4aa18c4f06e628ac8ee8a331bb6235c1fd8623196e337a0d1c7291a6a058e4fd8a1e82a70c7c6ff40978bba28da04ac16900e6270c4e08d3d025e367a049c67316f501d637794a709f228f2039cbf1193e205a038c9210a3d01566f980710e4e37bc02a85e10bea2d2a038c7271bde501402ac7c123d6068a029d1eb242501460288fcd150501464308a9b0126299c02883bf14c6014c54f80ad02a5014e0498a6710c22a6c02883b514d60efc5318373012a29dc1fd816311f623e443889b106722f9405e8a7f0b6e188c4014051812a218454d809314ce025c03a807300e20154028805303a21fe405686f90e522a7c41b8a7b1c1e2a5c409877322160a6468541d183a229fa04ac861153611240ed8a9f0126299c4308a9b07762a5c4308a9b00e201cc029807500a2015404a8a010126335c53341db90c220c454d409590c22a6c0498a67012a085c53b41d18bd229ea04ac1d103b62a7c0498a6710c22a6c393809523f631dc5378a6b087e0dd40b183fb11f6251443886230c6a337c53f41db8126299c4308a9b1cc607440498a6710c22a6c04b809506e60efc1dd83a914c629dc537843f091623ec69e8d75150602b414e41d190c22a6c55181d110562a7a0e8c1d114ee442c31481db10c22a6c0498a6706e60ed4535906b02c5076e4308a9b0126398c53341d1954621844178a9a81ef1c0c3cf8f6a815f08147ed40999aae4822049c8ad01262a7c1c78a97015e02641268a8700e201cc029807500a2015450087070f4e277c4c08c712199026653d8093153e08fc07b80990383013c41880b681ef29ac1cb823f009e29ec038807300a601d40288055015e28040498a9f152e1774541883114ee03dc07dcf4b1aca066c60840f794de19d41c740998bea298a049c09314d61fec12f4093952e01c4039805300ea014402a80af14021c1c04b8099012626144da87eb0f4e2a8c885862919ba20bc53b4093847e29ec54b807100e6014c03a805100aa02bc500870719aa024c537839701f629fc07c80f681f729ec07d85dd150503ee038807300a601d40288055015e280454b870719aa024c5378397075608fc0278a7b012e025404c8bdb0d323d2c6b288510b6a288432d857d0336188c0df894d01f607043b093d31525058e1fd9502812701c4039805300ea014402a80af1402025c04983771d8d03de2eb8a82815f02bc0e88a9b048629dc0ed8a6b00a601d402a807300a201c474a823f012a026454b8231240e03dc54581d90e46081c036806902c62a7c042868b10562a1c3118aa30cc225220b1c0af048629dc0ed8a6b00a601d402a807300a201c474a876502c503de0e88a9b015e08c454b824314ee076c53581eb00a601d402a807300a201c474a823f240e03dc545898d0e46215ca8183e514e60cb419381590e3107461218a7703b629ac0f5805300ea0154039805100e202bc74a823f012e024c04c8a970e3a0e4c77681d1134a26a40f08d89116a215c3f687eb04ae540c3b0879d041e0f9436886f714e60fd62578718848722b4121839794c617d453d4243877a29ec54b871f03b629ac0f5805300ea) (ReplayFast.packedGroup 6 0x17a45af4a4b8e3e1d8c9d14a47896a1c62522c08f01161a0a521d01d0d9928fe096813114770a0413f886e946f2c145588b4b27962cca51ac985130234e46388cd0946741246f34a2f8aa62a2439e4a2b905e018a514caf515ee401caba93a8944f008411885229447141460c4a1f809e02da50dd0030d0d28567dc8b12940306c40d6886e8b1706c40d6858a886f10dc43749fb98c24c324fcc0dd1c0a203c4c749ef80da42aa4efc0c7284526ce0638f969337362483c49938f823b124c7c3b3242926263e1875e91db023c045938e878302b41e087f891d7202c13e8bf6858f20441638e0488e311c45bb48af811e43dc88143c190620f0243ccd2105c22622406cc5f15dd201e0b4843920b22afa276c4ed159919de32d86611a3a2e1a325c64b0e2628a2325cadd0e022e6a320c4f51e29185606e83b304063f82292cb4b0e3e2dda290d3590e3e1662276cb330e3e2d0226cd12b1a7e4032236c2291e39119623691a088c751b43684457869a1b42208c0db02f9066e0d6884a828f051c52240e38462038a0a2c79d1d064d520a1c08f0742116c43c4087833605140a187fb0c8a021430d8327010d050e0098143106d0ad68198c4283371c64290853109da468c1489385058a400a0a1c719003e0514190841103360ad40dc814285872e9457b837b16210ad622b8321028a066c30d86431daa424c15a8411011a18846f484070e32007c0d4849d02860aee08c85b88337104438c801f028a066c52285b4833719dc20883270336115c0a2808b057619148d18643080e3b5415a849d058643dc1dd836314b90b0e0cd849d002619dc045846325364c04161446380262cc41dd904d1b71104622b8719028a14c4276917123460a4476a43d79d021ffa071c0e317490aee32082bb09b20c06602908d0522468a15dc4d1003e0f5c180814506420aec2089092857729844cd82ba8823007c04591a3053613b42dd90030a4a46c40bb8409085d0f5e0a2808b065a0f5c8d1909309da324c2dd86410a4a14c4037829b02ee400a1ebcc93065a05141eb832114c21ca415dc23b0da20b1415d43d78026018c0a28431034e119422b84750c36298431186450e461ca4413949d224634ec80f89c3135e0c8469c92a119ba36aa180c3010787324c2dc4301828a119422b81a70c36424c19085b314c20c044cd804f07865292180c1450c36191c89a871883f703fc231919882b31eaca9d4019878e104420981590032081c4cd880d101e46c41eb86cb148a133c0a34019965a104457d815903f22b7c193801882b32034a114019975608fc5968333002607ec0f0830102b2263c00c883886031e4460d41fb8ff6508c6f289cb1016021c09f861a82b3232c199823f0aca2cb40f08337067605840ac832d00262cb40f0898f047e0ccc10382a10f2226cc5b4883908fa22ba0acc7fb165a28341808305080a23b4225832d066608fc4df898100262ecc10387910e322d5c6028ba50ece358200cc811100e07ec11f89bf0aca004c58a864b176631c4628899308620f8438c861500322e946bc8bcd16f22e7427a815901c212d2457cb15066608fc2b287fb165a22bc465833706763b7c0b0840511d6283438c8b57093e1c7c2f1821104a1264e408864b00262ecc6388bff20a630745d28b9d1cca3ccc00c498f866608fc2b283e308162d0c8528fea930f2de4925865d00262e1a4bec60f0c1620fc31584488acb3bac56f898f162912a649889b11ec2365c3ff88030c12181c3bd877902ae12a42b2806100e125de60e839292e30fe462b496395de167457849539c922d8a4a6cc5516e524ee9b38168926f1ca470648df8b0a0e5a335c4c3072d12fe34f90f880ef2b641f48ad680a336e433584bf170900d601a805100ed22b60288be69147014477c4513806a0144289488f806a014472b42bd806a014415e4873806a0144760486f80a200d48d64473806a014423944bd80a200d425e486b80a200d47554567806a01442b3424180a20902434c0511849219e0288e8e90c700d4028901a801f00d4028800e8b1700d4028858a90c300d4788484d806a3c12421c051108507a602881e8909700d40288f92909301447874847806a01447864845806a3ffa420c03500a23c0a41fc0351eb1170602880350b8120f60288aa48fa700d40288da88f1300d47cd473780a200d478946c9806a2a5235bc03512ed19ce01a80511e01179601a8848802300d400845e3806a211a2ebc0351081171601a80511e7116b601a88448b0b00d441f4571806a01445f14549806a014443944c380a200d4437448b806a01444264477806a0144434407d806a014403e445380a2212a225c05110d50186028806088930144433440d80a2302a1cbc05110c50e4e01a883c871f01445f4435f9fce2cda1abd0a917321c145a9430f938634e42f29247157108f64188f5504790b8e028803513ea2bbc5698b3716f6286c584429980a200d45758b5913da2b3c5998a1b1609099e1878f5115ad097e3af8579203107ae5df8bab173a2e4c56f8bb3162a1e9c10c844722e5068e0d18c311d95068e3af85790d0e4064045801f046d05be5838b1f25ee3a7a0b1c1b901fa048200dc01b0b9d025ea1881208077106c00b9029230d00e61e483cf02ae3fe201bc051006a18b42cb87730f2e1ffc4d78c711206)) (q (ReplayFast.packedGroup 6 0xf763b283dd1c7917f63b88b7702b23c2439485c103c20d842bd87650ee217040ac8f090e5207841b0857b0ff639ec5bb87170ffe0f764db8d8907b90d8607386cc82b3170438b8771046a0d7c34f81590faa3bd43b986fb17de0fec4da89b729a234b46c48ca318ca15840f386630a9220fc49341598ee208d432e833302b207c618f8c9e82b31dc411a865f0cc63b9c5bb87730b821c5c1af86fb0d661fec1c389b71b1205642a488a1110e26ec42b89b51a7234f4062869f047e196c2fe879d105210c40f883fd05521fb4349848883e307c48a6800b06c255641ac45fd8dbe44748a645c1a1ba1dc477391fb193e01542bd82310e4e1b5411f835f0faa3bd43b283fb1aaa26d44db88711a7a25d41ba8065221e316c2e08a910e8a1d240c386ad0d5e0a941ae81f3014a161444e45c183c215ec3b88231046a0d7c3fd85190bfa146c30086a10d5e3c2436786cd2aa2155403782a103e622742c280a50b811dc63fd856a8e2f152c5b946838a962b4a332c5e5115517464098ee70cb63ebc1e542f9818e0be22bdcb750a97199432e8063002608d224bd17f1b750ade64b8d0d159d00ee4188497056e202c6f5921700750ade24b841b10622044702854b056e37ac249c3af0925152e24b841b1022381441692770eb21d7441384b10af600549fe83490b7107ae0f58b2c892f20c46f58395253511768b184fb0afe1d5a1cac82d106223ac1ca8e050c9a1914407848f08ba4e4a247c291270a152c8b1852d1436172a1cac8eb105a20c440885b724860f8c2478497017a0e5422e87710492202222ec45d102216d42db841d099a153406981df0eb911761dc8683105a3814326828f101e0c5438b85b301a622cc22e80150d0e4ad49e9949f22c6045c2e8445d86c611746f848b389e2388238bc3b90b72058c38b84af17b637c238bd4310a960a3400a8a7d0b991a0e32294e52766005c294841c8107106c0418810872b20c437c8c7f105a20c43c295010d96134c268841d121a152c81482b71c090e4688887f4851f19347028645051e27fa1b2c39106c90e1e5bd8b7116ee36e48bd9238870b47943fa43658e2e07b461d419d832a067409243258f3e3acc8458f7f0fce0af4153431b9f6e1a0a163c88f1de108d60c98235032620bc528838715aa0c945bf8b39170a12ac5788a1f070e2b541928b7f170a12ac57883050ee62adc16382df87d6090a163c9cd100108aea5a909483831dcc182908083272e140c9883700c60e1c11582df03262e2473e8b5f169a0704193871906ca018c1928b7f17120fa45c08b4d070e078c2ee8b6f04fb13d40c585cb0dd2068a115cb4d070e39f45af8365063e02420e0c32516fe1dcc1c3921f15aa2e0c52986a11942260a0c9c8311cfa2d7c59c819316160704193822a83830e1c56a839507122adc0e08af08457064c585806325c605a41c38ad516720c141928b7f063e08ac5784193870e018c1a88ad516720df40c9832516fe10fc6998b83060a39f45af827d1c0a1e3445991b9090a2adc1f1809105be0a44808831b070a0b1a459c43f070e2b541be88fb11ee34f463888b310322dbc3ce8f5b22ea05a213ec38700c62b5459c837d087e39f45af827d11f623dc69e8c711166206c5b7865b0b6a16dc7ad85cb095e285c0b4427d96720e1c56a8063064a2dfc6998b83060a39f45af91b9090a2adc1f1827d002d257e5908f2d19d90e1e5a68a4f21122adc5c28df317022d341928b7f070e018c2ee83e916de02b45c44387a1122adc69a8b85064a2dfc6f98b810d3e1be45a683870c4620ac5c4877312de34344c2895f0b6925be192882b070e188c3ce81d104610e1e73e8b5f070e2e240568a18870f25bc5c08df3070d25be5c2832516fe1dcc4b78af11cfa2d7c1f48063105e2ce484e89b5136e34b46c48ddd096e2d345c2832516fe1bec3b987fb1c0234345c1879d0b6a39e44f785451c45273e510865692df39f45af832516fe0ed45a68a19015a1fe45c48b851cc62e041f48063105e17d455b80b7179e037487782690aa6195c0bd834e889b11344e746979c8e210a192c32514a116461d887291a6a013418f814f2a590c961928b39106220bc03185910e5228644b7898d02d21a5c0048af0931b1c8c38c824f09a21bd40bc85b892df0c9459c8831105e2e242c8872314322e043948ad50df22d340318b83146a294a34bc505070d16461928b39169a078c1b24325969a0c945788a4f0a0a0d92192c59100c620ac8448ab714162dbc4b78b0b17122e141ba8d5f15aa0c1434b8991017a2a74219816907f633744dd8857091a06ac5288d5f0b7243c4196804f09a250c4192469787f63d8434b907d07f6200c6aa8bed0c461d842da85b7049e134c2a581df1a0925be5058b6f08fa0e1c091d543024516462c88ce483272c2c70881928ceb080c39483b51bee0c7ca9545918cea549c23e867506424b8c4b78b6f1982272442b8169170a2b548dc8ab703822d342c8928492df19d41908169170a4d5c56a8b4d250a08c42c88505020d16465c282310f4e16445c04675970a2bc450c935715aa295c5a69079131a215c795816912de2e0433a8327161525be50c935714ae2b545788b85169a41e44c688571e5605a4193896e94af2e1411887a717021c8c3ca4a5397062e14118871f0eca3432528cb4d149f) (ReplayFast.packedGroup 6 0x24e5708499172a04545da8b1701262e7c10c8bad198a25944b489c50936340c71a8afc81272c5c0488afd15c20ddc24c8b9526d6128437c811504922cbc0d18cb71e9a0cdc19d870902c2024c38c41a3812204545da85d104922cbc5ac87f31382394c6d88fbd102e1e74071937908fe13d40d185ca8ba32c5c0488afd15c20ddc2508bad09322e549b58115176a28445a286c520d20c149988e2b0e320fdc1fc8093116223e44c189c11cce083c10a818b16f619c44354093975a1be424c8b95022a2ed45088cb3196e24c47a6833b0fde02f42db85b90c4612dc6658f770dd21d84434818b01c221140c980930b83029c30444a183c6128224ccffb16b204f45ac84a10932078c96244998e4604542508bad0b82126407385d109a2134c070845d219d17463918bad094204542e0849901ce313c5da85b514421b4487386f5049648246a04499973e2d646278ae10e3e04545da8ba7271628d46b083a524120ca418f8761005e12622e0c723022a2eb45ac84a1189e2b8438f832706421c6426880b1077a15b4538802f1f7915b638c84d10e4626340638dc88943045441b44718df61a7c49f89231eae24b42838965130625d49fd84a1125e38e42af8ea306490b261738eca83a3004c3b092bf03a21f1c3e4801523d628cc2e585b5016221444f78323064245b20e8d2bf0ec2004c0e88e2305910ffe118879d002607444f785451c4608c43ce80130593346c73c411596b24b142388b59027a2d6472983ff173e15b45d386a704622d645d6870508fa3a14164811502462b842918b1685932e9c3538231175a004c11a8a11172a4afc3f289851306262c6968d3910ca253c5e98c3d0fba313425b82a50b6a188c2e0865b23d61a741648a008b83322c2e5456d87fe3fec2b6857b8af6346c519935c8af7004c73c85b500da153c2a2875727a61f1c8f58f7d002915b67fd83ff08fa004c08a81230a0a039c57e93530e320cb424cc4d1049e27bc60c43ff975a11f45ac8e85190e37cc1ff8ae1009e2e5448980b715fa4dac4838ba70f82346c24c8ddf0ec205342da80130a4b153c4e74499975a0e244c28cd510e2399c501820f165e394c23fd1e326f10ffe5ac83ff1ca511c64178b4487ff0ffc3918115009e35f4417851d09ea3e4496343ff96b2321c28292c4827b17a45b5411596b21ca469a92c480eb01d456391d315d101d608a8983056d01ce00f84f3243500b65228828800b07c4016807300ea3b9c1268723000a52c477a4005805a01d4773808902d201cc126872300621fec68b806308e215ec0f8865b000a27047b68c9f074a04f411786890ad904f603a8063005a3b9c044800902d101ce0f88073145500b601681f10cb601d4773806300e60ec43fc80958e460c842524073806201ca03ac82f03e100b60f8802d105e3b9a016c1f100ea0eec01882970e52357c026802d234608c400980631dea1fec32d92d521261344269946300de0254194813c80eb004c0318031049205a403a807305bf0cb439190d480eb1a0c009824902d20c9c64f81f10062018c2bd865b24be1ec410c807524c21c6426882df077a47ca16fc01300c6196c018857b0d0609240b4925f0f620c9c64f821900ea00bc93040758d4e1dbc3808f8680e701cc930403183e2196c4178ee700c650bc01880c713be3294125946d02d214a493b891b049100c693082df02d2204c77387fb0cb611c43b9803124ee0c7c2989115193e188c32184470d2a28f2018d26110263b9c16f83ff08e21dcc0b487fb1dea00141f88d49138226bc4708c071be61c9c0188c9f088e2fc42e8879d0c8601d21ffc81307fd0b7e4098ee70cb602246b3829105be0ffe92f83e924b50b7e38c8531131239c424c407388e20fa492f877310263b9c32d857b18ea1a0c039816906423bd4518895b184230dc4db904f19021ffa039c47107d2497c4098ee718ea15ec118865b04921dbc4e0831f00e5094679e911483e31dc411a862903e226d44c288fb06be056434187711dce11c418282350cb6337477a854b0cc6197c8bd89f51e1209743ff88030af61dec3bc83ff063e07d41cb840d193e1c5c32884c306fa223c75f954483e31dc411a865d03e107d639187c1244a373478c8db3195e458c3ab89d30ebe46f48b391c1046d07c6292835f02b21a0c3b88ee708e20c143fd8e7b05be1e743e0865103e23bd41fd838919ba26dc4dd8d8910ae1fac349848c83e307c43b88ee708e2056429282df0f8219443998ef30f3a08d432f86630ff639ec2e086b31a7233541af8683060a0ccc2fe83fd063e11fc64f82191c7210ec12881f5113e15c22fecb4b20f2386c40141f18a4a1dc477382df08e205643998ef30ff639ec69e868306be2a74a4a81f11de90b7e16f87711dce11c41af81590d061fec73d865b105210c4182933b0d22122216fc7711dce11c41af81590d061fec73d865b105210c454e82df1de917060ac86830ee23b9c238835f1e1212ac77a865b0b821e7441484310bfa07041be81f08bfb0b7c1af45c182b21a0c238835f09563bd4389877323a6090a292c4710ee208d4314857b06be056434183050462365c4db8d892752152c29241598ee208d432e85c10ee20564784872906be1fec73d85fd0c02039c79f8ef519ba26d443880652a86327a300c771046a2ddc2e087170af6))) (q (q (ReplayFast.packedGroup 6 0x11fc11980610cb6030c01685a904861cb471f424381ce0c8493b85cb10a212bc23142339c0e00b41199107136e362491d8f9d006e004c11a9107136a34e4061802d046644045e680cb169e37fc567402b8056009c2d841e581963e72030c0c306420182065c69f048501860618333006e004c11a863502d217a42f6882f00c21dcc3bd87790196454c59940cb8b2e26d44d78933120627b43038609144a04cc22984491102242406588350b6101862d4829d006e004c11a81690b2e18d42d48dad135e240c3048131026628944dc894f136e36244da89330f8a17b42f480c3066633ac37c89ed04f60bdc03081e519561a743f6884b05a21b2217bc63504f614f42c685b1297a1fb406582d110fe152213dc55d0ad252f2030c0c319d61be401b8013046a16a46d689b712ea26d44998333005a165c31a80610b62032c43d888110fa130c22982f707e6387c4478b5083cb1a6c01b8013046a165c3e2855d0b1a05a431a85a91b5a26bc4818609026204cc51289b51a5a20bc2f690c903ca0e5c35b8919108a43f4251851f0f4a21020f2c037002608d42d48dad136a34b486486b31376215c499847f01860ccc01682330b2e18d41f9827b10f6032c2d884a303ca1974626884b287612220f2c2a903ca387c2d68033123a1ccc28f427ba192211487e86bd094607942c240618946131c42689051216246426180610a3e1e9413d877b1d910a2e5828b51159e097e6ce8b52818744ec01b882f0936097c0168037002608d4992810f0042357c935828b01860dd41bb8acc818718d40618cdd1eb9030e2cb89b519aa21c449393e70d521aac7ae86351322030c2eb885d0bd22b3c0258d28893700b47ce428b846655c212fc02d1f3a00dc0098235046600b423f85bf04be20bc14585970c6a2e344fe8b0d167619441ba89910bda26d44d789bb018634f4493890310ae1aa435585d70b5a2214446849b0c1213b40c1843d23d113b607a91290235126e442865f0cc615c407a8eee85171a7c14589b522f63f12145c597124d097e0168037002608d4a5d8af315f2090e2cb86350ee6449a0dfcb3309da150459f402da64a00840df8233006e004c11a85970c6a20bc01687230e4e126c7ae87c1244a19ec32d89af120655c430385e90a222b3c7858245048631e2016c037037e08cc009828b00aa1f0491286ef0de23e34016855b23d60bac12f402d805a2402145cd35046200dc4178013046a16a4348847f19d61fe414586888d2300dc2d487cd285e014c01b41bf837e34d40df803710461bc411981dd241d1a264698e81236e31e20dfc037004220944178233002608d431a87fb0e461c9c3fb8f5d009e529424d867b1376215c0df816907d635720dfd18d002a1a2476681bf00a643ca344c14d0a5a1c6233dc63524da0c8432845fd856e1dcc5a7907915ad126e393872304620f5c70d86f90e463a0415b42338bfa08cc4ab847e846717f401b849b240200dc2fe823309350dbe27b836f0ba519c64178b328bfb17f423f465d96822cec0628b3c8ca338f44018cdd1b064ac22fed325006e03fc1d585a901f2076e5ed81db1e9515063b291b68943313c124403788fe128418f8036894312845568036894300dc3fd8063264a255c6af939a806f16a401b84a11cfa093439180890a8205a213ac24d011209d22a0c29d1abe33ac12444a1806e1fec2d484a10e46281414e44a18c6a018c25089c113621ffc33085971262181c2a08803056618240ab80370d6617f425089c31a7224cc4e080630cc2165c2fd80370ff616a431a85b10bd20a740138d5f160a2d445aa8acf24d61e9c2548ff28bfb00ac251806112161942250c0630cc2128401b80630b521c8c2f4829d03c617f2328c5e9098d046e0538155026900de08d8235006e165c71280630cc2128640b8f9d0f4e3f1201bc11b046a559403186610b523f142f489ed169e00dc14e8acf077a398a128c2311ade0f5a08dd56500c616a4044816902360944250860104622fc4ab84601849a180466944a18b5202240b48063000a17542504601829e0932128d5650b52093404481692276018c8e7957120e226d44388d4f03c64c7a08dc8910b5202240b495650ff618d44e089b10ffe0f5c3b9811b004201341288dd2826f04dc44585708bfb2c148958b328ba30cb48bb44a196ee2c245b88e9f0ee6536224dc5a91ba509d60638d0884a3022412683b119a61644393827524ee40cc12844998ad608d223fc5a9285d085696b91c2838705c40e141bd8a36145c13f88de82871e74377413d954205a2049cb59012604f208ac7af042a3f1a049c093258d040e34f867b1a89032644a88370652032408180e114661334544914f1d9a06f40a1936281930c7c058409388fe2c5c24c8b95012637cc5cf869f022a34d47a78bad0df22d6411f8a11106e3a1423e80c90326126c4e189c51a72249c6c48cff1c7220fc83b82ad118e0c1a064c0931a6a2d646f984990df23a1408a8b9f1ff611fc58b8b950d3e3d3c5d68bb5052e2fac2508cc909be172c9b18a1d27a61d847058d0d165e26145238d2d019112865cf869f175a1be44b289691a7232cc4e2898501922fc46868b2f0ec2372438c447f812637cc08a8f4f175a2e7c24c8b95176a3fec0d1cf4b17b6196c26f93db102d024e04981a3064e045494e41a3863e) (ReplayFast.packedGroup 6 0x2dc459b837509b225c410781350de6222437c872710d20ada208c82b00c60c9c40d89c51b12270c69e8017102240a43b08411263a2fec3af879d17721662348c199182111ae1ec8695085e08d419380930d5a1d7c3ae879d09961d8423580630d22170a356c719085e149c2588e788d37264401946958e32116403188310126075c21782350a5a0f643af875d0f3a1d8468a44cba6ba4192217c42f03ae557429791a30c42069ca43442f810e004c19390650996468c830871882f705ec21746938c962e445c6870715ad1a468e389c08d13018c314866104a119ee41793648cbb1e9c31acf5316cd185e07c829c8b7b068c5a745b18262249ca6a45a793fa1bec6324441835a1104243433f804e00a419f4587938a362415b40198cb6161c2b48661046a00646a580848033196c00c88111d22186a2c3c82d10562d0a2b6c84b06ea1234aa283f70cd515ae0b48b2c8ad3018c5d9455d8a36145c46f432f865e16da28fc38d202d143645c8919050a40ec3a443f98f4a54ea163c3f906710616182870329fe12340c281b10d6e0b1a27cc811239246c2276c7030f524542263c7611ef512e6127871889571aa436c85850fca16341cb44999016126224dc81109331d641488e04891f11649124489a13e00e2082c22f1cd6116c84c9209020a476c8f1400d8b1a003223dc581104e1a1a22ac7c124ea077c7e18bc4869747ac5e343358b0e1ea43f2432f8d62034a178c06b09a616ec89a8d04834f0bc40d3858100290bae6398bd483af11540eb429b8d7a09f619a880084e703c441e422394da088a0c6c7e70a1a210a09bd203178d029e1f288fb11f221c4471833907924c8c16b818d014e055409b4235846a40145c3423d85d60a6a0a7c3ad029d069684687188327324c61441498ff202c42dc834b0d9d0116582832f008a1fdc0d28ae502922c0c418882f03261ca473188f4832706945728149160620bc0c9823d0279064e02281930e462c340d28ae5160a2b245898b110462292a11ec1a515ca05245818045047a064c5828617105e4de46d8827c832708f40d28ae502922c0c4178b19008a20c447a8009160a05a42ee8b090ada01143fb81a515ca0524581882f106223d45828b1316322c5c37c8b11005e3a5c0c941a5847a024411e8505161a037402287f70df2398c5898b0f0d3e43bc2dc862313f212dc87e8b16829311f4022823d02921ca45868b13160a11ec58b80ad0c2d052623e80450fee08f40a48f8516262c3c0d2882b16321e9c7dc898118e2434411a923f217d06965898b050b1e445c564847d13c22c5c41b83fb00262c2c3148cdd136e26ec6c48857142a207c2de91a704e61de40d8840c82932b240228b0d02922c5c2558b12808b08f402287f882932b2458684890666445c23e8b13060a20ac0f681490e262c6411e8b05009e1cb42c785a7034a2c2c58484b90f3a45d470286b10e3112265898b110462481a11ed571160d05265818ae502922c02022c3bd008a15ac1df8ac9076e2b941de8b03008a2c5c58984ab161a2c2c1fd8629100626dc6c48b0315922c4c1828b051f721c7c68582310ec243948c54045847a1224022423d8c8a08f2022c7f3076e2b941de8b03077e2b244158b19161a1264475848f101e0f8c58983bf15920edc57281ed10562c641de8b0306e616dc05e833f119e234447d89c3184222d4795804502d1123e4158b190fe60edc57283bd16060efc5648b0d09322554408828f0c9a3814415848f1be2135c507449996262c440719206891320ac58c88d516260ef41df83b70fe61e540718fb9130231c4a39447f8b6e16d406d84d30d1508f62db8013077e0ef41db8373010a36f447583e3211a034c196823d05f232ec48f404596062c4c1828b0b1026434411f87131462399c12c8b11041e01140d286f10f3a170a23dc6b3160a00b458387fb0ee61c4423d88f500262c2c8db82310bba17d4584857b155511ee58287fb0932163c388877316061fec8bd91b7136e08c46c4885b1592015441b43259d66370c28d832488c726d44d788e11206182430381310266146c28c89270d5e21ca22ecad500262b8a21dcc59107d087e10f843b06b109ce3ed888f030b12140c2848c804b00940148258829f080c18f86cf24ee134402694b7029e09ca229c5050a550fce3e491ea846708cc17fcb63005a547a119c94310562cf42828af51abe2b641c48b9b00262e045cf862919ba0fec4da89b7137621c46c4885727de1a6c5a882ff20f217743b0823116e6090c614407d80fa2322019cb3d13d21fec5a0847b168e004c11a868f00662cec32e917b0d3e1dcc37d90fd03da26dc4d78d8912062ccc2c791b71a16130425d8e010f561ea401a403388f62d1c119802d166a0ccc5998e7f0066048c0584233976e2c0c17b847b168e00cc11942f786e60ddc4de8acc8067004c11a8b41167a00b459a8b330e0a090c59f80330a81090e26984d1002626ac22e803e846700b459a80130ff61a3c19985b50b7239e44f780bd0aae3064aaf832d27c1003e791800e835f0fec4da887123360e2c6968c450d3e26ec42b86ff0d763a2486984bb03de079c2c288c3035e0e5a0f2d14109f1030e052835a80c32bbc5b88ad309562cda016c02d1ea500de11894a907ad00b6061802d006e004c11a806102a617a40f28b4e80c3)) (q (ReplayFast.packedGroup 6 0x18c1938045078e1fcc74e8a13041b08d40558a750b2e136c97741a580a21c648d885271b09065671b881720221e7438c823723c506263f980b3006202243308234826b08dc0c5411782fe16fc0288831064200c40448235064e0114311810b10220f8c20a91b1105614ec031843f022e20643ce83d32309045e08589c910ae270c69e8871087e18ac31289f115da3dc41ba9075188e0ce4220840d110a129a085c625166902ae1ba8cf517763d146a189c3138200040e788711262182430380ab031212b42d6888d02360b1c09a40b3905615a2028c32d17ee05443c28761064200c40448235064e0114415883100c61c6408b80b3011e50bc0ca84f10cde113c0288e37138627044e289c90b9e34f44988d8910ae03a40858f70822f1c640188089046a20ac0318327008a20c45fb81510f0a30543b083210f3a1d3c3a881a5143605fc10681170b9619bc26f8817138627044e289c91a7224c46c488570c6a042c4958b60841b13d410684b4834b16042bf84fc82ff00c4a1740b397ee05443c28761065a00c40598295002a05fc38c8195906220ac1908089064e50bc08b84f500a1045e11a80630cc2011471b89c3138227144e48d2d1a7a24c46c488570c6a042c4f88aed166a2d845b18375043e1bec6c8865d0d6e1f92085c63510e234b411a8597124e52ec7ce82350d56169c34f8b3b201610fc5dd83751a86182483a80ab0dae12aa059c031011220ac60a901914361d7c25984fc80a34b9437740318e32042c1e883df00621d74258805121724102028c10b07be00c43ae84b10a4e144418081290b6a08d405980510f3a188c32b882b00c63b9c30589c7102d00c61e8810b07be045c85c8bf70aae1d8405980510f3a024c31180310cae45143a041178b6a1d8408583d506420cb4059805107a2133408b8bf700de0afc2db80bd226a0a640f19301032a06940a542998642042c09480b300a20c9c0228093006220dc00982350f8238f44d789030c52182434d8962834b495c52c411782160f7c1e883da821701441e8871902161d441f082c521ae30542da84cd09a21e6a085c7190216045c2dc84cd057601ba0b8c5b70b72133432b4117865a0f440288719060208d40858321093e02cc3ce8327008a02f489a8171012600c408b81a505220a543aa806f0a76133452385b51832137c31182990f8220bc010869b15e62bd437d8cc6853315fc26f879d0532078c37387d68533018c022859d01261fcc40b89c3138245144a38935124e24c415992b10b8e1824352800101e2055c46f41a587c21d746258bfa822f02cc1908aef07a205c40498051064e011473d81170f8220bc34d41718d62203c702829107c1045e11a806301663b9c19080510f3a0f440498e7b128e205c1f189c107c226c4148802122f601bc5b884cd1831042e1e880510e3202cc193810b02ee05e406d817107c206944088bd1052a28842688116823340341ae8f83166d045e086809300621e740318681035200543e1881705ca36e41878e0c82170f440288719021612c43aa90b90b75042e1e880510e321d7420893d300d202cc51085b7078612dc3118e0502ea042c08680630d0206a400a87c319e236e2086c61d26b9042e1908093046a02cc028879d064e0434085808d022e20bc0a687d5023226d414c86f91a6a234a14ccd2d023226dc6c4947119561dcc6ee85da823345ec3288b3a822f045c3fc8127009e1c9c931411780c60ef41df82990bba0b8a059c051064e045c0598719144201ac26884b1095e1cf49e985cf0b96539421380fd0b021a1a059c719065a045c08c806f229202cc02884cd0a4e0c8452388b327a645c489a84f5002a03f42e683f308f502ce059852728d1046608b81190b6a0aee38c84b1270904661e881170036104c148806d0e32301432b401b85220f8438c9385180a12cc00d411780a20f44193804500861d443a7914f06421c641f083db00de2fdc7d382bf0126045c3118119148e16e427a80bd206a15ec4f782270c26173434d82bb2145046625785cb0c2627ba08bc5b50b6e12bc81a85cf0b96046408b83f329c10f6e03490b922f9014619383db05221c64028846b008601bc51084d1095e1cf406d85b71c0a346a028c3db0e320a44028846b8eae2f742938e0880a30f6c1ef871907a2104414a832700a2005423584af08f220ac24c8bf70d0216ec358817117a206a223cc71908d612bc1ed84111e2d11ae1ed87530e323c5425a8d1b0e320f6c3a98291096a1334037829500a200541ef83d108220c9c41584990d021ac45e881a902e216da028c3db0ea61c642088051105612643c5868108f24d02028c3db0ea61d84235871906420f442088327008a024c6658ec3148e20a4279806301ce01444eb822688f312bc2da446b87b61c642088831085f332c78b4411852a0a4404391a3002a0f7c7db43db87b62fcc38c43db87b61c645fd875e87b70f4485c83db0eb22fdc32b43db8aae153c3ad43d187b60f421eccae915d641e456343d1885e0c9c34a871907b20f4423a84cb0ebe12cc29685cb08d21a1a1e8c71907b20f4434a8321085e08d42188327008a0f1c235882b1dce1f540318479103627044e289c91262362442b86910822188c4058e05256a1d643ae9289002a1e743eb8511096605fc82d86070c1616742d2896313ea) (ReplayFast.packedGroup 6 0x20441188e41046a188c41580630cc2205c4e18d2d032a4a5c0d2859d004202ac04f4195826a002c08c8e810126051c3b088110c9a193c4188065064e0cb40ca85b904161fdc4298a2e841716e426b84af22ed065609a814702321d84408864d001602142d9871909ea47842e54147823204d400581471d02024c8d8864d032a16d42669378832b01940ca804f001604640a38e8101261fdc19380451056018c1188085046a0c844188661102e270c4388d2d1c8210541f181a500423f9404f80bd289a0ce20cac00b0232051c7408093026a46c4326882b00c608c404282350642198440b89c310e239041f18cde82f71d8c56d414782321d8419081350e46416c36684d3135a0b0420491b102f616da08cc119026a0c8403282de82330654415800b032a02140a38231064201940318ee7102e27146c4823511a621646868118832b0c840498147001608c403288d30416004c11a819510b1082e0328147012600140058793064208c40318251102e188c4e189c51a5a362410b820b0d1208d2105c32100ca04d41938087039a082c2dd839d206a0c6a105c73f01c222bc55741cd949a078a0a3c00b039a08d40098085106e0c840328135065a082c00580850f26021c1938db1092240d48bc82b50b9e51e427a91a3028e16d20e6c00b04620c8403281cd105620bc0498e3d136a26dc6968d89042f234c15b90a915f223c45c841cd801607340f8c68901250736193804500c6002c118832100ca234c4188661102e270c4e485871a5a34f442b8ba314120c5c5a0919315f22e4456e8b5528f61f4428191ab06fe25c425d84c1089203ac2d64195a36e046657c8ba316ee2e442378adc813f2b346ec8b3e8103002c1189359013e1d94040409fa6b2471c4c1809f0a420ada032d0dd00c9044e59d8b3316821c448db4065842e01943938c5280cb002c63a8df30532203419380451be60464049800b046a3a0471e81cd041e26d449a81f10e4e01942ce86f309be044c2e34065801637cc19380450232024c11a8e811c7a26d44388cc318b626ec42b81cd1372253c69e81f11cf62dc459b8ab51d7a0fec0328e5505b206540f786b726b107360058327008a024c11a8e811c7a26d4661880d1a7a0d74089ce81046a18a497881cd166e2ad4089822485331c9c23681190e4e04d46f9800b0cf2416c3cc855705e1046609a8df3064e330c393800b008a021405682311056018c2e189c31a7a046410781a523ce440c97a8cb4834b0c9c0228cc31056018c0058231010a170c4e18d3d101a04644e4885713822194438823525e206940e6c59d0bc2249c3508abc834b316c5ba8b77166e2ad461e904f087e41d44b8903f05a621ba09ac135005a024c4158135005a024c41881351eba04d40d28327008a018c00582310642022411a8597078e1fcc21f8819138a362431a86250cc202ac1ec41a580c604d40168093056604d401680931062002c1188fcf0e4e04d40448321064e011411a8597078e1fcc31286610bda02ac69a8aa8826b022411a800b064e01144f88b6501ca2cd409a8093064208c45b38aed06ea0694031843f25ee44ac26c89c3138227144e4887110ca362442b907512e20a641598b611c861a849658c3d1e8a145c0e6843b08910ace9ab942e85332d9c1188b3524ce2b420d2c135031320ac049413580162d940448235026a08c45b3876502ff46dc5a44135826a2b445a485f51be62aca09acb670e3e2d22072c82f00c62d244b38ad116ce1c7c0058b65011208d474b80a59062024a028c831006346dc049400b80620c9c02283c700a2024c016800b12ce2b4405280e516c20c8457687d316cd03960528051012600b4018813500c603943d38b66826b20bc00540e580a2024c01680310016259c19380a509b6011456889f1011208d497b88171386270469c80e50df21b8c6a28b670fde12a2072c32d00a2024c01680310016259c05286d501ca1b2c36683210576081a052c051012600b4018800b12ce022411a832716c620bc03180a50e46174408d879d1a2a1d841fa905a82371c8c6d98caf0592458c3af40a5865a00c40288093005a2d8c5b083270016259c052808b046e50bc005803100a2024c0168089046a20bc031871923c61e7468a877316cd02960288093005a00c4005896701120c9c0bf882f0e3213d49a185cb011e0bba005c32100620144049802d026a05fc5b385bf166a27c404482351ec20c9c02283c70fe62bb466e83fb06ea26444da89b7135e26e44dd8ccf1a7a34e46c48903129e215c0c48b63043e065407a8431034a196c32f88290a9215c43ce88a1121e222c08d800b014a1fbc2d1843b071e38e4372870509d50296493860d039612b42d6400b9a7a0dd400585a5014a249c1ae869f0dae086488e81f2834b06942d285c0834b0dd414c81a51d7a06cc2c685890ad906960d280cc853306c40aa869d091a18242c487e10fc61fbc2d1838f0dbd069643d887d098624e444785890bf21a74241907681eb2cd457683751ee225c40618e73019a45a407a4195830610f44a2418983c201543e0947d1f462d8209ac051012600b40188b3501123d84193804500c64bdc67a89c11362337408bc32115d90146018817f1056018c1938117065a01444188189034a20446d1819513861c6414c901102690a6604483211a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fcc63885c3016500de043812713ea002c5ba8001001e1acc040829702321bec0558235046216a40328ded01260e1c73d91c7136a26dc4d791b7006e43f44c18d2d12ea4fec4818a6d223a0c92093c0010d66002c0408297046a167408c80ab0462003c2d480651bda0c9c0228bf916a627b42384119810e1f52081c0b3012502ae04387d500021acc00592bf06423904193804506ea021c3f9876316ea02ac0594081801608c40078065000237b4359847d064e021c022864b01024afc0428321046a4a5c2ce8c8502f62b72040c00b0462021c3ea800f0b52002c03280011bda0c9c04380451bea2b4c56d89d917f2040c04983e901021172081c00b00ca00046f6800f010e0c9c0228df515a62fe44ec8adb0b52021411a80818b3a11c2007c065010e51ba000c47d00ca1fcc0008569001e08cc5c6400f8fe600042b48013046a021c005882b0126003c5ba83dd16ed003e3f980010ad220ac0498103001e357c185400f8fe600042b48013046a11f44158093010e178418b85dd159e02041828707064e01143f980010ad2003c4158093020601940058505145212545a94103810e002c1188065249a2dc47408b9117f22d3a007c087285d000604380650016003c1938045087e024c95b89c910ae270c69c8d3d010a1f544098ee7046a08c43f980e1218a3744000837502062dcc5b88b7506ce087c10e86a712e2357c55a8e73207e06cc07583e307ee157435b863f098e2522081c327008a11f40708375010e019421f92b7138a36244e18d3d0faa3444081800b046201945c68abb1abe49ac7d24103864e0114005800f0126021411a8065010e10fc95b89c10faa16744e28d89046202ac48a835681c30c8404392a081570c8404392a10ec2002c04282350b3a021c0328327008a10fc95b89c910ae204c77383c70fe602ac311881107c60c72007c327008a11f408189c3138221c469e89b101c2049c190811919ba0dd462d8623001d046600581191d01049e01680871c51038623e80e1020504661938045087e021c0328af5292a20346af8ac68207019419380870016001464c40e5971e141455e40e1938226c440083fd0ffe05945f68865138634e41938045087e0c844098065010e002c1e3915915ea2bdc57789dd0d4e422c31f8aeb0a7e13941cb93491959021e10b8087001608c408c80e500ca0c9c02286930642049c0708b3d15d2040c56640e1824e002c08c808701c2024c1908085046a01941938045033a018c3308e9d1fda245c5dd419d81c20622093c0e50016046404380e101260194193882b25790386005811901ca0194193804501c2004c11a8127171e2e4456b819d1719049e005806501ca493410b81190c963a04650898312ca03840098235010e08c419380450c963a049268113056e42a42f88e1481c3002c0728e81042e021c08c8065249a0c9c0228063257a192c1aa4087906203940328093005a19ec03280e5105e0c9c031800b257e1e4c0498231023201140938235010e00840f18321039a01dc37c80e1044e188c8d183770b720e6c3ff82a1017a113c4da89b7208a34b46c4840301a21e22043c08700ca0c9c19087190b26173c25780b0823303940058217015a0a5c11a8119105e049a08cc217015a024c072800b052e08d411881191d0216a40328327008a38f44da89b7135e34b469c8d8912ea240c19089dd15ee2bcc57a8af915d233fc6ee8e010df6447471c8324824f002c0f84119842e02b404980e500163a041188297046a04644178d1500c50466072800b052e08d41188217015a024c193804506660194740924d006638f41ba83fb136e04648228d8912ea02f48a485b90b6e195c0ba849109ae34d41df8021095e049c1ab85cb084e098c1358747104220947f74217842e039408bc117064e01145b0806516c62d2437f800b16ca27c40448235249a0f1c1188b670b06390c3f28985130634b469c892710ca3d1c6c88dc51c72169497f85e511823d92112c5e91ed1085e016809301ca08364158327008a00b40498831001608c404482350b2e0194031924d1f9e10fc77d9122841700b4052413584ba2d9a072c0e5026a0a720cec25d1ac62f32072c0e50642357c09a808900ca002c1938045106200840ce84ff00ca49ac010800b0462022411a8327008a0f1c3f9820b16c62bd47d2862505fe26140318d3d0cc20832105c7070416165c0ca420b841641e412f420b84321c1c182837d130a335469c82570dc614244f3419d8016357c044823500ca0c9c02287f3159a2b6c56c8ff10d4e24fc4e0912b016506565b1928715a22cd42918b4881cb024c6af802d026a2b445a480e500ca00b45b1870d00164a1c1938045144e2cd209ac00b0e32007c268824f144216e405e81950a0a357c7a1804f034a04d404289cb106220ac3fb86d100c6082c0ce84750475082e03283270016008474d801f008a052c644823b01d210c489189c31a7a0d6c6e882f6834b01b40218a22826b357c282862300ca002c04986570026018c01783bd0269065638c84d10b7228841909134826b019419380450d363a7208cc065064e018c005804502323bfc0194119a2b23452032c1190ec2019409a8c9320b5051e6be84752571027e5218f7511da08da032c14702321d84190806500160c9c02283c70fe63a0404980851062) (q (ReplayFast.packedGroup 6 0xe401581732a5e018c282800102d200840388b630f4e0842038c0010056018c01c850502e654bc13a82350cc209844e18d3d0bd20c7c6ea4039800205a40318733005600e43ec82350cc20c7c0228ea9138627044e28d391262362441b8021242e33ac37c80891dfa168c2d28597259e459497789f10b061e9c67f8e390f020ab47bf85c5002201c40bd408992a617a47ce869f169d00e6044802b83e200e4015879d0462059439381490e460edc4ab8217230a01a406c8422842f0b248f19276829307c401c802b0462041c0a4829c82cb1e742ad9276805707c4015872319d6059414e421184222d9a0bdc97d0c4e182a015c02b09910526191831f0922195427a80d6805700e40f8800102d205240bd8ceb1be6255c37c882b008a018c5f889c31382271449989311b120adc1068cd3046a0844312802a84232cd45a4928515a100ae33085970bd2354477e802b144a2d3c099884510d108361128e4282f70a740a4c03903e202b40bc817b02920c7c32a86eb036d05ee000816903e220ac0318039015a05e404282350cc205ec4c08c71103a02d20bdc8d3056e3da42c787eb25921d8c97d403983e21fcc01c80b2822b1d1c51d874480730c7c0bd90dd15a600e455a8179285d00e659b8b77000205a4022837d08720454182895f23724abc47d88f911ee335469e88e318e23c848298ca70ae2222c45d8039169634bc4b041f182f6024c01681f116962d740bc87ce83e30c7c41b81f10e4e013c3918093005a000400982350c5207f405b802116c21dcc15c41fda43207f20f8cc77036d03960728b40839b024c016800102d24f5446641bf8026310411a417b82f6389a0cec5dd146d05ee1858179863e224a0b2c723015e49dc1a484d10d9d054e1f587650c52118c4024149831649da09ac0ad106d04be00085aa806300c4795412780260c2c5bb882b244104664f180e70b7e021c005804501de132208bc007031103ee1b989e30246554a077c04f0c2e03ec4158951000205a404983eb016249ac09788f9130603bc12183ff0bf903be0008169046201d43b2911281cf2ba4019818881cb08c40df40e18d1a2b3a043c04f1736021c07080e5063e2bd2072cad9167a00040b483e507123cec9f78271157503860438b9b24d600040b488fb11f223f44388d891f4a08c40708af52852001c09181070125038618f8086815717d455d408797362b6459e800102d21fcca1d80870ad208cc3968b8d015623e44d88de1031102ae182800102d23c9c3dc8af519d62aea043cad9167a01141be800102d250ec5cd8305010e3cac3dc8af51576114c044c72d19d5021e0008c3880ef00b40008169166a2b441268d7b193626d469e8dfd0c2e0112032c6670f0100c63d393f2801720bc005835100ca003c5698013000200c4073872906c21b2ca3690ad0af21eda018c35100ca003c5bb8b3716961c144fa800102d2004c11a894d16e220ac0498e7b070e1dcc87e89b723fa00c42608d89026204b43d4884b1a15003e0098001105e003c056807704da27bc04384910a8a05e42d986570162153c191916c810f1ca4121814880ef02b46af857a80cb002c0008169002608d403b823100ca2b3c5a989ed16aa02b404986290eca20bc599843307d636ec4db89af12ea2384759908b147e0f2a032c82f1056004c11a80930102024c3148064810308c40098235167e2d040198acd0eca2ba40a9811280cb024c118800102d201940448dbb010e26ec38288570101022600081690866024c1a892bf1bfe357c058915d259a379a043c00102d236ec4db89bb1b12215c6868081a12a0c5a032cadb24d62b742c7806480ef2d2c5ba8013000205a41188b770e0a163c4178b371056024c73d80658eca125a005c23f06a20004005882f001e2ddc4158a2c801f000400780e7048628842dc86d103b2439c369400f8e5a20ac3fc857b13321242005c189000205a400580650456003c386867080cb019403b8e81002608d4118882f022501de0328013046a1acc18b807712ca2f341954077862e00040b48007238e45743b280e480cb00040b483eb1e0e0c5a007c00102d2043c1c1822b0ce2011c19582310ff6004c1a8826d043208d4946896d116e237412a835d03c203a481c8de71cf220bc2ab8fbb1d02044a005c23f06a22d2c0058aef01221f3a005c23f000205a41a8800706ee235c41790ba8003021c0008093000a02040448065064e002c118882f00c651944e18d3902320d9c0008093010220bc005808700ca018c0029465138226c40708e61138a362405586230c7218a411a800f0bc249541de802e801f0004049800b010e0194040882f00c60014a3289c11362038445f800f138634f44388089064e0114926879300ee249c0e683770b42167c6d38c5b01de11241ae82110b5902ae00080930016021c040882f00c600142ee8e4b16a5022604480930003002c04282350002021c4188b370b3a019459e8b3f06be20ac78f806281130384000808700ca002c3fd80330776313c41787f91b721be421240818002021c5db400f805a002c0448b65026a2d7a000c081005a024c00780010d660832040c087001e2d7400780010d66175408b40379d02471a007c0ab0002002c118800f010e046437d8127169634344c08327010e00dc00086b30016020414b823108fa) (ReplayFast.packedGroup 6 0xc4022800102d21fcc465887118e22ffc4da8f5b1bc2040a073c031001e00048a485b91be2135a013c031008a0dd4000816907ca10cc2d487f3015a024c00388f91f82403c4b88569002608d43148c69132226d44d78027017a21c447091490b72124466d84d71be604cc24f8861171902de0188045000202dc0b440b3806201140008169016602de0108317092206cc05e829e816700c40228375000205a421987f31e4e23ec47c88f71a7a001c638809301033d6c05940618062011400081690866003c016862916ce2bb454e8ad0806301842d480310c2e00c40308081005a024c9ab80b7004203bc0318f9d0f4e17a42de40b780c200b4049803110560432040c03112ae4c94030c031010201845b18957053901860188061240601842648081001e00040b48af5167a08cc1f280b7157606cc1c580e707521fe45a886f9020d039e9f78cbb285102de01889eb01de1cb2030c081006200040318061280e02d44f58123026a1cb205ac00f15ea00040b4928b11f2001c04980ad010d018641b803112ae018400780b701ce08c44a88063046a198405a8063000205a44038f2d1039039e90484f503160db42e740b7801e00040428edb217e0be439f40818062003c00081690daa020405b80e7002608d407780fb16820c5c57c944314122d9c0569543012607445c881af18d103ee07380b701021b5438280fb020f00c40778013046a02b4aa1809303a20ffc8db40fb810200c436a80b701ce4db4077c3a901fe076a073c0b70062003c36a800102d2018c09a8b6715da2cd412687a7046a2a04559812303462d8205bc00f000205a412486d50062003c07d80e701de008408c8b6681031b54007800102d22d24040809327c202dc08383a9106e1fe45758b3316aa27b45a78013046a1be40038bef0d3e534406287730c5253e44b28983136e26bc87e81e703de157c41f897511c2240c2e2832518d9041e00780810daa02dc0008093255a00c40078b3316aa03ec07740b78062003c00081692a86048c08c8248810300c40568080806350bc00792a100621f52038c4391e5d00c60008169016e00c403088991a6a357c37c807100c620dc7aa82351dd21ad44e189c51a5a34e46c485a7020e1774a0a84bf169d041e3d38b37169625345b886370bce3dfc098812d08e501c601888991a6a1be46af80b700c20d44007800102d2004c11a882b012600143148033000e36044a58983136a51c4696869f044231943b990fd1696342c19a84c10b1e01c434e40619be6013403040b7806200e444c406187521c9c43c40399be651ba018c00f000205a401c803113d6008405b802b002608d4415809300c22bd456c8233071229545c64061812618a4002800f00024f840b480210756326c4dd8857020e2bbc5698061060a0e24246955f035602f491841078c5200040b48c9b135e240c4db8d89136a1be42ce85dd144a18244f681310266041c49386a90d5616b42eb888f2a7e44742244107801e2baa07cc84702f502de00780b6806300e40078031016f2ba40198093010320ac01540318062003c62f80310a9600e4040800102d2018c35a8f2d100d02060078126806300e4007800102d21fcc5b98aef166e2b4c5bb8031024e15a201cc039005501d60078248807300e43918013000201d44f987c108aa264c415873f1e2d01d637c882b046200040b4800f01261f5495f80748073004c00789eb10561f5405a830b244100ae097800f807233ac01580b7010209340078039004203e496783e7051503e601580b70df2020400782310072008408380f9008a17a40ca4107810250ba05bc6f90e5200e401081070b1e003c040802b049a08d405b8231000205a44158063063e01141068e0a820f003c01c8021010200ac1268235016e20ac0158081049a4b3c007924d046a00040b48063063e047477e8044816f08c404992bf005a05fa040c039076e02dc3fc80dd1a06013c1349217069e49dc73b81708073003c015800102d200e411f83b5113208c4083924d052e08d4086829d0b5202b43fc809303a21be404086291b7626d44db89af1a5a36244ba890301a24954854874704fe0a0c14085f516a22d545a783251bb905969f2811482933da45aa410d826a0a72083c039009a0c8c33a40e182b23ba4042809280ef004c11a4039807220dc01589430072024c0158001005a003c9358659063e024c0008169008a002c2df819c807320ac000831f008a303c0078085005608c403189951f8e0cc410c80e0803b024c0e6802d0ed9003e00780390539003e01c802b001e007405681070e5a0c7c24883430ff1007601c8898801f20dc0498039005600040b4801d076a0e7c0078a3708ce1774516401d8056007400087f900ee1cb40ff81f7069216e42db873f01b315148b64077802600040b986c728da14942da401d802600e4015800100ee070c06f831f001e49dc5e8801d021a10ba03bcfe101b100e600083b7007201dc05b87f901ba1414415804f04d203661a7842b0c9101de01c8733105600040b48013046a00ac0498f61005a2d8c59a89f116920fac64d89b5136e26bc4dc8d2d1b1223844a785dd16ba33ac03b86f92a4e00842c18b6112a6328ca688cab0ee6434c3ce87a91a1601c434e865b0cc620a42b8884b086222ec0968d2f079d01c60d8819a8073))) (q (q (ReplayFast.packedGroup 6 0xc7c0fe400980162bac418802b0ff200040b48009239e24da015c00102d22bac00588310126001c4e088d7004e2d2c23e83731eb63cda013c00b1062009c01591fb00560c2c018c00b000205a44178179049100ae5a880930016009c000816916aa20bc18f806315d61e9c00389c11a1d009e2a5800b000205a4022830b105e20c40318093088e206c4e0800715d605e404886151c1900764178568801f20bc005c00b1666007473f800b804e007401880450fe6003c2b48033005620ac049802d16ba37cc0058b72805700cc00e800102d200c43f9800f0ad200ac1f2804508662ad40408e72806700c4022802b06ea00040b480331a7a00743f9800f0ad2004c3ea82350866009c11f8d110b3a0d6c078805500722aec41580930c520dac1298393124d00e602a800102d200c4022843300560dd40198d3d06b21fcc0078569002608d42ce801d004e018449386db0071018669c80270bba357c4938d350df22d445a786d9199101560138df30fe6003c2b4802700aa00040b48031008a10cc0158375006634f400982350b3a34442a583e510e20cfc00e87d5157a054c0c44033800205a43f9800f0ad2004c11a802b07ca26d46348188801f00c4022802b000205a41f28433003a003c47289c307924adc6d08279239e1e74118814303ca1d7a007c02b006201141ba800102d20f94219801d00c2003c330866700e22ad47398c47006501c600e8027001e056404988131dce19a4333866100c200c4022800102d210cc69e802b06ea0f94438833901863c840878f550ce6129c5ae8637110a3e2c92c400f803a0184018804500560dd400780011a7a05a479080e907ca21c419c80bd004e3a7c73689c9077e215c67381ab024101860158061006201141ba800102d20f9443884331a7a0ce4061833f003a01c424089c11392215c4b880751ba616a4430859f0d4624fa03ac031008a00ac1ba800102d20f9424089c910ae339c0d588711a7a3c840748339017a42f4013406180c20074a38406180620114000816900c23a7c03a89c280c30074409802702b23b9c070809300c209d203ac031008a00ac1ba800f000234f4806820f10e202140b483e50866009c00e8e9f1cda272403a885721210216018804500560dd4000816907ca10cc013854b0902270c4e48d4310e2215c107848505ea0c2c03ac729077e09bc0f083368057003c00e92a0804f009c015406180020be40424027804e0074018800f0002004c11a87d500c201d404386b30e463dd441581d5012613449f0809f0ec2471c47c89110bba2bbc05b8b36810f00040b4800f003a00c43ea8045010e2ba45668b3b06ee29540c44087801e007401887d5008a51340438af3158e02cc0c44087801e007400081690062004c3ea8045289a10cc11a83e5010e3e3c7fa848515a61a0c56b89d906060bf42ce882b0126356431494f923fa1e5c3528512810f00040b48081822e23e203ac061001e0074000816900621f5457a8b3d28762b647938233253d0186007801d000205a401887d50daa20ac04990ff145a4f8400385dd11f22502013c06100550076007800102d200740408248803b021c01380750daa0934018872926ae34d400e4087810e20ac0008169004e01d436a824d006201142df800f01263d8401693e11cea4f545768b35136a26ec1ba89911a7a215c7c780f4810f00040b4802700ea1b541268235006201140078063053a092433080211d521e9c4e189c11a6a34b469e8d3911c61bb437c80890dbe249c36e92cf22ca372c97384e318ca212203ac0270a5601d401580750103009c030c013046a20ac049802d00c22cd203ac0271be60a72019c0a71b41009e00780010062009c5748b4100662cf403a80ad0e4e37cc049889519864f84009823500aa1a3c11892fb2abe333c3b280bd03c2044c04e90f080eb009c0198b3d1682003c5748031008a00040b48acd06ee01d400982350102024c52a80e516763d7c0fa87c10cfe046c1744081905601d6007802715d2000409e4033804e003c57485bf0062011400081690daa002c0198093015a0922013c5bf0062011401386d5001604d400081690062011401385bf0daa002c03a40278062011400081690866009c04080871abe02d2040c081004e1acc2df8031001e1c8c6be851d09ea022c11a80b7012602b41e08cb508fe013c2d98e050c9e202c5208b22816f00040b48031008a0dd41f28433000e18a4620894511ae23e44c88ccf19220c5c0d68ff5229607240c381f31492227444184a68117004c69b88368103009c0078af915d62bd43918081158e02dc41b808b00ed02de0008169249220ac118928500c5022e007872301022b1c0188951009e35f428e84f5028e2be4022800102d2024c41b862900a636fc122808b05c250c4179915c8103003c5758df311fd009e0188045001e00040b4802715ea020405687271be6024c44a8cc3037e2aa2040c00f15e62bac57c8031008a00040b48433289a254456383050166024c0408ff519da40b41f18dbd046a02dc6f880e701b62fdc00b828f1a0902de0008169001e2be44ee823115ee39047eb816520f102060188045000205a43f988fb11ee34f46388080816700c4022800102d210cc00793e10381009e0008031008a05a41f28375016602dc0138ad701de0ce405e80e681df) (ReplayFast.packedGroup 6 0x7fe2f6805483ab1acc0ea41fb926221940fd86050bfe03e20fdc93111c60f3439d828302f507ce0f985b683ef05ac0f881f383ea07cc2da41f582f24e7c0bf41f39ede37a4a23817283e305ac2db41ad836206b433541eb8c0a0f3a07cc74d0c0e0a0c2d180f883d304c42b841e58e362b743908b5483c711943e5920106dd076e2f4806283ab02440438763006507460488765010d073618f81a681ab03a407e835d238a03520dfc627037d070e2f984c483831a9c3d98c66837f18ac42541af90a21d5a0d3caeb0be601820d2c5971fba41ea0a3cbc901120df404f41358fce150c3f54035806a1fb2095c2cb028d016e095830c80b3016c02c4121824204d2039c7cb00e5049602b8124833b01a475b419b8bf6195a0cac5fb0ca5052e2fd814a831717ec29b41898bf614ca0c3c5fb0a7105fe30f823482f3186411a41738c3608d20b8c643046905be3238234827f04fc11a416b8c8a08d20b4c52f04690596298823482b314a411a41538e0a1fec3cf854100ee021201ac0290069051e15182bc80b301641204025804a07a20a1c79f13f5000e0018866827b432425e41358e121f72079c0f304e504be7d58032824f1c1419a4073811e01ca092ce8305f5048e1d68e6e820f0e9c08341219826020208ed3870065046e93d80628233463c0484117a61615a2089d3910ad50436768809e820f03fc0834109a0260e3484d4107845e0dc490484f523c6069c2e941038c4208d207dc087008a41dc03a40f58e061b7a000c001058503be0008bc081cf00042b240e58002261a070c0010ced036e00081ea81b300040fd40d7800222b2064c00120b9031e0008c7e817f000475a40b780021c5205ac00105d902ce000895881630004a6940ad80024cb2055c0012669029e0009298814b0004921409b8002026a04fc00115bd02760008a0c812b00045a14093800220e2048c0011749022e00083c48113000458a408780022eaa042c001106502060008bb080eb00045ab407180022de2031c00116d101860008afa80ab0004560405180021cba022c001173900e6000872a806700045c9403180021cc2017c001177d00b606b8d47021100ae0008f80804f0794377402380020e6458a863d168500860008928803b00046f5400f800234e465487f51d690036000929a8017474490d4009800220ea002c7f11a0100060028021001205e400088988013003400488a700030034005800500420ec4004800102d21fe441788310df2018c049800f1736163c00e8d03007236545c6872d0ee6032419180450922035c705879d18b90076006800f000a00840048235004600745e780aa8047003c0058005004220c44f790ef063e09b200ec00f001a002c00280211062024c5cd8009105e018c1d887f90df23a5c5cc8001003a300c39f832301b100760028021001a003c00490ef0155003e002802102f200aa006c0090bea002c00283b1001a1fe40048023047e1b54396800f00c60c5c002802713aa1e9c38680930bba2ad40178033046a205c00e8d14804f008c11f86d50042001400581e30a0a1cb2011c6d50016001401083b1004e003c01688310ff2008c01880dd200245240278269082e124a018c00500162a9c2c88da6805f00840028d030072369a016c5dd0011009e2fa8008804700140058ad30b2236e2010c00b106250bc14e8021012600bc0168b610ee600243888583000a002c0008169105e018c0138957008a382c11886011b5a008c0b7402f853a00840028009001600040068093005a27c4417806319d6164437c872315a209345b1831f046a4bdc3d3816f00a200764e189c10ef234e41098054802724f4686400580160294005882f0ff60014000816913a20922002c01d000200bc0028031094a004c4d9861102d5004e002801d0002004c031824d006212948198061001620c40498169044e04bc05f89c12802032407f85ae800b0074017800b1062024c00480051136004c00588310126018c004800102d202fc4e094011aa600044ef80c704964822017c00b003a20c4049801300c600040b48061005e519495080bf138100be00e824d001600c46ca802f18920ef40584031803a004c031800b049a00040184061803a004c031800b1062024c12680010cb60014252803183c61fe444a83a512750076005801d189e20bc030401d803a002c41880310cf50186018801d00024b8200ec00b0fe600740308009001620c42ee8813001600046dc8c4f265d018611a8009001600040b4800f00c6198403083a510621fe4049862900e22bd45cd80070b1e252c2fa869d157606ac07f8bdb1e9604942be804f04c6116c8ca868680e3002c0308831001e00040b48071094200242fa8da680e3018c0058831012608d407f8bdb1e961a64010903910a211ec73c87a7003e34540d28f0a80c3003c0318235001600040b480451062024c7fe9157228500c6016800d01250026005800904162d22013c093005a4d92006c83100150026005882f004e2d2c4f6800b00c600241d8883116aa1fe404986f900622d4470687a7189e2b3c0198817138627044e28d391b12084c0068039046a01563148931136200040b488d90c66112441f86090dda211a01cc00b07623f5406f90e7005d00ce32d8661012a08d2018c0271696002c031800907621fe439380310057)) (q (ReplayFast.packedGroup 6 0x1c94702847e8087010c024c1d91a9a01240304043811e04743b081d9256601840438075018e010c08b805b0002038c064817d0b1e078a02dc0ef0086003404792b300b602d41ca808480b700340218117011e031c9598075010e018408e876103b2039c11f80ef08fa163c2f48063072a0204103844d1cb208044c18d0d03f21fb43d689b5098634b4461805b0d8108066598200840f270c4e08d2d040326c413e86c083f3021c030809d08fa163c2f487ed00c60e54040850123ae398442141e3a57634340098985130626040f381ef1a5a219463886bb0e8e413c2b38d1e833f00541498e7082fb1d843d78c610899016e0f7805a8183027426180d701820e5a021c00d011e031c9598075023a03bc1b98043023717a408d4043905a020403b808700c21d842c7917b0c5246dc4da89b713721e746968d89129e342c17a804302da10c422c84610ad6014c8ff8ed9025a01140998131054604f4447416d9052127432d8b1a80870b14021879a825732cc4d8829a819f270c4e089c51a5a24c44328d8919f22ff42f5904f187a1f9c3f28f7f09460aa415382cb03921624482812b0a19023e959816d010a1e140b6808f03c64a9c218811701de0764030837900aa272c0dd80e3083e021c3b080e7103227146c480751a1a1be43828045101600342ad92b92422067c11480cf02f9078e0b681170f0a000407781d900c20de402a89cb0376038c20f808706e6127417a81e30b1e01d200ccf6d102e00642b541e38ec21fa40f18e6882db03bc416808101de023c058807703b201841bc80550ec2039c1b980870c5238f44dc894f004205b432d91eb0626015c02280750b1e054c2f4869d0122018c0d58fa71cee12720b6c761010e03bc04780b1010201dc71e89b71b1205b417a80750b1e38ec3f4416d810e03bc073808f03b201841bc80550162008404081f902da005402b804521c200040d4c15300e905b60dc836301fa0b140b681a883f3021c07780e7011e0764030837900aa02c401080810f0e15442aa800100ea054c0228057012e00541b187190859015e3e68056811f03bc0fc882d03b2069c1bd808106f20154043808f00ea177403891eb1d76014c2e688510afe13c4022943102a602440ef875e83f34acc03a81f90f0a02120fcd2b303b201841bc811701de0dcc00080e3010a021c2c780550ec2272c0dd81e31032270c4e28d3d1b12343437c8705008a003427b91031f1a083c54285d283c71e3c3b0847d088e078c2b582f510161fa400c925283c710c4223849d081215aa0b4c1690ead0766959808883ab07e436841c1991e0cf203ec6690cce20543f582ad21be01f402d41ad905a03ba0c3c13f02fd03ee3838703013d025e27a84b480930de402a401f80ea075401980970ad200ac00f87610bba01c4024801d00d201cc02881828093007c02280870e0a1d840ea8033012e15a40e8808101221da43b3802b0092261469c8d5b09be0274416809501121ed40e081ad0f3e1a9c6a2809f0bba01c40ec84d103c50126416809501220114043879f20f203ec04f800d030e01240ecc5b529823812024c089105a025417e879f20f2027c3828077013a12dc268804909be138c2c581d901f1078e00e81d98b9e18542ba80e900c20cb428a856a8093022404f858f0e0a025404e8d5b12d625b442a894f10ae143c00e85f50e72012430a885d10be0184077840d0c5625c434e843d0cbe15220c3c00d105a02540488045010e1e7c83c809f02bf01cc00e40d98da20c9c1008e0510220d342dd407381b23d2a034cbdb28223d2a00fc21103aa00cc04b856900ee1d840e88081003e01cc0af86d1241207647d9820700d20b044088195001a19040f18f250315057e0af86c724123eec015415f80e601dc366920903b21344267820700d2065434540738e4a2f5c36584af2411007e04b856903a2020410881d500661d8400f87251bf207ac11e80731be21d843928df90d9620b40f5815f1c0a20446828c9c82bf13542ca868480e71c9436581eb00ea057c4088e050b2a154c039806f08d242e20afd1b109a6076a00fc211013e022404b856903a20204043806103aa00cc04880770ec201d4015882d012a085c2b5814b102246c420984d30da23ecc3bb801f02be1f2c37b85770ae615620afc0a1030e057a0a5c0770c9e1934407871900e63eec2688469031626fc1f08d8d029606844144217860a10cc1f28f2713ee23f439a899a84230754019876103a2020493b82110da20d24057802a842313440154097812e00aa0fdc48b01ae24846774097812e0744040419380aa17d403a418389a21b2a07cc5f500a9025e108847d03aa00cc048876101f2102c4088623040a38140b5832d010e038c330876703060114a3289c31a723c7c2ce80710326080403a8fbb0b1e17d44a480550356034c1dc8096832701140438091013e2f341938088830719841508061013a07ac19380750112039c2c788171292270c4388d3d030617d4451815d032503e607c821103aa00cc3b088112392107207cc56b03aa00cc0488e05040a01843b080f9008a07ac6cc809e83d71c94ab540f982d6198470282a1040a0184311809d0d4e1ec404387671a3e2704471893110ca03e449f873b0a3207ec0f583ef0e6d084e2ee80708423204c049420d8a2205e2105c5e900e9) (ReplayFast.packedGroup 6 0x24c9838109034e01dc00d87ef0b4a168c2f98b550e1e0e1401481e7107e161445e890502322ccc5ea89a51b12267c432870f070a079c0f785a9185e1d8c25b82a707f216e43a580bd005a0a1200dc1090be62d545ea899f127e1a8408c401381260034009832d015e0074475801b03722574257867d284106e62ba85cb07e62f720a0ccff1856087a00dc8eb065a16d45078a211c0a203c4598469003502be19387c10e32309c2ad91e3006208b40a08214802702bc03a8093018e021c0198095013a00341e38023034e01dc00f80910192241c04f81b9008a064c3cf80731a1a004c0008089130a260c6c481ef03ce248c69e8865107e087c3a388bd050906e60578093010e00cc01181a7012a01d40488907013e003400e81418372014a057c0230212003404981a700ee16a406387f5133e2694659893110ca36240de8ce1260e0074057924d02321f442f9909b16aa05245a8814117fa0fe40e0c1e7064902be19688eb065e3814327880f0522006c05784691166283a0ded307004604240068093003a014c0de88eb202106f600e8053018e1fd44cf8cb3034e04642f98b5514622b3c0dcd339277d06b63ba8d06834b205c3ce849a8343058419b4099865202620c0cba90b7502be39f875c812f16d423f84d30d8646ca016c3e51859008e0578e050c9a0814011878d012e00740d0800c804702bc102864d1c0a00b4011801d01ba0c7c0c08031001a2f3c25b84d7186a305c4cf8cb30be6050204bc0af040a38140b5802d0046007406e831f0302099c19087f5132a26746388c831e91023604b818b011a15e466c40afa1de0072016c31f005a02bc049801d21de3814326880b00ea084c0d0cbcf0e7e135c2578ee5084d067e0a687c1004d00b600f8091015e02540cf8e05032603740c08087013e0c14469808900ea00c468589851a722f342ee804500e20c8c61a802c833f43bc0c940af840a02bc19080df13961ef440884d308ad00e6026803904ed008e18f8023242e051a0c0c421131d05e61c0938882ef426c04a4147828e2f2c04a41738cc236d20b6cd9b03d6134c702927e82d31b2c36886f903c20e420a1c6630ae105065a88b4f0292469209cc06f1c0a16dc0bb8810823b1ccc00f809d0e8a06f43a3411b8e0a050a052c64d105a1e3c2698d9b014a029a08bc16b0e8605e207ec16b03ae16dc190903502e615e40bf40efa8da07d41a740d784063f2205fc17f273205e205ac7190ad501260b28756808702d40ac916d02fe05e40d0819e8003035c08b92b3017e010c08d806301fa02942b5808700ea163c0ec804901de04e4000801f25761be423f80c681fb02fc959811b00c6021c03a80d7022e03f4021804901ce03bc702816b03d6198408e80b31b4a024409cc3950019046e959820a81fb035c08b80bf256601d404380ef01fa15ac205811b256601d40228705008603bc01d88110002007c0a1816a81fb4acc03a858f008a1e9c38281d901de382c00f803b0235035e0d680bf810a4acc0408087008603bc05f845901ae0474059877301fa01dc0408075010e00348db879d1052049c8f540fda566020404380d7023a1dcc0598085017e03bc22c807700ea018404e80e7047e11f400080c917be04ac4c1858f0c5245ec6e091b71a1643f44d781e70f3a1e943d183070982240c41488c3118e210c32d84c3107e05a40c0860881af021405f80ef2566020403a80870086012407380d7008a03f40a9800081fb049c0f1845900ea177403891eb10524d740dc80fd0c3a04e4037816d28d2149c0ea814082db1534267840f0281049e14a87c90eb1035e0938084817f4acc04280d7006602fc093c0e700ae4acc03a80490bba014c03840bfa5660204030856b000e2594042807700ea021c0ec809d0086011438280bf003e1de43bd8765024e06943ce875904f205b49d841a58ad6001c4b283f11c7205b49d88cdb27da0b541a98445117621dc2b8416d8ad60fc403b88e7137631a2093c705026204b4099840d0892223c71c85ad0d52138436e40bfa566021c03a80450e0a0204030856b000e260c1f8808500ee0274024810f1a92049c4da80bf1db247fc0b682d70596387a0b6c133026221c41f885710a9221f410086ab039206940e040bfa56601842b580811a9226bc47089b5010e001c4c18075008a049c38280d7006625941f8808500ee076404e80430092039c11f80ef08fa0d4c2218445017e130c2a488c302da4ec409981f90f3a1d5c4288201038a1aac0d2886d124a018c0f0859d1f7615d40384201907e32e42d641f99c72218c371416d84f21d643ce8e1f05460c1a06bd2b3010201842b5800713062594042807700ea021c04e81d90ee61c446a489b5135e34b40b6804519fe157c34f8c4d1bba24940f384bb0b4a171406b844523fd05b69598081010e1dcc03a8711010a01dc8db92b300c215ac04080870ee635244d788e1136a34b403a87110d660fc40428077013a010c02481d901ce03bc1b9879d02da0004064876b1d4e2f7c3d190d303ce12ec42391ff088a24942d2887282db01842b58081010e1dcc03a8711000e260c4a58077029a1d6400682790b1e18a46858ed905ea10c40b68f2500a610b49df84b30311078e18a840705223f7a0bec1650e3105a6730863b048d02d63e18168811f0e545e3405b83d6)))) (q (q (q (ReplayFast.packedGroup 6 0x18404a800f0ad60f9400f8093010e01d42c7800d240602246f88011002b027c4d1885a8023024c00292030046015c392801b23d60c6402987cb009a022c00a91bf239a0404843400f812601dc0098091003e01d40028087004602741e38011008a1c143cf81931a1a26144c18865012e422c702832705420004044800f043a3d9405789148027004c84d402da41213440c180d900a1004e00980230126069c084800500d61e14825802d06d21fd44cf8cb7178e4e441f28c2909a2134c01f85ef035d01ce3e08759029a067c51c872514ca26fc03982c880d7004c0118093034e01dc08480050b5200b482583690fea267c65b8c5b27220f945f08c2d03c202f403585f316a22d4c58286a7086606f2035c06b00e73eec904406b8f2238140c0402d805a001400980230126069c084904b178e480c2f98b1d07ca007402d871b15fe2502016c0050f2238142da86c308fe007200dc7911c0a272c02b8725024a47ac6bb91d11052308c05d81992415004e00280230126069c084801300361f04035401ba2ea381401640138046001408480930022004c0d380770be62d445aa8b53062246744d2896909f2356c326832d09be177c5a5801d1d7615d40c58f1480270f1c0d385f30ec227b45a88b5516a60c448ce90630d4e03dc4cf89a50b1a21946c489691d46006c60440118126008c002801300220012035c1a7005a00a402890e4805b1e1440883e32362134c2dd80bd02d100a63c280771c0a1934148819d295a409c268818880371d844e5874702a23d9445c839680270c9c38c84d10b6a366c0a54011901612e2002c005002200cc01480450d3e008c04981a7012a004c2b583e500ee0274017808700360e241c5809f00aa01cc03880e50b3a24fc4968927124625944c1892f11ca308451280791b2200b421a82db0f56086c05584e71efe211a016c69f0b3a24fc4b2802c80d3027400f80910f3e045200dc011010e00a401780050046024c0d38095002615ac0198077003601ac00e8f4b17b601a447583f310a2274c23540798262542a035c0450d3e0f9404e807101ca167449f892d124623e44b2892f18423e3c03c8a251b2200b635b802d0eea21a420684c3111e13a4664402d8d3e24b4497893f13062594283855f0fda06fc425853d0c0d006e00880870052001401980450d3e008c04981a7012a004c2b58077003e0244546879f013e057c022809d00e203942ce8915125a249c47c892f12e63e3c5128114800b004401480450046024c0d38095002615ac01980770b520004044802f010e00140388df10036235c68080e90b9e405427d401b8ad610cc34f83e5013a32cc65b88e3127e364419b80ab03ce006a002c045011215ac0a084330d3e0f9404e859d21f62494828893f000a16c447b88cb043a259407980f112e20ce466480cd10fa223a014c023012600a404c80008053024c009801100660254011806b11ae23e401680c90d4a1a8c04c856b034e0f9404380790daa02740448df11fea37ec3328029014500b60088093010e00b404cd203001901e621a8c7c805b00440118093034e0254009856b00d623e47c783e500ee02242198ce71ce612144b881ab00aa01e43e08df1005a232c47080ab079204a413c8759230a202c906402d867202f4016407985fa0c0c2b5808908660f94019809d003e024403c88d1119630844ba88e1022a02ac3d187df026604f42b840798ad60f9419c80bd1be200b2035c6d50046024c0d38011012a004c2b583e5006632cc65b88e312622194501833703de079c03592030136026406480788133480c3e089f30132299203cc07700e216740728a25010e00cc04a809d003e024403c80b3015101e603c87a5022902a60488a25013a02a40999323086e05ea054c091003e027408e855d027a1e8c0f4860e80d7008c04981a7002200cc009856b012a0f9465b833703ce07bc4718077013a022421980ab079209e4043806b01921a8c86386b90f82211c3af86270b1a144443a406b91c6008c04981a700220254009856b07ca01dc0448433015632dc019809d0b5224fc00dc12d026610cc1f285a30c0617fc42388610b1a415c2a38ebc8023004c0118093034e01dc2d487fb021201ac0548b3b164a2e341f2801b0e6600bc5c887f5185a267c4d2899d135232dc47186ed1b1225a45ff885717c23e3c0618185002241cc67982b1054a10d40d984ed079a11dc4408c8e80232f8405e83e513fa2f1c904801123362ae407f8ee28023072c1c980110bae0c144bc888f0fce04d43c141859f1e0f944fe903729fe16940e2883f030a152415884ec838b16745b881c7038a1b820c2c5d70b0a06144cb40c396762c9465b8be113fa10a458681bd20ea030c4bb41c589be2f6c82f41bd87ca32dc47186ed127e2f8419c93230792169409681c90bee178c4409380815302a484d41b9907e211c45e8ac3089102a603580230212024c01787f5133e32cc67081b901521a7c2ec41b980264e42054c1a707ca385c03b85a9196e24fc28f8be1067216942d181e7107e178c44080a9177a231c05e83e5134e26a44a788571f1e0b3c24384350a92162432f8ff70d3902be41f88bc815306c4054406b812604dc00d80230026024c6f880291a0a00b62dc90430b6d00a63e0807703be49d48c2875f00d615dc0c4401b8046) (ReplayFast.packedGroup 6 0x19600780610052027c01985690122021c0718a4b00e9016e4e28d891ac201d202cc005105a0c7c0078029064e029a01dc69f00b2063435d4029801a00140078087005220b42b4803b063e01ac1908075011201142b5858f0e0a1e9c705801f00ce01a201dc005001e20b42b4803b003e0244071805b00ca00bc0078033010e01d40418d0d01c2260c2888865209d019602d800f007602440028029105a15a403280838066021c03a80c71b490196002866102d6020a02dc00f00760324002882d0ad2038c00f8033010e018c65e8074807700a4002809b0076485c002810503f900a6002882d0142003c2b4809901c6024400f8087005244e4022805b00c60c9c03a856b02361a9c38280651a1a26144c189811f32249c4328c710b36276c81781fa80b7003c0508099227201142b48091003e021c03a811b02d60232014c00f0056003c04480a10ad202640718091003e021c002847d00ea00a40228705023634340b5898118e20062014c0a101321c94014808b00b500a6050804d0e4a003c04380750b1e022400085690132038c048801f00c2001423e80a5005205ac0b6868b00321e444e28d890fd20bd48df823d014637c405d853502fd028e00280fd027e3b52014c00f00aa1b5404380750b1e022411f80e30122007c04e86610052347c2b589c313822714223828710e234f44328f471b120d6407580ed19d21fa41668115039e1992050c00f010e00cc2b4809901c6024405080631f1201d2050c00f0ad20264048800f0066021c03a80c71b4a196c33081168133026404dc00f0055026600283950039003e002882d001d025e4168004811f0ebc717408d864e07ca014c725000a19e40b6878f011a1c62007cf49001e00a47e58e1c80fb185470e40679f96001420d90290f0a01ac101832124ee4a4c811933f099e2f749318195104e16046e3810280533874014816b001e00b400e81f302d6025a016c16b000a019c814841d09a605641a340299c3a412c016808f0052092403e8e4f064e2b9a047c02d000200a403ec1e500fa05ca016c01d001e019c0478145013243344e18d390be62d4c0168bc716a2322c5ed409980ce00146e78bd702da482425787911f6a16d2047c001001e019c00e800500fa05cc37c8dcf02da022e3c88fb508fd01f63d0811880d349dc002841b2456080c03392ab2079019e3c2800502da00ea008c1e10675003e8258011063e003a00bc0050836037c0b5801680234c1c04c801d001e0044124802d26aa2f1c2f981a316a1004604c800f00220c9ca058ae7223e1a843b18e4f1a3100463878099001e00740169355249a004459489e50ec617cc06788170cb63d2c9fb402d820e2f1a008c327001f412c9838e1d00ce001400e802d0836004424981e100d2270c69685f3023205240074069a72a19840fb4067803a00b470e805f800a0ebc20d80dd092600ec02f92771d16082401895050f1a1d740db8a3880bf001401d89f9010500b6008800117aa2674638805f272a19840fb85eb0059017e014902500520044749801100022f54014805f047e2f544cf899d17fe31c4471902b089a06442b88549111622a40338f7880bf26746388c830bd6236a014c08f003900468258011260d00962c7807c8023017c00e810f01360c84387800524e6267c65980110bd601a2008c70f000249cc4cf8cb3196e4f9c4ce8c7110ca0f1c2d4808b002205ac0148b1115ee40ac012401180021c3c008866d14620094588409b8642017c0008bd5133e21944ce8c71000a026ca3a816b0052463a04dcbd5133a31c43308d1f231d017e190805f003a023c968405f81420074190805f000a177c58483952049017e00e809b078e043c051807317aa2674638902b0bd62f544cf8cb727ce017a051cbd5133e32dc38793e7078e043c33685eb011e017e5688aed004b2f544ce8c71089a2ffc4d288b51b12267c659870f000a11f43fd87bb03da0d94261884f02c223a420282ab10d2017c12c87ed1eee142c01240a18642000204dc01d000a17ac4b38321011f023c0024099803a2f1c00283951c39022e5ea899d18e2267c4328adb1a3e413c617902b0cc217cc5fa407382d601ca033cf6700ce3c842238488805b00b45b340799be202e481c4073800a102c00b817d030d01a60348b60805b2d84175802c80d7065c002406996ca2bb44b3923c805b2d9446d90528053347c827865b0419008e10e828903a5006e32f8142802b1f040a681110eb20b2453284b324ed004e2888d30800b001401580051c3900469378af6801f1a845fe4005802600140498023001e1e140088015005a00140078093001a008c0098011002a1e146f8801d00361934147803f2862504a00dc00d0026008c0498005001e004400e8df1002a1e1481485b71c06034c09c803f10a24eaa00ac7850f8201cc3ac920303be37c400e8d050b6e014c1468e0480231e1400580210e3213440c188b300a2028401492952052149c8d8400b824e1f040398c270612480c005400f802601d4049808700ee008c0308095003e0244007856b07ca004402287050d4e1e7c686898311c6219403c8dc31d66422c034851b0a2e0a0413f8283036218ac09680c102cd0046011801300c20254007856b07ca024c00f8005010e01d42c78011001a480c044801d00b60052008c0230026)) (q (ReplayFast.packedGroup 6 0x21c2b487a7000a0004030801b08fa0c9c2b580071b32260c4e08075102e20643828024800b000c0158005002e01dc005801f0096003422c832d0e323c9426886410102062c392806d0aa201fa002c003003e012c0088089002e01dc00d800b03a2003471e89b51a7a02dc05e801d00ee16e42db805309a6015c230915f000a013c9f185c901a9004600b800d2406012a005c0030056005c025801f0022002c7d38e330e310046001801f009601d400b8077003618a4030856b002202f42ee8071240637c400e80770b7216dc02984d300ae11848af8005007e013c0dd956080cf01dc001801b0c52117c01a83a31ad60b9c0ee813b0f9208e432d80670ebd012e001804b00c6000c10540678a221d843cb405f85ea342a025c01f00ce000c0108003008a021c00d804b002e007438c84d114423e9c02f406780060084001801b002e01dc31480610ad6004405e825303c2001c4c188d7003e011404380750e0a054c0488067011200742dc85b700d2134c002809f009e4f8c10c8e3080d337c41dc85b902c601e4269935d03be4cac01f406788be48242688fbb221a16ec36787611f4e01446858175074213ba025c1a9012100461f8955e8007016c00e8bc7000600440008069002e069c03b8e1d00a6015c0f2810d023e044c38c864109a2093c510854f000900460018137002d000e00e805b0006004400b81a700ee039c314904b00962b6438e811f1ae22c9c3b0876517322f1c02fc12708b247ac4148f7d26b9012e001801101ce1c2c4ce8bff134a22d44cf8cb708fa043c00b81a700ee18a482580fb191a0fc42018d710ef6017c40985f3160a316c225844911e6217c0258acf043230041f6806706b900461938003002e069c03b86291c9e0232001c05b012e005c03d80770c52069c00080030bd6259c6e787f51ae2267c3b08cb707861c6405e80111f75025e00b807b000201dc31481a7011b17cc6e78b1d07e2323203dc017178e00d622f91f725b100a63b9917b136a34b435e89af120626dc6c4862921fa343468582d10069007e06380730006006c0198061010e1dcc00b807722f626d400f89b71b1234b44d7809d08fa01ec048802914621dac2d285a303ce161446180751a1a342c3d2830680f7000c007803300c2005c043808d001a0114399847d003600cc043807722f626d400f88132406022403a807b047e29540188c35016901ee8bd89b71b121dcc6858d0d05a2163c4dc894f135e240c4da8d3d1a5a18a418388c311922294477897b112e088c3df835900f6158413d84510bea182c34e812d0369023600d877300ee45ec4da801f135e240c4db89751b1234b404e85a927f6328c6ee81e7011a02440a98324811b01dc00d86290ee645ec4da8d2d136e36244d7890308fa1a7c9fd8ca31bba311469c855f0e6601d401ac58f035a12ec01a408b8b3a2492002c0050335021600283868107001468d4081800a345a02ec005015900ee0028120806f00148654023800a28f200dc005010100260028b9e80074c1c0028069002e01dc0018b9f0c5226845cd4003800a002401b8069002e069c00780050b5201dc01d87330dfa1fd44cf8cb3175a364467088e3196e1a7c011805d00362cbc674893f0dda000c0dc403b800a1bf43fa899f19662eb46c88ce1134a362443289310d3e4afc0908ba727f634642f981c08037001403b862b00ba1bf43fa899f196636444d3894f134a25a44988cb70d3e1ccc1938b1719fe020c49f86ed03ce169441f85d7123a006c01d8c2d02ae05740bd8f630d3900ee315805d02b6055434e902102f5008e002847d0dfa1fd44cf8cb3175a364467089a512d2362434f80770b5200ec3998023127e1694045858d0eea4fec042408b8dfa1fd44cf86ed0d3e24fc6598d9111c611240dc890903ce070c35f403b800a2eb437e8ce112d2362434f92bf181a4fec54c803b01e9008e0028b2f08fa32cc6c8869f0dfa01dc3998327162e33fc49f85a5004616343ba8085953204f446287ec80471a7c224844b107e23040f38022806f1bf403487f5133e32cc670801700ee00dc39981a700ee1bf43fa899f13622b2c34f8cb3010a001c4ce8bff134a25a4314808b22f64f24224844b11820c9c77b8b13107e079c10e8e3906b2074c16e828881171df431c8d70810b1dfc40082af0d79020e0d0833a80d34c1c00b807700d22f544cf89b122f6016a039c005001101ae0028ffa80d3031c0168017034e01dc3fa899f1362001c59586291c7a33741eb8761168240441a5848e80cf063c228406580ca1a5c3f34065889625fc72d88430ac61efa02fc7790c5e35c202dc00520a901663148d70805b00145d640298192249200fc40103de233a00cc005190d005e0028084801f3874015400580b2001404d80970032003c2b4802900aa007c330801703e100a67e5805e803f001404d8097001e15a4190856b00b2022474f89c31a7a3f2c01480db088e027c1c18c1f002601c200cc00501363f2c002809b012e006419081f68033003c04885690cc2020a009c031036d0016002882d0136003c014856900ca00643c2802d01321984038859d0026029a00cc065001e15a404d8029013e0164044800508fa007c048808701c6016c68f80190cc205aa032c06501320032009c073000a102c40881a50c4638144e080132709) (ReplayFast.packedGroup 5 0xa60018017008a002c01980030036015c34f80fb00ee18a406590fd0076018a005c0290006002a014c003008a00cc017823f002e006c02b80030d3e1dcc399807708fa45ec4da89b71a7236242af802900e9016600380f8801701d400581da80af000c043403b896e007601d801c8037000c00d40019fb60002029c1b70001012e26e8000808749dc000403d807a0002020c111000100fe9a8800080772f3c000403981be000201bc349000100d61a28000804f0d040004025875a0002001c0010642000a00ac3210001000e0028003002a009400292dd0005009670e801d178e000406e801700060dcc8778bcf0aa649dc20b8123095e124c0dd808f084e0994230849c8047000406e801f800200f400c812302de007a00ac17902ed000e001805a802700047d384190e4a01040a7400380063872008c0150001000e008800280130004047801c8007031c00b8077004a000401a803b00121f0400180310de2009c0cf89d3140e00da001c0c700121fd44cf8cb3002626c4471803b000600e43e08813005a49b43178631133a2ffc4d28d890e661b5411f8005007e04bc011856f11b20194581403f806a506a001c0030f8249b45c89499039a008a01ac03b00121f0400980c70fea267c4d8926d0c4600b44719203025e008c01f80351ef100fe04185b48077004c049403998de0342009cbc7000200240098e1d0002002408283ad018e1fd44cf89b1002e00e40fe401f800249dc0b2801f083202fa016c077002d008e3b090e90ffa1dcc3ac93dd04f20f2200cc06d02e2010a004c01d00e600fc00c8007000203741d7803f005a002400b8bd9133e32cc03590ef179e058c25b873f0aa600ec9ae8022807f387400085051c3a000400b804b182e267c4d8807700a60ebc01c803e8097000400b80771b9e1fd44cf89b1009601f4029c62924d9012e000807d0002373c3fa899f13620ecc00b8077007e00e470e403f9b9e1fd44cf89b128e200fc4cf89b10bba021201fd17b16a900e600080dd21de2f3c0b1862307ae4d7404140359ae215bc08540259d02016200fc00102ca03ba008c0070039002e00083ad04063f8406f8fa701ad001e2828000800b0c7c0004003866600060398003002e003400292030001000e0018021000a000400380770006002c03185970022019c02e4011800607fa005c0050002002c0038329241213440088035003900460288f428017000c00d800700ee0114002808700c200cc017869f0ee645ec09589af1306002c04580708017000c0308033010e01dc00d8045018a07b404f81e10ee600bc002800106e600d403a805f0071001e00180450006))) (q (q (ReplayFast.packedGroup 3 0x1f04041801c800f005400d8003000200640028041002602540448569000e44cc0054019802a000c2b58019006615a4002808900ae006c12d917a80330054005c0030ad20014007801b000602242b580070016025489791fd0cb604a408181650085002e0008025004600f400f804d003200e4021806f006e012418a803f0dd209da003c0570036000400187610ee60104019400180e6006c02b8003000202440d480448003000c01080030056000c02b80170052011400280890016027c10c80fb000e0154021838309a222cc03a80510d9602c402386cf00961d840f08027006e00d412a800119aa05d44c2805f0939) (ReplayFast.packedGroup 2 0x6c00181d08003005400680570002000c00d8007013e002404a8305000a005c2b592030112051c76e400980120032002c0010016005c3b0800500210026000800b002e001c0279203002600247d340138002002c00880168017001c018800d0002014c003c001000e01040098072800f000c0158001000e)) (q (ReplayFast.packedGroup 1 0xcc00280630c5a0f5c4da8d2d14d201d2002c0c70006001c0028009136a34b4019803b1d4d00260018057003600b48bd8032800f000408c40058002) (ReplayFast.packedGroup 0 0x3c001800100b201d2000c00100ae001c00d8003005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476860 : (runProg 6 (evenMask 217) (s2476860,get4 s2476860 0) p2476860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  intro h44 h48 h58 h59 h61 h100 h105 h112 h113 h120 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2476860 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z884,Z3927,Z884,Z884⟩,Z1499,Z2287⟩,⟨⟨(R u71 Z302 71),Z3417,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z3994,Z1019,Z1019⟩,Z1592,(R Z2429 u112 112)⟩,⟨⟨Z513,Z3619,Z513,Z513⟩,⟨Z1176,Z4063,Z1176,Z1176⟩,Z1800,Z2651⟩,⟨⟨(R u7 Z688 7),Z3826,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1382,Z4134,Z1382,Z1382⟩,(R u71 Z2004 71),Z2776⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 Z3245 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z919,Z3944,Z919,Z919⟩,Z1525,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3491,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z4012,Z1057,Z1057⟩,(R u1 Z1644 1),(R u57 Z2493 57)⟩,⟨⟨(R Z576 u108 108),Z3670,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 (R u89 Z1249 89) 121),Z4080,(R u121 (R u89 Z1249 89) 121),(R u121 (R u89 Z1249 89) 121)⟩,Z1879,Z2667⟩,⟨⟨(R u71 Z727 71),Z3860,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1406,Z4157,Z1406,Z1406⟩,(R u57 Z2080 57),Z2808⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3319,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z3960,Z952,Z952⟩,Z1544,Z2354⟩,⟨⟨Z427,Z3524,Z427,Z427⟩,⟨(R u70 Z1100 70),Z4029,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1705,(R Z2567 u58 58)⟩,⟨⟨Z618,Z3735,Z618,Z618⟩,⟨(R u89 Z1297 89),(R Z4098 u120 120),(R u89 Z1297 89),(R u89 Z1297 89)⟩,(R u6 Z1915 6),Z2716⟩,⟨⟨(R Z790 u112 112),Z3882,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1422,(R u44 Z2175 44),Z2843⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3357,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z984,Z3978,Z984,Z984⟩,Z1569,(R u48 Z2385 48)⟩,⟨⟨Z468,Z3589,Z468,Z468⟩,⟨(R u71 Z1142 71),Z4046,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1749,(R Z2618 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3780,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1348 u25 25) u59 59),Z4116,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u7 Z1967 7),Z2753⟩,⟨⟨Z845,Z3909,Z845,Z845⟩,(R Z1478 u125 125),(R u48 (R u44 Z2230 44) 48),Z2869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3184 u58 58) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z894,(R Z3931 u120 120),Z894,Z894⟩,Z1510,(R Z2299 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3441,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1028 u5 5),Z3998,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1611 u64 64),(R Z2433 u112 112)⟩,⟨⟨Z522,Z3635,Z522,Z522⟩,⟨Z1186,Z4067,Z1186,Z1186⟩,(R u44 Z1808 44),Z2655⟩,⟨⟨(R u7 Z697 7),Z3830,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1386,Z4138,Z1386,Z1386⟩,(R u48 Z2019 48),Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,Z3948,Z928,Z928⟩,Z1530,(R u48 Z2332 48)⟩,⟨⟨(R u1 Z377 1),Z3501,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1069 6),Z4016,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1653 1),(R u57 Z2502 57)⟩,⟨⟨Z580,Z3689,Z580,Z580⟩,⟨(R u121 (R u89 Z1257 89) 121),Z4085,(R u121 (R u89 Z1257 89) 121),(R u121 (R u89 Z1257 89) 121)⟩,Z1886,Z2688⟩,⟨⟨Z735,Z3864,Z735,Z735⟩,⟨Z1410,Z4161,Z1410,Z1410⟩,Z2117,Z2812⟩⟩,⟨⟨⟨Z162,Z3325,Z162,Z162⟩,⟨Z956,Z3966,Z956,Z956⟩,Z1549,Z2363⟩,⟨⟨Z440,Z3550,Z440,Z440⟩,⟨Z1110,Z4033,Z1110,Z1110⟩,Z1717,Z2586⟩,⟨⟨(R Z627 u69 69),Z3758,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u89 Z1303 89),(R Z4102 u100 100),(R u89 Z1303 89),(R u89 Z1303 89)⟩,(R u6 Z1925 6),(R Z2724 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3886,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1450 u25 25) u61 61),Z2214,Z2847⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3376,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z993,Z3982,Z993,Z993⟩,Z1575,(R u48 Z2392 48)⟩,⟨⟨Z474,Z3598,Z474,Z474⟩,⟨(R u71 Z1150 71),Z4050,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1763,Z2627⟩,⟨⟨(R u70 Z661 70),Z3789,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u89 Z1359 89),Z4120,(R u89 Z1359 89),(R u89 Z1359 89)⟩,(R u7 Z1974 7),Z2757⟩,⟨⟨Z856,Z3913,Z856,Z856⟩,Z1484,(R u48 (R u44 Z2234 44) 48),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3209 u122 122) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z900,Z3935,Z900,Z900⟩,Z1514,Z2304⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3452,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z4004,Z1039,Z1039⟩,(R u128 Z1620 128),(R u48 (R u44 Z2442 44) 48)⟩,⟨⟨Z528,Z3651,Z528,Z528⟩,⟨Z1191,Z4072,Z1191,Z1191⟩,Z1852,Z2659⟩,⟨⟨(R u7 Z704 7),Z3835,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1390,(R Z4149 u120 120),Z1390,Z1390⟩,Z2034,Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 Z3303 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z3952,Z937,Z937⟩,Z1534,Z2339⟩,⟨⟨(R u65 Z396 65),Z3509,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),(R Z4020 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1673 65),Z2511⟩,⟨⟨Z596,Z3706,Z596,Z596⟩,⟨(R u89 Z1263 89),Z4089,(R u89 Z1263 89),(R u89 Z1263 89)⟩,Z1895,(R (R Z2699 u100 100) u120 120)⟩,⟨⟨(R u48 Z755 48),Z3874,(R u48 Z755 48),(R u48 Z755 48)⟩,⟨Z1414,Z4165,Z1414,Z1414⟩,(R Z2142 u58 58),Z2817⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3333,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z973,Z3970,Z973,Z973⟩,Z1558,(R Z2376 u112 112)⟩,⟨⟨Z450,Z3568,Z450,Z450⟩,⟨(R u7 Z1120 7),Z4037,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1727,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z633,Z3763,Z633,Z633⟩,⟨Z1322,(R Z4107 u100 100),Z1322,Z1322⟩,(R u70 Z1941 70),Z2730⟩,⟨⟨(R u1 Z811 1),Z3900,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u89 Z1455 89),(R (R Z2221 u108 108) u123 123),(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3384,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z3986,Z1000,Z1000⟩,Z1581,Z2399⟩,⟨⟨Z490,Z3610,Z490,Z490⟩,⟨(R u71 Z1156 71),Z4054,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1783,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3803,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1373 u123 123),Z4125,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1979,Z2762⟩,⟨⟨Z866,Z3917,Z866,Z866⟩,Z1488,(R u44 Z2239 44),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,Z3939,Z907,Z907⟩,Z1519,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3477,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),(R Z4008 u120 120),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u128 Z1629 128),(R u48 Z2450 48)⟩,⟨⟨Z556,Z3661,Z556,Z556⟩,⟨(R Z1213 u120 120),Z4076,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1866,Z2663⟩,⟨⟨(R u71 Z720 71),Z3841,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1394,Z4153,Z1394,Z1394⟩,(R u57 Z2072 57),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 (R (R Z3315 u112 112) u120 120) 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z947,(R Z3956 u100 100),Z947,Z947⟩,Z1538,(R u48 Z2343 48)⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z3517,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,⟨(R u70 Z1091 70),Z4025,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1694,Z2551⟩,⟨⟨Z609,Z3726,Z609,Z609⟩,⟨(R (R Z1292 u25 25) u58 58),Z4093,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R Z1904 u69 69),Z2707⟩,⟨⟨Z771,Z3878,Z771,Z771⟩,Z1418,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2821⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3341,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z977,Z3974,Z977,Z977⟩,Z1564,(R Z2381 u112 112)⟩,⟨⟨Z459,Z3575,Z459,Z459⟩,⟨(R u7 Z1127 7),Z4042,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1743 u100 100),Z2607⟩,⟨⟨(R u6 Z642 6),Z3774,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z4111 u100 100),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1952,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z3905,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,(R u89 Z1465 89),(R u44 Z2226 44),Z2862⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3390,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z3990,Z1004,Z1004⟩,Z1585,Z2422⟩,⟨⟨Z504,Z3615,Z504,Z504⟩,⟨Z1168,(R Z4059 u120 120),Z1168,Z1168⟩,(R Z1794 u100 100),Z2647⟩,⟨⟨(R u70 Z677 70),Z3817,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1378,Z4129,Z1378,Z1378⟩,(R u71 Z1999 71),Z2767⟩,⟨⟨Z875,Z3921,Z875,Z875⟩,Z1493,(R u44 Z2247 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z886,Z3928,Z886,Z886⟩,Z1500,Z2289⟩,⟨⟨(R u71 Z303 71),Z3422,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z3995,Z1022,Z1022⟩,Z1595,(R Z2430 u112 112)⟩,⟨⟨Z516,Z3620,Z516,Z516⟩,⟨Z1178,Z4064,Z1178,Z1178⟩,(R u44 Z1801 44),Z2652⟩,⟨⟨(R u7 Z691 7),Z3827,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1383,Z4135,Z1383,Z1383⟩,Z2005,Z2778⟩⟩,⟨⟨⟨Z35,(R u128 Z3246 128),Z35,Z35⟩,⟨Z921,Z3945,Z921,Z921⟩,Z1526,Z2329⟩,⟨⟨Z368,Z3495,Z368,Z368⟩,⟨(R u6 Z1060 6),Z4013,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1647 1),(R u57 Z2496 57)⟩,⟨⟨(R Z577 u108 108),Z3672,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 (R u89 Z1251 89) 121),Z4081,(R u121 (R u89 Z1251 89) 121),(R u121 (R u89 Z1251 89) 121)⟩,Z1880,Z2675⟩,⟨⟨(R u71 Z729 71),Z3861,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1407,(R Z4158 u120 120),Z1407,Z1407⟩,(R u57 Z2081 57),Z2809⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3320,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z953,Z3961,Z953,Z953⟩,Z1545,Z2360⟩,⟨⟨Z431,Z3545,Z431,Z431⟩,⟨(R u70 Z1102 70),Z4030,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1707,Z2579⟩,⟨⟨Z619,Z3739,Z619,Z619⟩,⟨(R u89 Z1298 89),Z4099,(R u89 Z1298 89),(R u89 Z1298 89)⟩,(R u6 Z1921 6),Z2719⟩,⟨⟨(R Z791 u112 112),Z3883,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1423,(R u44 Z2179 44),Z2844⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3372,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z987,Z3979,Z987,Z987⟩,Z1570,(R u48 Z2386 48)⟩,⟨⟨Z469,Z3591,Z469,Z469⟩,⟨(R u71 Z1144 71),Z4047,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1752,(R Z2619 u59 59)⟩,⟨⟨(R u6 Z651 6),Z3784,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u89 Z1350 89),Z4117,(R u89 Z1350 89),(R u89 Z1350 89)⟩,(R u7 Z1968 7),Z2754⟩,⟨⟨Z847,Z3910,Z847,Z847⟩,Z1481,(R u44 Z2231 44),Z2878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3198 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,(R Z3932 u120 120),Z895,Z895⟩,Z1511,(R Z2300 u61 61)⟩,⟨⟨(R u71 Z311 71),Z3443,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z4001,Z1032,Z1032⟩,(R Z1612 u64 64),(R u48 (R u44 Z2436 44) 48)⟩,⟨⟨Z524,Z3641,Z524,Z524⟩,⟨Z1187,Z4068,Z1187,Z1187⟩,Z1812,Z2656⟩,⟨⟨(R u7 Z700 7),Z3831,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1387,Z4139,Z1387,Z1387⟩,Z2023,Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 Z3291 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z929,Z3949,Z929,Z929⟩,Z1531,(R u48 Z2333 48)⟩,⟨⟨(R u1 Z379 1),Z3505,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z4017,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1655 1),(R u57 Z2503 57)⟩,⟨⟨Z584,Z3696,Z584,Z584⟩,⟨(R u121 (R u89 Z1258 89) 121),(R Z4086 u120 120),(R u121 (R u89 Z1258 89) 121),(R u121 (R u89 Z1258 89) 121)⟩,Z1889,(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z739,Z3866,Z739,Z739⟩,⟨Z1411,(R Z4162 u120 120),Z1411,Z1411⟩,(R u44 Z2121 44),Z2813⟩⟩,⟨⟨⟨Z163,Z3327,Z163,Z163⟩,⟨Z962,Z3967,Z962,Z962⟩,Z1550,Z2365⟩,⟨⟨Z442,Z3563,Z442,Z442⟩,⟨(R u7 Z1113 7),Z4034,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1718,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3759,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1309,(R Z4103 u100 100),Z1309,Z1309⟩,Z1926,(R Z2725 u61 61)⟩,⟨⟨(R u1 Z802 1),Z3895,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1451 u25 25) u61 61),(R (R (R Z2217 u105 105) u108 108) u123 123),Z2849⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3378,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z996,Z3983,Z996,Z996⟩,Z1576,Z2394⟩,⟨⟨Z477,Z3602,Z477,Z477⟩,⟨(R u71 Z1152 71),(R Z4051 u100 100),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1768,Z2630⟩,⟨⟨(R u70 Z664 70),Z3791,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u89 Z1360 89),Z4121,(R u89 Z1360 89),(R u89 Z1360 89)⟩,(R u7 Z1976 7),Z2758⟩,⟨⟨Z858,Z3914,Z858,Z858⟩,Z1485,(R u48 (R u44 Z2235 44) 48),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3211,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z902,Z3936,Z902,Z902⟩,Z1516,Z2306⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3470,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z4005,Z1043,Z1043⟩,(R u128 Z1622 128),(R u48 Z2444 48)⟩,⟨⟨(R u44 Z531 44),Z3653,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1194,(R Z4073 u120 120),Z1194,Z1194⟩,Z1854,Z2660⟩,⟨⟨(R u7 Z706 7),Z3837,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1391,Z4150,Z1391,Z1391⟩,(R (R (R Z2062 u100 100) u112 112) u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 (R (R Z3311 u112 112) u120 120) 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z939,Z3953,Z939,Z939⟩,Z1535,(R u48 Z2340 48)⟩,⟨⟨(R u65 Z399 65),Z3510,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z4021,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1679 65),Z2541⟩,⟨⟨Z599,Z3710,Z599,Z599⟩,⟨Z1269,(R Z4090 u100 100),Z1269,Z1269⟩,(R Z1900 u69 69),Z2700⟩,⟨⟨(R u48 Z758 48),Z3875,(R u48 Z758 48),(R u48 Z758 48)⟩,⟨Z1415,Z4166,Z1415,Z1415⟩,Z2161,Z2818⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3335,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z974,(R Z3971 u120 120),Z974,Z974⟩,Z1560,(R Z2377 u112 112)⟩,⟨⟨Z451,Z3570,Z451,Z451⟩,⟨(R u7 Z1122 7),Z4038,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1736,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z635 6),Z3764,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1327,(R Z4108 u100 100),Z1327,Z1327⟩,(R u70 Z1949 70),Z2736⟩,⟨⟨(R Z814 u25 25),Z3902,(R Z814 u25 25),(R Z814 u25 25)⟩,(R u89 Z1459 89),(R (R Z2222 u105 105) u123 123),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3385,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z3987,Z1001,Z1001⟩,Z1582,Z2419⟩,⟨⟨Z493,Z3611,Z493,Z493⟩,⟨Z1158,Z4056,Z1158,Z1158⟩,Z1784,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3805,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1375,Z4126,Z1375,Z1375⟩,(R u71 Z1991 71),Z2764⟩,⟨⟨Z868,Z3918,Z868,Z868⟩,Z1490,(R u48 (R u44 Z2240 44) 48),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,Z3940,Z911,Z911⟩,Z1520,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3479,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z4009,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u128 Z1633 128),(R u48 (R u44 Z2453 44) 48)⟩,⟨⟨Z558,Z3663,Z558,Z558⟩,⟨(R Z1214 u120 120),Z4077,(R Z1214 u120 120),(R Z1214 u120 120)⟩,Z1869,Z2664⟩,⟨⟨(R u71 Z721 71),Z3854,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1398,(R Z4154 u120 120),Z1398,Z1398⟩,(R u57 Z2074 57),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 (R (R Z3316 u112 112) u120 120) 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z948,Z3957,Z948,Z948⟩,Z1539,(R u48 Z2345 48)⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3519,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,⟨(R u70 Z1093 70),Z4026,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1696,(R Z2562 u58 58)⟩,⟨⟨Z610,Z3729,Z610,Z610⟩,⟨(R (R Z1293 u25 25) u58 58),Z4095,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1905,Z2710⟩,⟨⟨Z777,Z3879,Z777,Z777⟩,Z1419,(R (R Z2168 u105 105) u122 122),Z2823⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3351,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z978,Z3975,Z978,Z978⟩,Z1565,Z2382⟩,⟨⟨Z460,Z3577,Z460,Z460⟩,⟨(R u7 Z1129 7),Z4043,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1744,Z2610⟩,⟨⟨(R u6 Z644 6),Z3775,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4112 u100 100),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1958,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z830 65),Z3906,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u89 Z1466 89),(R u44 Z2227 44),Z2863⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3412,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1008,(R Z3991 u100 100),Z1008,Z1008⟩,Z1586,Z2424⟩,⟨⟨Z506,Z3616,Z506,Z506⟩,⟨Z1170,Z4060,Z1170,Z1170⟩,(R Z1795 u100 100),Z2648⟩,⟨⟨(R u70 Z679 70),Z3818,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1379,Z4130,Z1379,Z1379⟩,(R u71 Z2000 71),Z2768⟩,⟨⟨Z878,Z3922,Z878,Z878⟩,Z1494,Z2276,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3182 u61 61) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z889,Z3929,Z889,Z889⟩,Z1505,Z2294⟩,⟨⟨(R u71 Z308 71),Z3424,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z3996,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1609 u64 64),(R Z2431 u112 112)⟩,⟨⟨Z519,Z3632,Z519,Z519⟩,⟨Z1181,(R Z4065 u100 100),Z1181,Z1181⟩,Z1803,Z2653⟩,⟨⟨(R u7 Z694 7),Z3828,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1384,(R Z4136 u120 120),Z1384,Z1384⟩,(R u48 Z2013 48),Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u128 Z3247 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z924,Z3946,Z924,Z924⟩,Z1528,(R u48 Z2330 48)⟩,⟨⟨(R u1 Z370 1),Z3498,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z4014,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1649 1),(R u57 Z2497 57)⟩,⟨⟨(R Z578 u108 108),Z3675,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 (R u89 Z1252 89) 121),Z4083,(R u121 (R u89 Z1252 89) 121),(R u121 (R u89 Z1252 89) 121)⟩,Z1883,Z2677⟩,⟨⟨(R u71 Z730 71),Z3862,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1408,Z4159,Z1408,Z1408⟩,(R u57 Z2083 57),Z2810⟩⟩,⟨⟨⟨Z141,Z3321,Z141,Z141⟩,⟨Z954,Z3962,Z954,Z954⟩,Z1546,Z2361⟩,⟨⟨Z433,Z3546,Z433,Z433⟩,⟨(R u70 Z1103 70),Z4031,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1715,Z2580⟩,⟨⟨Z622,Z3749,Z622,Z622⟩,⟨(R u89 Z1300 89),Z4100,(R u89 Z1300 89),(R u89 Z1300 89)⟩,(R u6 Z1923 6),(R Z2721 u61 61)⟩,⟨⟨Z792,Z3884,Z792,Z792⟩,Z1424,Z2181,Z2845⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3373,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z989,Z3980,Z989,Z989⟩,Z1572,(R u48 Z2388 48)⟩,⟨⟨Z471,Z3593,Z471,Z471⟩,⟨(R u71 Z1146 71),Z4048,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1754,(R Z2620 u59 59)⟩,⟨⟨(R u6 Z653 6),Z3786,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u89 Z1351 89),Z4118,(R u89 Z1351 89),(R u89 Z1351 89)⟩,(R u7 Z1971 7),Z2755⟩,⟨⟨Z852,Z3911,Z852,Z852⟩,Z1482,(R u44 Z2232 44),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3199 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z896,Z3933,Z896,Z896⟩,Z1512,(R Z2301 u61 61)⟩,⟨⟨(R u71 Z312 71),Z3445,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z4002,Z1034,Z1034⟩,(R Z1613 u64 64),(R u48 Z2437 48)⟩,⟨⟨Z526,Z3644,Z526,Z526⟩,⟨Z1189,Z4070,Z1189,Z1189⟩,(R u44 Z1819 44),Z2657⟩,⟨⟨(R u7 Z701 7),Z3832,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1388,Z4147,Z1388,Z1388⟩,(R u48 Z2025 48),Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 Z3294 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z931,Z3950,Z931,Z931⟩,Z1532,Z2335⟩,⟨⟨(R u1 Z383 1),Z3506,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),Z4018,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1659 1),(R u57 Z2505 57)⟩,⟨⟨Z590,Z3701,Z590,Z590⟩,⟨(R u121 (R u89 Z1260 89) 121),Z4087,(R u121 (R u89 Z1260 89) 121),(R u121 (R u89 Z1260 89) 121)⟩,Z1890,(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R u48 Z749 48),Z3868,(R u48 Z749 48),(R u48 Z749 48)⟩,⟨Z1412,(R Z4163 u120 120),Z1412,Z1412⟩,Z2124,Z2814⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3328,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z966,Z3968,Z966,Z966⟩,Z1552,Z2372⟩,⟨⟨Z443,Z3564,Z443,Z443⟩,⟨(R u7 Z1116 7),Z4035,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1724,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z631 u69 69),Z3761,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1312,(R Z4104 u100 100),Z1312,Z1312⟩,(R u70 Z1938 70),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z804 1),Z3896,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1453 u25 25) u61 61),(R (R (R Z2219 u105 105) u108 108) u123 123),Z2850⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3380,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z3984,Z998,Z998⟩,Z1578,Z2396⟩,⟨⟨Z480,Z3603,Z480,Z480⟩,⟨(R u71 Z1153 71),Z4052,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1769,Z2639⟩,⟨⟨(R u70 Z667 70),Z3792,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u89 Z1362 89),Z4122,(R u89 Z1362 89),(R u89 Z1362 89)⟩,(R u7 Z1977 7),Z2760⟩,⟨⟨Z860,(R Z3915 u100 100),Z860,Z860⟩,Z1486,(R u48 (R u44 Z2236 44) 48),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3231,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z903,Z3937,Z903,Z903⟩,Z1517,Z2311⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3472,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z4006,Z1045,Z1045⟩,(R u128 Z1623 128),(R u48 (R u44 Z2446 44) 48)⟩,⟨⟨(R u44 Z543 44),Z3654,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1200,Z4074,Z1200,Z1200⟩,Z1858,Z2661⟩,⟨⟨(R u71 Z714 71),Z3839,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1392,Z4151,Z1392,Z1392⟩,(R (R (R Z2063 u100 100) u112 112) u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 (R Z3313 u112 112) 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,Z3954,Z942,Z942⟩,Z1536,(R u48 Z2341 48)⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3512,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,⟨(R u70 Z1086 70),Z4022,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1687 u105 105) u113 113),Z2542⟩,⟨⟨(R Z601 u5 5),Z3719,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1280,Z4091,Z1280,Z1280⟩,(R Z1901 u69 69),Z2704⟩,⟨⟨Z760,Z3876,Z760,Z760⟩,⟨Z1416,Z4167,Z1416,Z1416⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2819⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3337,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z975,(R Z3972 u120 120),Z975,Z975⟩,Z1562,(R Z2378 u112 112)⟩,⟨⟨Z454,Z3572,Z454,Z454⟩,⟨(R u7 Z1124 7),Z4039,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1741 u100 100),Z2594⟩,⟨⟨(R u6 Z638 6),Z3769,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1339,(R (R Z4109 u100 100) u120 120),Z1339,Z1339⟩,(R u70 Z1950 70),Z2742⟩,⟨⟨(R u65 Z821 65),Z3903,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u89 Z1460 89),(R u48 (R u44 Z2224 44) 48),(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3386,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z3988,Z1002,Z1002⟩,Z1583,Z2420⟩,⟨⟨Z496,Z3613,Z496,Z496⟩,⟨Z1163,Z4057,Z1163,Z1163⟩,Z1786,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3806,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1376,Z4127,Z1376,Z1376⟩,(R u71 Z1993 71),Z2765⟩,⟨⟨Z870,Z3919,Z870,Z870⟩,Z1491,(R u48 (R u44 Z2241 44) 48),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3235 u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z913,Z3942,Z913,Z913⟩,Z1522,(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3488,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1055 u69 69),Z4010,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1634,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z574,Z3665,Z574,Z574⟩,⟨(R Z1215 u120 120),(R Z4078 u100 100),(R Z1215 u120 120),(R Z1215 u120 120)⟩,(R Z1874 u5 5),Z2665⟩,⟨⟨(R u71 Z723 71),Z3858,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1400,Z4155,Z1400,Z1400⟩,(R u57 Z2076 57),Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3317,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z950,Z3958,Z950,Z950⟩,Z1540,Z2346⟩,⟨⟨Z421,Z3521,Z421,Z421⟩,⟨(R u70 Z1095 70),Z4027,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1699,(R Z2563 u58 58)⟩,⟨⟨Z613,Z3732,Z613,Z613⟩,⟨(R (R Z1294 u25 25) u58 58),Z4096,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u6 Z1912 6),Z2712⟩,⟨⟨(R Z787 u112 112),Z3880,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1420,(R (R Z2169 u108 108) u122 122),Z2824⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3352,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z979,Z3976,Z979,Z979⟩,Z1566,(R u48 Z2383 48)⟩,⟨⟨Z463,Z3579,Z463,Z463⟩,⟨(R u7 Z1130 7),(R Z4044 u120 120),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1745 u100 100),(R Z2615 u59 59)⟩,⟨⟨(R u6 Z647 6),Z3776,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1346 u25 25) u59 59),Z4113,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u7 Z1962 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z3907,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,Z1468,(R u48 (R u44 Z2228 44) 48),Z2865⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3413,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1009,(R Z3992 u100 100),Z1009,Z1009⟩,Z1587,Z2425⟩,⟨⟨Z507,Z3617,Z507,Z507⟩,⟨Z1172,Z4061,Z1172,Z1172⟩,(R Z1796 u100 100),Z2649⟩,⟨⟨Z682,Z3823,Z682,Z682⟩,⟨Z1380,Z4131,Z1380,Z1380⟩,(R u71 Z2002 71),Z2770⟩,⟨⟨Z880,Z3925,Z880,Z880⟩,Z1496,Z2278,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3183 u58 58) u61 61),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z892,Z3930,Z892,Z892⟩,Z1509,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z309 71),Z3425,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z3997,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1610 u64 64),(R Z2432 u112 112)⟩,⟨⟨Z521,Z3633,Z521,Z521⟩,⟨Z1184,Z4066,Z1184,Z1184⟩,(R u44 Z1804 44),Z2654⟩,⟨⟨(R u7 Z695 7),Z3829,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1385,Z4137,Z1385,Z1385⟩,Z2017,Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3257,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,Z3947,Z925,Z925⟩,Z1529,(R u48 Z2331 48)⟩,⟨⟨(R u1 Z373 1),Z3500,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z4015,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1650 1),(R u57 Z2499 57)⟩,⟨⟨(R Z579 u108 108),Z3686,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 (R u89 Z1255 89) 121),Z4084,(R u121 (R u89 Z1255 89) 121),(R u121 (R u89 Z1255 89) 121)⟩,Z1884,Z2682⟩,⟨⟨(R u71 Z732 71),Z3863,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1409,Z4160,Z1409,Z1409⟩,Z2086,Z2811⟩⟩,⟨⟨⟨Z161,Z3323,Z161,Z161⟩,⟨Z955,Z3965,Z955,Z955⟩,Z1547,Z2362⟩,⟨⟨Z437,Z3547,Z437,Z437⟩,⟨Z1105,Z4032,Z1105,Z1105⟩,Z1716,Z2583⟩,⟨⟨Z625,Z3756,Z625,Z625⟩,⟨(R u89 Z1301 89),Z4101,(R u89 Z1301 89),(R u89 Z1301 89)⟩,(R u6 Z1924 6),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3885,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1428,(R Z2196 u59 59),Z2846⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3375,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z990,Z3981,Z990,Z990⟩,Z1573,(R u48 Z2390 48)⟩,⟨⟨Z472,Z3596,Z472,Z472⟩,⟨(R u71 Z1148 71),Z4049,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1760,Z2626⟩,⟨⟨Z656,Z3787,Z656,Z656⟩,⟨Z1356,(R Z4119 u120 120),Z1356,Z1356⟩,(R u7 Z1973 7),Z2756⟩,⟨⟨Z854,Z3912,Z854,Z854⟩,Z1483,(R u44 Z2233 44),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3200 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z3934,Z898,Z898⟩,Z1513,(R Z2302 u61 61)⟩,⟨⟨(R u71 Z313 71),Z3446,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z4003,Z1037,Z1037⟩,(R u128 Z1617 128),(R u48 (R u44 Z2440 44) 48)⟩,⟨⟨Z527,Z3645,Z527,Z527⟩,⟨Z1190,Z4071,Z1190,Z1190⟩,Z1822,Z2658⟩,⟨⟨(R u7 Z703 7),Z3833,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1389,Z4148,Z1389,Z1389⟩,(R u48 Z2028 48),Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 Z3297 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z933,Z3951,Z933,Z933⟩,Z1533,Z2337⟩,⟨⟨(R u1 Z386 1),Z3508,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),Z4019,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1670 65),(R u57 Z2506 57)⟩,⟨⟨Z592,Z3703,Z592,Z592⟩,⟨(R u121 (R u89 Z1261 89) 121),Z4088,(R u121 (R u89 Z1261 89) 121),(R u121 (R u89 Z1261 89) 121)⟩,Z1892,(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z751,Z3873,Z751,Z751⟩,⟨Z1413,(R Z4164 u120 120),Z1413,Z1413⟩,(R u44 Z2128 44),Z2815⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3331,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z972,Z3969,Z972,Z972⟩,Z1553,Z2374⟩,⟨⟨Z448,Z3566,Z448,Z448⟩,⟨(R u7 Z1118 7),(R Z4036 u100 100),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1725,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z632 u69 69),Z3762,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1321 u122 122),(R Z4106 u100 100),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1940 70),Z2729⟩,⟨⟨(R u1 Z808 1),Z3897,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1454 u25 25) u61 61),(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3382,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z3985,Z999,Z999⟩,Z1579,Z2398⟩,⟨⟨Z484,Z3606,Z484,Z484⟩,⟨(R u71 Z1155 71),Z4053,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1770,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3801,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1365,Z4123,Z1365,Z1365⟩,(R u7 Z1978 7),Z2761⟩,⟨⟨Z863,(R Z3916 u100 100),Z863,Z863⟩,Z1487,(R u44 Z2237 44),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z3938,Z905,Z905⟩,Z1518,Z2317⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3473,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,(R Z4007 u120 120),Z1048,Z1048⟩,(R u128 Z1626 128),(R u48 (R u44 Z2448 44) 48)⟩,⟨⟨Z554,Z3658,Z554,Z554⟩,⟨(R Z1212 u120 120),Z4075,(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1860,Z2662⟩,⟨⟨(R u71 Z717 71),Z3840,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1393,Z4152,Z1393,Z1393⟩,(R u57 Z2070 57),(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 (R (R Z3314 u112 112) u120 120) 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z945,(R Z3955 u100 100),Z945,Z945⟩,Z1537,(R u48 Z2342 48)⟩,⟨⟨(R u65 Z405 65),Z3515,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4023,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1693,Z2548⟩,⟨⟨(R Z602 u5 5),Z3725,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1291 u25 25) u58 58),Z4092,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R Z1902 u69 69),Z2706⟩,⟨⟨Z768,Z3877,Z768,Z768⟩,Z1417,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2820⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3339,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z976,Z3973,Z976,Z976⟩,Z1563,(R Z2379 u112 112)⟩,⟨⟨Z457,Z3574,Z457,Z457⟩,⟨(R u7 Z1126 7),Z4041,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1742 u100 100),Z2598⟩,⟨⟨(R u6 Z641 6),Z3773,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1343 u25 25),(R Z4110 u100 100),(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u70 Z1951 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3904,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1462,(R u44 Z2225 44),(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3388,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1003,Z3989,Z1003,Z1003⟩,Z1584,Z2421⟩,⟨⟨Z498,Z3614,Z498,Z498⟩,⟨Z1167,Z4058,Z1167,Z1167⟩,Z1789,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z676 70),Z3816,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1377,(R Z4128 u120 120),Z1377,Z1377⟩,(R u71 Z1997 71),Z2766⟩,⟨⟨Z873,Z3920,Z873,Z873⟩,Z1492,(R u48 (R u44 Z2242 44) 48),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3236 u59 59) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z916,Z3943,Z916,Z916⟩,Z1523,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3489,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1056 u69 69),Z4011,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1640,(R u57 Z2490 57)⟩,⟨⟨(R Z575 u108 108),Z3668,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 (R u89 Z1246 89) 121),Z4079,(R u121 (R u89 Z1246 89) 121),(R u121 (R u89 Z1246 89) 121)⟩,(R Z1875 u5 5),Z2666⟩,⟨⟨(R u71 Z726 71),Z3859,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1405,Z4156,Z1405,Z1405⟩,(R u57 Z2078 57),Z2807⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3318,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,Z3959,Z951,Z951⟩,Z1541,Z2348⟩,⟨⟨Z424,Z3522,Z424,Z424⟩,⟨(R u70 Z1099 70),(R Z4028 u120 120),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1701,(R Z2565 u58 58)⟩,⟨⟨Z616,Z3733,Z616,Z616⟩,⟨(R Z1295 u58 58),Z4097,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1914 6),Z2713⟩,⟨⟨(R Z789 u112 112),Z3881,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1421,Z2170,Z2832⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3353,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,Z3977,Z981,Z981⟩,Z1567,(R u48 Z2384 48)⟩,⟨⟨Z466,Z3581,Z466,Z466⟩,⟨(R u71 Z1139 71),Z4045,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1746,(R Z2616 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3778,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1347 u59 59),Z4114,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1965 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z3908,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,(R u89 Z1471 89),(R u48 (R u44 Z2229 44) 48),Z2866⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3415,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1013,Z3993,Z1013,Z1013⟩,Z1588,Z2427⟩,⟨⟨Z510,Z3618,Z510,Z510⟩,⟨Z1174,Z4062,Z1174,Z1174⟩,(R Z1797 u100 100),Z2650⟩,⟨⟨Z686,Z3824,Z686,Z686⟩,⟨Z1381,Z4133,Z1381,Z1381⟩,(R u71 Z2003 71),Z2771⟩,⟨⟨Z882,Z3926,Z882,Z882⟩,Z1497,Z2283,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476860 ok2476860)
