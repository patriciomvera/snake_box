import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2470922 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277077) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 15435874344) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1613893) (lf 130307766132933)) (node (node (lf 1695879) (lf 3178833) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 131956428636256) (lf 16040468655) (lf 16040468655)) (lf 15906480325) (lf 13429734148748914294828)) (node (node (lf 101715094462613) (lf 3391869) (lf 101715094462613) (lf 101715094462613)) (lf 1515577) (lf 12617996332616565440534) (lf 9445818464107210014928)) (node (node (lf 14966579351) (lf 1106006) (lf 14966579351) (lf 14966579351)) (lf 12685058221) (lf 53332690034719) (lf 140204310388927))) (node (node (node (lf 1597603) (lf 3424553) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678565896) (lf 139650057355316) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15503777987) (lf 135805726957799)) (node (node (lf 3422724115) (lf 3440987) (lf 3422724115) (lf 3422724115)) (node (lf 1080961229026328720) (lf 138555109113976) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14966972619) (lf 139104127590605)) (node (node (lf 120407194837147) (lf 1089553) (lf 120407194837147) (lf 120407194837147)) (lf 12416639129) (lf 51133398278171) (lf 1859795)) (node (node (lf 2617548835) (lf 10200743953) (lf 2617548835) (lf 2617548835)) (lf 11732412989545260630046) (lf 140202833862815) (lf 17249067249))) (node (node (node (lf 1122439) (lf 3424565) (lf 1122439) (lf 1122439)) (node (lf 3020251173) (lf 125356808634426) (lf 3020251173) (lf 3020251173)) (lf 50033081294923) (lf 66528037642281)) (node (node (lf 29138736029715) (lf 3457381) (lf 29138736029715) (lf 29138736029715)) (lf 12282388627) (lf 132506252353741) (lf 132507192058063)) (node (node (lf 4093878293) (lf 14630469637) (lf 4093878293) (lf 4093878293)) (lf 105016045559979) (lf 990912328639266970) (lf 1153058410315186360)) (node (node (lf 1351717) (lf 15033573472) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 123709890896033) (lf 3219847))) (node (node (node (lf 1679517) (lf 3211583) (lf 1679517) (lf 1679517)) (node (lf 15906349229) (lf 15033172054) (lf 15906349229) (lf 15906349229)) (lf 6241755211) (lf 16040878283)) (node (node (lf 1237015) (lf 3359091) (lf 1237015) (lf 1237015)) (lf 828761849185206420) (lf 5704933445) (lf 62129856913489)) (node (node (lf 4228128799) (lf 139271) (lf 4228128799) (lf 4228128799)) (lf 68723570860085) (lf 105180088500219139439820828) (lf 141304224522429)) (node (node (lf 1026919682161262724) (lf 119856968712216) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1153025970829394080) (lf 15369789635) (lf 3195149)))) (node (node (node (node (lf 286739) (lf 3195163) (lf 286739) (lf 286739)) (node (lf 31338833174565) (lf 17046683688) (lf 31338833174565) (lf 31338833174565)) (lf 11953868503918561476612) (lf 1062977070778040516)) (node (node (lf 927837191354318982) (lf 3424597) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226791) (lf 126459138850916) (lf 12819226791) (lf 12819226791)) (lf 5436465223) (lf 16175177933)) (node (node (lf 828750302635278472) (lf 3506557) (lf 828750302635278472) (lf 828750302635278472)) (lf 31339772715033) (lf 8120967255) (lf 9445818464106941382832)) (node (node (lf 10625473221738958618640) (lf 15301640199) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 16980091037) (lf 52232909938767) (lf 1153061708850118846))) (node (node (node (lf 172037) (lf 3195179) (lf 172037) (lf 172037)) (node (lf 1342097980676988962) (lf 119858981978166) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 14027382981) (lf 9076843046387410583718)) (node (node (lf 5570256915) (lf 3211615) (lf 5570256915) (lf 5570256915)) (lf 3557187603) (lf 16040845519) (lf 69826572574823)) (node (node (lf 102815008776339) (lf 327685) (lf 102815008776339) (lf 102815008776339)) (lf 16711622837) (lf 104576584825607806998102042) (lf 17114800375)) (node (node (lf 2886000675) (lf 12080021521) (lf 2886000675) (lf 2886000675)) (lf 12819325103) (lf 1008928926708908190) (lf 17249050873))) (node (node (node (lf 9739988966106397196292) (lf 3408183) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4094009381) (lf 138550948364346) (lf 4094009381) (lf 4094009381)) (lf 113813212455107) (lf 136905372803303)) (node (node (lf 29139004497941) (lf 3424615) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 5839167571) (lf 17114718439)) (node (node (lf 10805813403) (lf 15301640197) (lf 10805813403) (lf 10805813403)) (lf 105015911276715) (lf 68725987057755) (lf 8523849851)) (node (node (lf 29140078370853) (lf 16107044881) (lf 29140078370853) (lf 29140078370853)) (lf 12819308705) (lf 9445746397716005126304) (lf 3293443))) (node (node (node (lf 385041) (lf 3547567) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 16643981398) (lf 4228259887) (lf 4228259887)) (lf 7315529805) (lf 130857723248810)) (node (node (lf 47832447049751) (lf 3506547) (lf 47832447049751) (lf 47832447049751)) (lf 34638441930775) (lf 6241820741) (lf 13577312605488510992432)) (node (node (lf 6375596059) (lf 10201653272) (lf 6375596059) (lf 6375596059)) (lf 68723570810909) (lf 139103053766861) (lf 140754468700348)) (node (node (lf 56627600613411) (lf 131951596797976) (lf 56627600613411) (lf 56627600613411)) (lf 4765294659) (lf 15504007331) (lf 3326221)))) (node (node (node (node (lf 1204357) (lf 3178785) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 12080300084) (lf 57727649128485) (lf 57727649128485)) (lf 15369609413) (lf 1062977070777794724)) (node (node (lf 663569) (lf 3424599) (lf 663569) (lf 663569)) (node (lf 1450033) (lf 139653278580836) (lf 1450033) (lf 1450033)) (lf 6375989319) (lf 15906676909)) (node (node (lf 50031738724379) (lf 3408255) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119913) (lf 6510256153) (lf 1007667)) (node (node (lf 123705863954585) (lf 16107044871) (lf 123705863954585) (lf 123705863954585)) (lf 1564735) (lf 69825364451359) (lf 141304359002361))) (node (node (node (lf 1220741) (lf 3457327) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 131953610063926) (lf 11611234467) (lf 11611234467)) (lf 15638077577) (lf 66527500755045)) (node (node (lf 12013707411) (lf 3490145) (lf 12013707411) (lf 12013707411)) (lf 3959840787) (lf 62128917192781) (lf 69826572574767)) (node (node (lf 837756402579759250) (lf 12214255621) (lf 837756402579759250) (lf 837756402579759250)) (lf 1531963) (lf 121510733439179) (lf 17114783927)) (node (node (lf 11476967587) (lf 12482723857) (lf 11476967587) (lf 11476967587)) (lf 12819292319) (lf 1843297) (lf 141303956250849))) (node (node (node (lf 630801) (lf 3277113) (lf 630801) (lf 630801)) (node (lf 11611234469) (lf 15033172052) (lf 11611234469) (lf 11611234469)) (lf 120410416439491) (lf 16175145189)) (node (node (lf 86321931657363) (lf 3178861) (lf 86321931657363) (lf 86321931657363)) (lf 11363464596172608782372) (lf 6107619411) (lf 17114718383)) (node (node (lf 10805813397) (lf 16107044869) (lf 10805813397) (lf 10805813397)) (lf 855787295844221098) (lf 68725718605853) (lf 8523833403)) (node (node (lf 88255274378863047984037892) (lf 16912449553) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17248526521) (lf 6913040483) (lf 3449251))) (node (node (node (lf 385055) (lf 3342661) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 125358956118106) (lf 7449468971) (lf 7449468971)) (lf 14027432139) (lf 1941613)) (node (node (lf 100615582834835) (lf 3408249) (lf 100615582834835) (lf 100615582834835)) (lf 11437260579116744491030) (lf 5839151127) (lf 13577312604388730732592)) (node (node (lf 10805829787) (lf 12080701492) (lf 10805829787) (lf 10805829787)) (lf 12685107373) (lf 1135030266232520908) (lf 1720444884832075870)) (node (node (lf 56628540137507) (lf 12080021544) (lf 56628540137507) (lf 56628540137507)) (lf 6644359235) (lf 59930162520101) (lf 3260687)))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582308) (lf 126455917625396) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630687948871) (lf 13208364209916567371814)) (node (node (lf 1712273) (lf 3277145) (lf 1712273) (lf 1712273)) (node (lf 11216124826914795126800) (lf 139653412798566) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14027448523) (lf 132507057823949)) (node (node (lf 50031738707987) (lf 3539327) (lf 50031738707987) (lf 50031738707987)) (lf 11511308765289750265880) (lf 1549304248956272664) (lf 1666398938913718322)) (node (node (lf 15100813469) (lf 16912449543) (lf 15100813469) (lf 15100813469)) (lf 69823216705583) (lf 123710025195727) (lf 141304358969585))) (node (node (node (lf 73735) (lf 3309873) (lf 73735) (lf 73735)) (node (lf 12550791339) (lf 12482936890) (lf 12550791339) (lf 12550791339)) (lf 127556637982856) (lf 66527500754985)) (node (node (lf 12013756563) (lf 3309923) (lf 12013756563) (lf 12013756563)) (lf 12148170915) (lf 15101206735) (lf 17114734831)) (node (node (lf 1946378261) (lf 688133) (lf 1946378261) (lf 1946378261)) (lf 94905178124558541550665770) (lf 120410684874907) (lf 206716307046456)) (node (node (lf 12013854883) (lf 704529) (lf 12013854883) (lf 12013854883)) (lf 105015911309487) (lf 141302345490653) (lf 9482770506747171700960))) (node (node (node (lf 9887797121271134814212) (lf 3522875) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12685025453) (lf 16643981396) (lf 12685025453) (lf 12685025453)) (lf 981897982156300482) (lf 16040960203)) (node (node (lf 6641530511650192507012) (lf 3408241) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363464596172608667668) (lf 6107586579) (lf 1974385)) (node (node (lf 14832345237) (lf 16912449541) (lf 14832345237) (lf 14832345237)) (lf 855786745484361882) (lf 68725987057741) (lf 1711436586065690684)) (node (node (lf 125906229436579) (lf 100065759117336) (lf 125906229436579) (lf 125906229436579)) (lf 17248493729) (lf 6913024035) (lf 3178761))) (node (node (node (lf 1302673) (lf 3162443) (lf 1302673) (lf 1302673)) (node (lf 91277957943850287122169894) (lf 138553095848026) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14027432133) (lf 68727060930637)) (node (node (lf 819742003801809030) (lf 3539321) (lf 819742003801809030) (lf 819742003801809030)) (lf 9076653869361651925142) (lf 52232641470535) (lf 132507192074417)) (node (node (lf 10671579287) (lf 12483354682) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 1135030266232406172) (lf 141304358953199)) (node (node (lf 127005338427555) (lf 704552) (lf 127005338427555) (lf 127005338427555)) (lf 15235326147) (lf 13134550210374361710628) (lf 3490067))))) (node (node (node (node (node (lf 155655) (lf 3211543) (lf 155655) (lf 155655)) (node (lf 1035927981061849222) (lf 16107044904) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 55530505150531) (lf 130307766132901)) (node (node (lf 1433759) (lf 3211601) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 136354475212896) (lf 11745452199) (lf 11745452199)) (lf 15906611405) (lf 13429788193594314162220)) (node (node (lf 101715094462601) (lf 3416479) (lf 101715094462601) (lf 101715094462601)) (lf 31339772813353) (lf 6510272597) (lf 9445818464107210014896)) (node (node (lf 14966841503) (lf 14630469639) (lf 14966841503) (lf 14966841503)) (lf 12685058205) (lf 69825498701911) (lf 140204310257855))) (node (node (node (lf 873787397950718084) (lf 3457321) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1400875) (lf 102266795671606) (lf 1400875) (lf 1400875)) (lf 15503843527) (lf 9076870068535266394310)) (node (node (lf 5570207763) (lf 3490139) (lf 5570207763) (lf 5570207763)) (node (lf 3691421747) (lf 139654620758136) (lf 3691421747) (lf 3691421747)) (lf 16040714443) (lf 139104127590573)) (node (node (lf 102814874558611) (lf 1187973) (lf 102814874558611) (lf 102814874558611)) (lf 16711622839) (lf 104576584825608357357961290) (lf 1859763)) (node (node (lf 2885984291) (lf 10201735192) (lf 2885984291) (lf 2885984291)) (lf 11732696719070832541726) (lf 140202699612367) (lf 17249067233))) (node (node (node (lf 1237127) (lf 3473717) (lf 1237127) (lf 1237127)) (node (lf 7315234859) (lf 126456320278586) (lf 7315234859) (lf 7315234859)) (lf 50032947060803) (lf 132506789404901)) (node (node (lf 29139004465171) (lf 3539301) (lf 29139004465171) (lf 29139004465171)) (lf 12550824099) (lf 16175079633) (lf 132507192058031)) (node (node (lf 6241361941) (lf 14630821978) (lf 6241361941) (lf 6241361941)) (lf 103916399648939) (lf 999919527894007962) (lf 140754200477880)) (node (node (lf 29139809902627) (lf 15301640209) (lf 29139809902627) (lf 29139809902627)) (lf 140200551833775) (lf 1153045214564942032) (lf 3227907))) (node (node (node (lf 1679533) (lf 3277119) (lf 1679533) (lf 1679533)) (node (lf 8707709976289488486564) (lf 15301640278) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315497035) (lf 16040681643)) (node (node (lf 30238650343447) (lf 3391859) (lf 30238650343447) (lf 30238650343447)) (lf 846776247694688404) (lf 5704933397) (lf 62129722695761)) (node (node (lf 6375612447) (lf 1105937) (lf 6375612447) (lf 6375612447)) (lf 68723570860077) (lf 123709890977997) (lf 139104127525053)) (node (node (lf 8412526040113556504708) (lf 123155503644696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1153025970560958624) (lf 15369789603) (lf 3244301)))) (node (node (node (node (lf 548883) (lf 3244315) (lf 548883) (lf 548883)) (node (lf 57727112241189) (lf 100067638165556) (lf 57727112241189) (lf 57727112241189)) (lf 11953940561512599404548) (lf 1062977070778040484)) (node (node (lf 139273) (lf 3473749) (lf 139273) (lf 139273)) (node (lf 16040452263) (lf 131956697071716) (lf 16040452263) (lf 16040452263)) (lf 6376005711) (lf 16175177901)) (node (node (lf 828750302635262088) (lf 3539325) (lf 828750302635262088) (lf 828750302635262088)) (lf 66524279136297) (lf 6510272537) (lf 9445818463007429755056)) (node (node (lf 10805829789) (lf 15301927012) (lf 10805829789) (lf 10805829789)) (lf 139100905971885) (lf 69825364451415) (lf 1153061708849987774))) (node (node (node (lf 303109) (lf 3244331) (lf 303109) (lf 303109)) (node (lf 1342104577746755618) (lf 123157516910646) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 15637995717) (lf 9076870067985174806694)) (node (node (lf 82814444134824463330082835) (lf 3277151) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959873587) (lf 8781650092566125297862) (lf 62129856897103)) (node (node (lf 120407194820755) (lf 1089576) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280857) (lf 122610379350227) (lf 16712130791)) (node (node (lf 6644097059) (lf 12080783412) (lf 6644097059) (lf 6644097059)) (lf 12819325087) (lf 1144037465621479582) (lf 141304224686305))) (node (node (node (lf 684626317392527492) (lf 3424567) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7315234853) (lf 139650460008506) (lf 7315234853) (lf 7315234853)) (lf 13893214411) (lf 16175145191)) (node (node (lf 46732801155093) (lf 3457383) (lf 46732801155093) (lf 46732801155093)) (lf 31339638579221) (lf 6107603027) (lf 16040911055)) (node (node (lf 10537361557) (lf 15301910628) (lf 10537361557) (lf 10537361557)) (lf 105015911276699) (lf 53332555816989) (lf 8389615707)) (node (node (lf 55528357437477) (lf 16107315312) (lf 55528357437477) (lf 55528357437477)) (lf 17248542905) (lf 1153045214564843680) (lf 3326211))) (node (node (node (lf 647185) (lf 3178821) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 16912449622) (lf 7449485359) (lf 7449485359)) (lf 6241755205) (lf 130857723052202)) (node (node (lf 84022336846697872777953286) (lf 3539315) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11437260579666835947558) (lf 6241820693) (lf 111225344864161882050265136)) (node (node (lf 4228112407) (lf 327687) (lf 4228112407) (lf 4228112407)) (lf 11658617006051033448476) (lf 139103053766813) (lf 139104060407996)) (node (node (lf 30239724216359) (lf 136349643374616) (lf 30239724216359) (lf 30239724216359)) (lf 5033730115) (lf 1859779) (lf 3162383)))) (node (node (node (node (lf 1335429) (lf 3211553) (lf 1335429) (lf 1335429)) (node (lf 57728185999397) (lf 119858847760436) (lf 57728185999397) (lf 57728185999397)) (lf 1026932878448541828) (lf 1892455)) (node (node (lf 1187977) (lf 3473751) (lf 1187977) (lf 1187977)) (node (lf 62125695688745) (lf 131956831289446) (lf 62125695688745) (lf 62125695688745)) (lf 7449731143) (lf 16980484301)) (node (node (lf 32437673615379) (lf 3441023) (lf 32437673615379) (lf 32437673615379)) (lf 66524279119897) (lf 8120868889) (lf 811091)) (node (node (lf 15100813471) (lf 16107233392) (lf 15100813471) (lf 15100813471)) (lf 34638576148527) (lf 69825364418639) (lf 141304359002353))) (node (node (node (lf 1351813) (lf 3178801) (lf 1351813) (lf 1351813)) (node (lf 12550774955) (lf 136351656640566) (lf 12550774955) (lf 12550774955)) (lf 127557309087940) (lf 57731273498665)) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (lf 92484965266054652776169490) (lf 12396644407632502292496) (lf 69826438291535)) (node (node (lf 981871590655615122) (lf 12214902838) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638710399003) (lf 121510733373595) (lf 16577781943)) (node (node (lf 12013838499) (lf 12483436602) (lf 12013838499) (lf 12013838499)) (lf 17114325175) (lf 53332690051153) (lf 17249018097))) (node (node (node (lf 368669) (lf 3359035) (lf 368669) (lf 368669)) (node (lf 12684992683) (lf 15301640276) (lf 12684992683) (lf 12684992683)) (lf 13893198019) (lf 16712016101)) (node (node (lf 99516071190675) (lf 3309933) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608782356) (lf 5839151171) (lf 140203773452495)) (node (node (lf 12684894365) (lf 16107217008) (lf 12684894365) (lf 12684894365)) (lf 855787295844221082) (lf 53332555767885) (lf 8255135803)) (node (node (lf 88255274414894044026257412) (lf 17046683665) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 17248526513) (lf 6778806339) (lf 3482023))) (node (node (node (lf 647199) (lf 3211591) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 126458467762266) (lf 4228243495) (lf 4228243495)) (lf 13758980293) (lf 68727060930661)) (node (node (lf 100615985504407) (lf 3424633) (lf 100615985504407) (lf 100615985504407)) (lf 135802102669463) (lf 6376054855) (lf 132507192107241)) (node (node (lf 10805829783) (lf 12214255623) (lf 10805829783) (lf 10805829783)) (lf 12685107357) (lf 1008927827197264028) (lf 1720444884832075838)) (node (node (lf 56628540203047) (lf 12214255656) (lf 56628540203047) (lf 56628540203047)) (lf 6644392003) (lf 59930162274341) (lf 3293455)))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 1597575) (lf 1597575)) (node (lf 89464347790445215167578120) (lf 131953475846196) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 12027664488512300269574) (lf 13208337187768711561254)) (node (node (lf 1204243) (lf 3293529) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 136355548954736) (lf 11879702701) (lf 11879702701)) (lf 14966989007) (lf 132507057823917)) (node (node (lf 10404224882845128286226) (lf 57349) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416639157) (lf 1549304248956256280) (lf 2023651)) (node (node (lf 15100813465) (lf 16912539772) (lf 15100813465) (lf 15100813465)) (lf 69823216705567) (lf 140202833862875) (lf 141304358969569))) (node (node (node (lf 188423) (lf 3277107) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 12482953274) (lf 12550758563) (lf 12550758563)) (lf 127557309087880) (lf 66528037642341)) (node (node (lf 14161240211) (lf 3375461) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 16174948559) (lf 16175194319)) (node (node (lf 4093878299) (lf 1089620) (lf 4093878299) (lf 4093878299)) (lf 94905178124558541550665754) (lf 999920078253867210) (lf 141303956300009)) (node (node (lf 15235080355) (lf 1187926) (lf 15235080355) (lf 15235080355)) (lf 105015911309471) (lf 141302345490641) (lf 3162371))) (node (node (node (lf 1286289) (lf 3178813) (lf 1286289) (lf 1286289)) (node (lf 15906250925) (lf 16912449620) (lf 15906250925) (lf 15906250925)) (lf 1679437) (lf 16040960171)) (node (node (lf 702645114753925252) (lf 3441009) (lf 702645114753925252) (lf 702645114753925252)) (lf 103915996881045) (lf 14698569923) (lf 62129856946281)) (node (node (lf 14832607389) (lf 16912523388) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 68725987057693) (lf 1711436586065559612)) (node (node (lf 125906229502117) (lf 102264782405656) (lf 125906229502117) (lf 125906229502117)) (lf 855787295642878112) (lf 13060754226330580041762) (lf 3211529))) (node (node (node (lf 1695889) (lf 3195211) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 139652607492186) (lf 11879702699) (lf 11879702699)) (lf 14832771277) (lf 68727060930605)) (node (node (lf 819742003734659206) (lf 3187075) (lf 819742003734659206) (lf 819742003734659206)) (lf 9076626847213796245654) (lf 52232641470487) (lf 141303419347177)) (node (node (lf 12819095707) (lf 688135) (lf 12819095707) (lf 12819095707)) (lf 139100906021045) (lf 1826911) (lf 141304358953151)) (node (node (lf 127005875298467) (lf 14630469672) (lf 127005875298467) (lf 127005875298467)) (lf 13624729795) (lf 13134568224772871192612) (lf 3522835))))) (node (node (node (node (node (lf 286727) (lf 3277079) (lf 286727) (lf 286727)) (node (lf 1035927981531652230) (lf 16643981352) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 55531042021443) (lf 128108474179749)) (node (node (lf 1695903) (lf 3342673) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 138553498501216) (lf 12819226795) (lf 12819226795)) (lf 8707854109071898132676) (lf 16175177957)) (node (node (lf 720660063086346376) (lf 3441021) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339772813337) (lf 8120885333) (lf 8892402629997261095088)) (node (node (lf 8191210140627843104918) (lf 15033171975) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16980091061) (lf 69825498701903) (lf 140203773386943))) (node (node (node (lf 1089541) (lf 3522857) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 12214501430) (lf 32438747504683) (lf 32438747504683)) (lf 127007486173379) (lf 9076870068535266394278)) (node (node (lf 1812127763) (lf 3277149) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 139654889193596) (lf 3959857203) (lf 3959857203)) (lf 14966972615) (lf 9298240007367613317292)) (node (node (lf 120407060603027) (lf 10200743941) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297241) (lf 104576584825608357357961242) (lf 1728691)) (node (node (lf 3422855203) (lf 327697) (lf 3422855203) (lf 3422855203)) (lf 11732696719070832476190) (lf 140202699612319) (lf 141304224751857))) (node (node (node (lf 1368199) (lf 3522869) (lf 1368199) (lf 1368199)) (node (lf 4094042157) (lf 131953878499386) (lf 4094042157) (lf 4094042157)) (lf 50033081278531) (lf 136904835916005)) (node (node (lf 46731190509587) (lf 3359079) (lf 46731190509587) (lf 46731190509587)) (lf 12550824083) (lf 8855446076609906966672) (lf 140203907735759)) (node (node (lf 6241624093) (lf 15033171973) (lf 6241624093) (lf 6241624093)) (lf 103916399648923) (lf 1810525) (lf 136905708339384)) (node (node (lf 55528088969251) (lf 15302008932) (lf 55528088969251) (lf 55528088969251)) (lf 140200551833759) (lf 1013431976714698912) (lf 3260675))) (node (node (node (lf 918828892453732484) (lf 3309887) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1433647) (lf 15435874390) (lf 1433647) (lf 1433647)) (lf 5436448837) (lf 15235375275)) (node (node (lf 47832447000599) (lf 3424627) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163456660) (lf 51132995624981) (lf 62129722499121)) (node (node (lf 2080595991) (lf 1187975) (lf 2080595991) (lf 2080595991)) (lf 68723570860061) (lf 139103322218715) (lf 140754468831452)) (node (node (lf 1026919682631049348) (lf 125354526933016) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1153024871049330848) (lf 1892579) (lf 3260685)))) (node (node (node (node (lf 548899) (lf 3277083) (lf 548899) (lf 548899)) (node (lf 31339370061863) (lf 102266661453876) (lf 31339370061863) (lf 31339370061863)) (lf 15369543875) (lf 1044961022799544484)) (node (node (lf 270353) (lf 3359063) (lf 270353) (lf 270353)) (node (lf 16040583343) (lf 136354743648356) (lf 16040583343) (lf 16040583343)) (lf 7449747535) (lf 16980484325)) (node (node (lf 1269787) (lf 3359103) (lf 1269787) (lf 1269787)) (lf 66524279136281) (lf 8120885273) (lf 1007715)) (node (node (lf 123705863954589) (lf 15435874311) (lf 123705863954589) (lf 123705863954589)) (lf 139100905971869) (lf 52232909938719) (lf 1153061708313116862))) (node (node (node (lf 565253) (lf 3260715) (lf 565253) (lf 565253)) (node (lf 11745468587) (lf 125356540198966) (lf 11745468587) (lf 11745468587)) (lf 15638077637) (lf 1908841)) (node (node (lf 10134659219) (lf 3318163) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 1712209) (lf 62129856897071)) (node (node (lf 120409073901723) (lf 12080021509) (lf 120409073901723) (lf 120409073901723)) (lf 16711622809) (lf 122610379350219) (lf 16712130743)) (node (node (lf 6644129827) (lf 12214255633) (lf 6644129827) (lf 6644129827)) (lf 17114325179) (lf 1144037465621381278) (lf 17249050865))) (node (node (node (lf 237585) (lf 3522871) (lf 237585) (lf 237585)) (node (lf 7315365933) (lf 704596) (lf 7315365933) (lf 7315365933)) (lf 13758980291) (lf 16712016103)) (node (node (lf 46732801187861) (lf 3506535) (lf 46732801187861) (lf 46732801187861)) (lf 33538661834773) (lf 5704933443) (lf 16040911023)) (node (node (lf 12684861595) (lf 15435874309) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 68725718605909) (lf 8389615675)) (node (node (lf 55528894308389) (lf 16643981329) (lf 55528894308389) (lf 55528894308389)) (lf 12819243169) (lf 1153045214430625952) (lf 3350935))) (node (node (node (lf 385031) (lf 3195205) (lf 385031) (lf 385031)) (node (lf 3154468903) (lf 17046683734) (lf 3154468903) (lf 3154468903)) (lf 7315497029) (lf 129757540335786)) (node (node (lf 84023517438318590189256710) (lf 3252619) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11437260579666835947542) (lf 5704818709) (lf 13577312605488510795824)) (node (node (lf 6375596055) (lf 1105960) (lf 6375596055) (lf 6375596055)) (lf 11658900734477227884572) (lf 139103322218701) (lf 2089087)) (node (node (lf 56628003282983) (lf 138548666662936) (lf 56628003282983) (lf 56628003282983)) (lf 6644342851) (lf 1859747) (lf 3211535)))) (node (node (node (node (lf 1597573) (lf 3277089) (lf 1597573) (lf 1597573)) (node (lf 57728186064937) (lf 123157382692916) (lf 57728186064937) (lf 57728186064937)) (lf 1630279) (lf 56631493189671)) (node (node (lf 1319057) (lf 3490135) (lf 1319057) (lf 1319057)) (node (lf 62125695672361) (lf 136354877866086) (lf 62125695672361) (lf 62125695672361)) (lf 7449862223) (lf 16980484269)) (node (node (lf 50029859659795) (lf 3473791) (lf 50029859659795) (lf 50029859659795)) (lf 66524279021593) (lf 8120967193) (lf 811059)) (node (node (lf 10805813401) (lf 16643981319) (lf 10805813401) (lf 10805813401)) (lf 34638576148511) (lf 69825364418591) (lf 141304359002337))) (node (node (node (lf 1613957) (lf 3211569) (lf 1613957) (lf 1613957)) (node (lf 102816082649251) (lf 138550679928886) (lf 102816082649251) (lf 102816082649251)) (lf 114362498449544) (lf 66528037642343)) (node (node (lf 10403111059) (lf 3162467) (lf 10403111059) (lf 10403111059)) (lf 12282405043) (lf 12396716465226540220432) (lf 69826438291503)) (node (node (lf 1286173) (lf 12482723845) (lf 1286173) (lf 1286173)) (lf 33539064487963) (lf 122610245066955) (lf 1144050661371723958)) (node (node (lf 15235063971) (lf 688145) (lf 15235063971) (lf 15235063971)) (lf 17114325167) (lf 6510338129) (lf 17249018081))) (node (node (node (lf 630813) (lf 3391803) (lf 630813) (lf 630813)) (node (lf 15906218155) (lf 15435874388) (lf 15906218155) (lf 15906218155)) (lf 14698537163) (lf 16712081641)) (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (lf 11363446580124630417428) (lf 5839151123) (lf 140203773452463)) (node (node (lf 14832378013) (lf 16643981317) (lf 14832378013) (lf 14832378013)) (lf 855787295844155546) (lf 68725987057749) (lf 2072701)) (node (node (lf 99517413499043) (lf 10200875032) (lf 99517413499043) (lf 99517413499043)) (lf 17248526497) (lf 6778806307) (lf 3547567))) (node (node (node (lf 647215) (lf 3227975) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 131956025983066) (lf 7449468967) (lf 7449468967)) (lf 14832738507) (lf 62129722662989)) (node (node (lf 100615985488019) (lf 3449251) (lf 100615985488019) (lf 100615985488019)) (lf 7010591510958326464662) (lf 6376054807) (lf 132507192107185)) (node (node (lf 12819112095) (lf 12214919222) (lf 12819112095) (lf 12819112095)) (lf 16980091067) (lf 1135030266232520860) (lf 1720444884831944766)) (node (node (lf 88859811120685952352403462) (lf 12482723880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 13356277955) (lf 13134568226422340206660) (lf 3326223)))) (node (node (node (node (lf 1335443) (lf 3227943) (lf 1335443) (lf 1335443)) (node (lf 89464347826474012186542088) (lf 136351522422836) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12027736546106338197510) (lf 13208364209916567142438)) (node (node (lf 1543675923) (lf 3359067) (lf 1543675923) (lf 1543675923)) (node (lf 16174686383) (lf 138554572243056) (lf 16174686383) (lf 16174686383)) (lf 16040730831) (lf 139104396091597)) (node (node (lf 10404368998033204142098) (lf 1089543) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974297) (lf 1794139) (lf 2023635)) (node (node (lf 8264866511433774596240) (lf 17046683655) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216672815) (lf 123710025195679) (lf 17249067257))) (node (node (node (lf 319495) (lf 3375413) (lf 319495) (lf 319495)) (node (lf 837765199746654370) (lf 119859250413626) (lf 837765199746654370) (lf 837765199746654370)) (lf 127557309071496) (lf 62129454227497)) (node (node (lf 7748434236364146507923) (lf 3391845) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550856883) (lf 132506252353743) (lf 16175194287)) (node (node (lf 6241361947) (lf 704517) (lf 6241361947) (lf 6241361947)) (lf 94905178115550791936065562) (lf 999920078253867162) (lf 136905775456441)) (node (node (lf 15235113123) (lf 14630469649) (lf 15235113123) (lf 15235113123)) (lf 140200551866551) (lf 123710025113761) (lf 3187075))) (node (node (node (lf 1679505) (lf 3277117) (lf 1679505) (lf 1679505)) (node (lf 12684992677) (lf 17046683732) (lf 12684992677) (lf 12684992677)) (lf 5436448843) (lf 15906660523)) (node (node (lf 810731505810817156) (lf 3457393) (lf 810731505810817156) (lf 810731505810817156)) (lf 846777897163571364) (lf 14698569875) (lf 62129856946257)) (node (node (lf 8117414157133615939732) (lf 17046683653) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504365) (lf 68725718556749) (lf 14020088513050138345532)) (node (node (lf 810742502000967812) (lf 10201235480) (lf 810742502000967812) (lf 810742502000967812)) (lf 1153025970829459632) (lf 15504023779) (lf 3227913))) (node (node (node (lf 1302663) (lf 3342667) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 125359358771296) (lf 11879702695) (lf 11879702695)) (lf 15906513101) (lf 68726792429645)) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (lf 9076653869361651826838) (lf 47834326425623) (lf 132507057856689)) (node (node (lf 14966579355) (lf 1106004) (lf 14966579355) (lf 14966579355)) (lf 139100906021037) (lf 53332690034775) (lf 141304358887647)) (node (node (lf 127005875364007) (lf 15033172008) (lf 127005875364007) (lf 127005875364007)) (lf 15235342531) (lf 13134568226422339960868) (lf 3195157))))) (node (node (node (node (node (lf 548871) (lf 3162395) (lf 548871) (lf 548871)) (node (lf 26940786663461) (lf 16912449576) (lf 26940786663461) (lf 26940786663461)) (lf 55531042086981) (lf 130307497435301)) (node (node (lf 1695919) (lf 3391829) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 139653010145376) (lf 16040452267) (lf 16040452267)) (lf 1695823) (lf 16980517101)) (node (node (lf 828750302635278484) (lf 3473789) (lf 828750302635278484) (lf 828750302635278484)) (lf 66524279136309) (lf 5839167513) (lf 9445818464107209818288)) (node (node (lf 1318945) (lf 15033491552) (lf 1318945) (lf 1318945)) (lf 16980091053) (lf 69825498701855) (lf 1153061708850118878))) (node (node (node (lf 73733) (lf 3162411) (lf 73733) (lf 73733)) (node (lf 32438613270563) (lf 12214517814) (lf 32438613270563) (lf 32438613270563)) (lf 1035941177349128326) (lf 8781695141208057757862)) (node (node (lf 3422773267) (lf 3342685) (lf 3422773267) (lf 3422773267)) (lf 3557187619) (lf 16040714439) (lf 1957999)) (node (node (lf 120409073885339) (lf 10201636888) (lf 120409073885339) (lf 120409073885339)) (lf 12416622745) (lf 104576584816600607743361050) (lf 135255098540210)) (node (node (lf 6644080675) (lf 1187880) (lf 6644080675) (lf 6644080675)) (lf 12819325111) (lf 1144037465621479630) (lf 141304224751841))) (node (node (node (lf 1630343) (lf 3359031) (lf 1630343) (lf 1630343)) (node (lf 7315267629) (lf 136351925076026) (lf 7315267629) (lf 7315267629)) (lf 1486230763086635074) (lf 15638257893)) (node (node (lf 46732801122323) (lf 3408231) (lf 46732801122323) (lf 46732801122323)) (lf 6863008549520194945170) (lf 1728595) (lf 140203907735727)) (node (node (lf 85837127663781805736280084) (lf 15033475168) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103916399583387) (lf 53332555817045) (lf 140754200363192)) (node (node (lf 55528894275619) (lf 15435874321) (lf 55528894275619) (lf 55528894275619)) (lf 9371806279240076607646) (lf 1153045214564941984) (lf 3285391))) (node (node (node (lf 253969) (lf 3350935) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 16107044950) (lf 3288719399) (lf 3288719399)) (lf 6241787981) (lf 130857723248842)) (node (node (lf 47832446984211) (lf 3473779) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 46734814781461) (lf 13577312605488510992464)) (node (node (lf 4228112411) (lf 10200743943) (lf 4228112411) (lf 4228112411)) (lf 68723570810925) (lf 123709890977949) (lf 140754468831420)) (node (node (lf 1368103) (lf 126454038577176) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 15504007363) (lf 3293453)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490077) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 31339370061861) (lf 12080283700) (lf 31339370061861) (lf 31339370061861)) (lf 125907840311491) (lf 1062975421309026468)) (node (node (lf 401425) (lf 3408215) (lf 401425) (lf 401425)) (node (lf 8781505959783715651750) (lf 138553766936676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7449731147) (lf 15906676941)) (node (node (lf 32437539397651) (lf 3383707) (lf 32437539397651) (lf 32437539397651)) (lf 31339638497305) (lf 8120967253) (lf 1007699)) (node (node (lf 10805829785) (lf 15436144742) (lf 10805829785) (lf 10805829785)) (lf 9298010295745849426076) (lf 69825364451407) (lf 1148553160883421374))) (node (node (node (lf 1122437) (lf 3309867) (lf 1122437) (lf 1122437)) (node (lf 102815948431523) (lf 126456051843126) (lf 102815948431523) (lf 102815948431523)) (lf 15637979273) (lf 62129454243941)) (node (node (lf 10403094675) (lf 3342687) (lf 10403094675) (lf 10403094675)) (lf 3959840803) (lf 62128917192783) (lf 69826572574799)) (node (node (lf 120409073868947) (lf 12080685108) (lf 120409073868947) (lf 120409073868947)) (lf 1116994424628740248) (lf 122610379350171) (lf 17114783975)) (node (node (lf 11208532131) (lf 12215001142) (lf 11208532131) (lf 11208532131)) (lf 12819292335) (lf 1144036915530023070) (lf 17249050849))) (node (node (node (lf 368657) (lf 3178809) (lf 368657) (lf 368657)) (node (lf 11879686315) (lf 14630469716) (lf 11879686315) (lf 11879686315)) (lf 14698520779) (lf 136905372803301)) (node (node (lf 83418980732527781374738436) (lf 3539303) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 29140480991253) (lf 5704933395) (lf 17114718415)) (node (node (lf 14832345243) (lf 15436128358) (lf 14832345243) (lf 14832345243)) (lf 102816351084699) (lf 68725718605901) (lf 8523833435)) (node (node (lf 55528894341157) (lf 16644186232) (lf 55528894341157) (lf 55528894341157)) (lf 12685090993) (lf 1859683) (lf 3416479))) (node (node (node (lf 647175) (lf 3227973) (lf 647175) (lf 647175)) (node (lf 4228243499) (lf 123159932829786) (lf 4228243499) (lf 4228243499)) (lf 7315628109) (lf 130857051963562)) (node (node (lf 87421443301523) (lf 3375481) (lf 87421443301523) (lf 87421443301523)) (lf 11437233557518980268054) (lf 12544200348022960848916) (lf 13577312605488242360368)) (node (node (lf 6375858207) (lf 12080021511) (lf 6375858207) (lf 6375858207)) (lf 12685107381) (lf 139103322218653) (lf 69826438225983)) (node (node (lf 56628540153895) (lf 139648178307096) (lf 56628540153895) (lf 56628540153895)) (lf 5033746499) (lf 1876069) (lf 3244303)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 89462576903014139050622984) (lf 125356405981236) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687883331) (lf 13208364209916567371846)) (node (node (lf 1450129) (lf 3178841) (lf 1450129) (lf 1450129)) (node (lf 11215841098488869093392) (lf 138553901154406) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 100949364644900102929465414) (lf 139104396091621)) (node (node (lf 50031738740763) (lf 3506559) (lf 50031738740763) (lf 50031738740763)) (lf 11511025036863824265240) (lf 1549304248285167640) (lf 679987)) (node (node (lf 123705863938201) (lf 16644104312) (lf 123705863938201) (lf 123705863938201)) (lf 69823216705591) (lf 105784551419033653416149022) (lf 17249067261))) (node (node (node (lf 1105927) (lf 3244337) (lf 1105927) (lf 1105927)) (node (lf 11745452195) (lf 139650191573046) (lf 11745452195) (lf 11745452195)) (lf 1044949476048404616) (lf 62129454243881)) (node (node (lf 14161207443) (lf 3195235) (lf 14161207443) (lf 14161207443)) (lf 12550840499) (lf 123709085573325) (lf 16175194343)) (node (node (lf 2214830107) (lf 12483338298) (lf 2214830107) (lf 2214830107)) (lf 34638576115739) (lf 122610245001371) (lf 2039929)) (node (node (lf 11476983971) (lf 1187924) (lf 11476983971) (lf 11476983971)) (lf 17114325151) (lf 12986944728738600452128) (lf 17248952545))) (node (node (node (lf 630829) (lf 3440955) (lf 630829) (lf 630829)) (node (lf 11879686309) (lf 16107044948) (lf 11879686309) (lf 11879686309)) (lf 14698504387) (lf 1117024664621465828)) (node (node (lf 99516339658901) (lf 3375473) (lf 99516339658901) (lf 99516339658901)) (lf 11363464594523139899412) (lf 6107586627) (lf 9372026984762097385646)) (node (node (lf 12684861589) (lf 16644087928) (lf 12684861589) (lf 12684861589)) (lf 846779546229620890) (lf 53332555767837) (lf 1711436586065690716)) (node (node (lf 125905692565667) (lf 98966247473176) (lf 125905692565667) (lf 125905692565667)) (lf 12416589985) (lf 6913024067) (lf 3383707))) (node (node (node (lf 9961593105864873607174) (lf 3342663) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7449600047) (lf 136354072559706) (lf 7449600047) (lf 7449600047)) (lf 15906480331) (lf 62129722662957)) (node (node (lf 711652314142883974) (lf 3473785) (lf 711652314142883974) (lf 711652314142883974)) (lf 9076653869361651925158) (lf 5839052823) (lf 141303419363561)) (node (node (lf 14966595743) (lf 12482723847) (lf 14966595743) (lf 14966595743)) (lf 103916399665325) (lf 1135028616763637916) (lf 14093884496544365527102)) (node (node (lf 100617059360931) (lf 688168) (lf 100617059360931) (lf 100617059360931)) (lf 13624713411) (lf 13134568226422340206628) (lf 3358995)))) (node (node (node (node (lf 1597587) (lf 3408169) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582280) (lf 138550545711156) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13893165251) (lf 13208364209366475784230)) (node (node (lf 1812111379) (lf 3391835) (lf 1812111379) (lf 1812111379)) (node (lf 16174686381) (lf 139654083887216) (lf 16174686381) (lf 16174686381)) (lf 13893198023) (lf 139104396091565)) (node (node (lf 102815008792731) (lf 1187845) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297269) (lf 52233044189211) (lf 2023603)) (node (node (lf 1335331) (lf 17046757502) (lf 1335331) (lf 1335331)) (lf 69823216672799) (lf 140202833862863) (lf 141304358904033))) (node (node (node (lf 581639) (lf 3391797) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 123157785346106) (lf 1417261) (lf 1417261)) (lf 1663051) (lf 66527500738601)) (node (node (lf 1220629) (lf 3424613) (lf 1220629) (lf 1220629)) (lf 12282388643) (lf 15101206733) (lf 140203907735783)) (node (node (lf 2214830101) (lf 1089622) (lf 2214830101) (lf 2214830101)) (lf 94905178124557991190806554) (lf 999920078253801626) (lf 140754200477928)) (node (node (lf 8338730055520019054755) (lf 15033171985) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866543) (lf 141302345490593) (lf 3195139))) (node (node (node (lf 1417373) (lf 3162431) (lf 1417373) (lf 1417373)) (node (lf 15906218149) (lf 14630469718) (lf 15906218149) (lf 15906218149)) (lf 5167996997) (lf 15906463915)) (node (node (lf 810733704834072708) (lf 3482023) (lf 810733704834072708) (lf 810733704834072708)) (lf 846777897163571348) (lf 119860928987282) (lf 62129856946225)) (node (node (lf 1302559) (lf 17046741118) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 68725718556701) (lf 141304224653533)) (node (node (lf 1026915284114751620) (lf 10201251864) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1153025970829459616) (lf 1876195) (lf 3178765))) (node (node (node (lf 1433735) (lf 3457359) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 126458870415456) (lf 12819243183) (lf 12819243183)) (lf 14832738501) (lf 68726792429613)) (node (node (lf 1677893641) (lf 3375485) (lf 1677893641) (lf 1677893641)) (lf 9076653868811560468630) (lf 52232641372183) (lf 132507057660081)) (node (node (lf 12819095703) (lf 704519) (lf 12819095703) (lf 12819095703)) (lf 139100906021021) (lf 69825498701915) (lf 141304358756543)) (node (node (lf 819750800901554310) (lf 15301640232) (lf 819750800901554310) (lf 819750800901554310)) (lf 8338874188302428700867) (lf 128108474425541) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p2470922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2be2584c60d0c16120434d80649607129c5814b07847619ba582c6b70cdd2c0e146808896031ca43cc878695f311dc3b243458e4a0d1429e4ae58d8a1e4c3c34ae3917a232e48188f08f7703a40738ac28eff278c0658a148ef7237c46543e78f762a1c57283e68cbb070430743e78f762a1c4e0898707ce08e43bf8089078219743318af90ef62a123bfcaf9150a1eec54383e70cba197c11989c1128e112c032837f0efd1eee57c8a850cba0f9c11c823b046627044c389470e9e2b8c537845708aa113c3dd80230112019409782c50ad62bfa3bdc77b0f112be632e83e7047208ec11989c1130e251c3a4874b150e29bc22b8455089e1eec011808900ca2be409782c50782056c1a94aff86a6060c29e4af98cba0f9c11c823b1382261c4a387490e962a1c537845715f2008c573c12f0a791e0e1d583528cbb0f9c11d8987128e2b9c32e87250f7629bc3a78a870f060eb41a94af58fa62302570c0e505d92b560f782ea8f07251c4c383e7047619743dd8a6f0e962a1439087830cce27043498ae70176047c57a8aa88f07251c4c383e7047619743dd8a6f0e962a143a78a8715ce196c3bf465d87ce08e411989c1130e251c32e8783150e1d243a78a8514de04b4097812701122b5434980650cce15a4254853a8f0719741f38239046627044c389470f062a143a58a6f025a04bc0938af915c22b54032853b15fb120c333478395ce1e0c3cb87688f0719744e08947029e1a4c573877f8ece1dee3c88aa88cbb1e0c1f38ae70efe150c537874f150e1d2c542865d0ef61d7c3c38ae58e522aa23bdcae70efe150c537874f150e1d2c3bd8a848f070f9c573877f0a8629bc3a78a870e962a1432d877b8f2e1d9a32ec65d06a61c7c3b5865b0f1d19761a487690ef61dac32e87268eff2b9c1f38239047608cc5728a6f0e9e1d2c5438a8515fa2bfc3c18b010efe1da2580c3e7046608ec11c8ae514de1d2c5428ae70e9e2a1c57f879715f52bfe32d877d0ecd2bf6391865d0ece1dfc1a947838cce1d7c57d83490f061c9a57dc3530e3e1e22572c9c1130e251c2a08af9150e1d245428ae50ad60192573c3e7047208ec4e08987128e0d1c5738a8706ea2a143a58a6f0f76150c57cc5a50b46022257bc7cf107e0b4a579c5e50e4d2bc638d866695df1efc0074ad1801e073c5684ae787ce0d1c11d82331382261c4a387490e9e2a14537837f00ca2b962b485410f77137426d802287cf27044a383e70f761c84391835715ca2b9c54387490e9e2a14537837f06fa1504574c56900c92b9e57283e70f761c8c1ab83590e4227044c3894707820efc57080890cd62bb4542874b14de168c2a14ae587ce1eec391835706b227044c3894715c62a1c1e083bf0112112c22a8ae68f770f9c4e08987128e1eec5438aef15c219bc572835706aa0b0c1628af300452b964c389c10f762a1c5778ae10cde19a41f3894715da2ba4542874b14de115404483bf15ca0d62577c7bb150e0f9c4e08987128e0f041aa83590e4a0b0c162802315d219b45768a850e9629bc2d2854295db0dfc3494ae99382251c22b844d15cf29bc3a58a8506fe0df403247bb87ce27044c389470e921d3c5428a6f0f76115c571835715cb0b0c162802295c71d24542837f15cd1eee336869306fe15ac1ab87250a810f9e4e08987128e0f9c0a687bb025a04bc56a87f715c22a1c3a48ae7150a1a4c57247f78cd219bc130847700c91eee57683e787ce04bc1628a6f06a21d3c1d68a8687cf27044c3894715aa0f9c096812715c6008c161835115de19a4337869308aa2a14044874915e10f9e4a3898714de1d3c54383e700460b0c1d6835087cf2bdc099814f026a29bc3a58a8515d22a0c4a3898715aa04341f3835115de2bcc33743e787ce1c44387870d137e26144a282bd056e1dac5158a150ce21a1c3468307150229f431d8ab511de23c43eb87cf0fee22f42fb85f5038e073c528840700b21f7c3de87bb001e031c05580e714c12bde537874b150a251c4e0811f0d262b943b584750ae52ba64a3898715aa2bdc38f82c30696008c5718a6f15ea1d3c3a5817d150e2ba45424ae39382261c4a3812d024e2b5c22b86930cde2a143a48ae295ef251c4c38ad513820d440bd8aef0cd219bc23b8af300462bd4093845500ca022412f8289037d2bd653781330e9e1d2c0a78a87150a1e443b44af39382261c22b845314de02243a78af1877e2a1a577c17b1382261c4a3828d01121b3c2518a8715ca1d243a78a8514de049c3494aed94de1d2c1ba8a8495d71ca4574c7910f152b9e4e089470e921d3c5428a6f06fa113c0324ae59382261c4a3866d0cd617ac2f68023025e04a4537874f15c72a1c570c6d10d9e022256fc7ed15bb01643f0c7c10fc12b6e3de80c715b31eec0074ad78bd6115c3364ad58bd617b40114ad3801e2b4602c87bb11f61f7a567c2eb11de2b3648788468d271a543498064959711542d1853a95930adc1b78352958f0e5c3b94ac588a20ffa561c1f103e62b0600780770f7e23f43f64abf8fda01da55ec75715771f444824ab987f20fdc3334ab78c6a1ce255ac63b0e712ace50c863514352ac652a863514ad2abe5578a8d152a18bc54d4aaf955e2a2431a8a8a955f18c431d8a9295532aa4556caab149a14245284aab8a1e14145304aa994b22a9e53485031505) (ReplayFast.packedGroup 6 0x1b5c3334bff856e0d4a5fecbb70eb52fee3ab8bb70ee12fe6479873897ef20941104bf586461d125f9c2bd06a12fc61c88788976b07345854847976a211a5f3c1cd0bf1081e10386e897cb19c42fa4b178836259658b80769247032c16a48c983de18623e7c1ef0e3218643e788e290970bac2dcc913012723d4425407b922601e647a88c880bb1a1c3b3405b936e26ec5f289b7012601e404a805b0212268c28389ba80b701e44dd89b701320254049807b12ca016c4918bed0b722f9c28389a3020a037c00f805d0e7e1cac213843a80bb0264049807b12ca0174491865308261934213843497df073416c4be786562f9a5f6c9b717d32fa44dd4079937626dc03c8be98a06270203cc9b713762f944db85b917d226ec5f380950126016c491807901e20c9406f810a80f30254049807912ca03ec056832d02152fae364878897d30254049807912ca2fa45f589cf16ee03e4195810a97d714144dd4be9937601e44b280ad01f62f945bbc72d16ed2f9e28389a297cb14144e74b4d969a0bb25f1c4dd02612f86353878697bf0c8c4d74ae395c617da5eec1fb0c552f6e2b2876897b31e4c3b34bd78b061dc255dcabb117d26ce1c8839707c20dd44d94bd586360f92269c4d30f792bbe0f7861a8f7f23f43df47c18f8210145774adf95be01da56cc0e505dd2af606482d28fbf1f7c02c48f3957a23ca3dec7bd15b12f4e06582d290f323ec43c4bd187ee11cc20947d78e921d6c47f87d7121a2b1a5e6c2d505ae0c041ad83e496870e245a14b5988fa11e430446a196b215b4350876496b32d645e64bcf833215bc2e34bcd8eca1d9c2b78b4297971e1c3c583b716052f2623f8412978f1b0c3844bc197761a843518bc0978b17743064bc397761a7c34e8bc195d201945dfc3890ed12eee3b28767070e2ba62b58ae897030ecc3c54b6f833604225abc38505bd247e2118622908b1adc31147d5908a1f5439c48c18a0a24e23e9c9390a0a24f227ac39717050ba612e8064804b247c012895505d21f4c18084f50e861ca44ae87510e921d3c49a895912820dd43b487670ad61a4a3e9c2e90e2225545c08925005600a427a8b8f0e3e1ca44ae87510e9224d44ac8b57125a0b5442187d311820cb45b2874696af247c012832b06f61da43b382df02b21a4a594c32b0e8513d61748b2912a90ba64aa8b5716de2eec5de872d12620ba4394895d0e56253449e84f50caa2d944a888bb0d521f5c4868776977b0c043a14bbb86021d1a5dcc757176f2cd447f4b6f96de25525b2c62d0ca619345d94b5792aa2d5c5b2892d170224940158029065a2edc396872b1262253415182d510861f4c46087470c5a2cbc3298948976f2e044928b8f865a1d0a580c6b916012d5e4aa893d16ae1ed44a24b57976e2d94496879d0f6625744a8858316ae160c5c7874496af00ac014872d0e5624c44a682a30d522d5a5c7c62d0ca619344a48b8f12992ede5c0832d12492ed648788ba912323d44484b65970224945b78b64911b243c4464b6f927a1ed44a2850312712d9619587430e8e1cb43958931129a2dbc5b24b7d961a22ea5b2c62d0ca619345be8b6497672ecc4a64b7d929a2df44a44bb3965e25225d8c0770742218e3f888d510c52ebe3438764975b177c3934bab8bbe2ea6342860a90b7122c42d47d58faa23e25d3c2b706de0b723fac8af0f9b01dc3e687f4974b1cb43a14ba386c20cea5c7c6a9165e2e3c3b84ba189a215f42924b9f8e4619a25cec2a305a92e6e18f874497032e0449e4b9986f61daa5becb7d165d2e5e0978358972b1a640324b93870a1da2412c7d510492e463598770904323d44104b8f966a22ea597c02d00562cba5b9c69d16e52d2639883b316912e3655d884097171aa42e886169713174430d4b878ba21aa4317861896cf0e9c5b34b85857a0ef41a94b838b061dd25c0c0e5126214342858955128a2dfe3da8b1d8e5a2c725bec8bd103d2dee144808896f3192439f4b77863e1d0a42dc48d0ee10db642d836c96cb00ac013862d16c92dd61948742907f240c41f48bd920622f25b9c69f00c92ce655b86a916712dc632a873e8fa31f44479480791f6201a5b7c1ef12512db63ba84950ee51fb603b811d0fda202647e880896d719cc3178b0a96d31abc3b84b67857a0be25b2c21d12512d8e2cf86cf0f0d2d8647b877b0c312d7e39682b5063e0be2411c7d310452d7638c883d121e23825adc4550a852d66351806496af0b5441e87d7121a1dc25aac6bf0f112d4e3ad8b5191e224064818900969f1ed439f4b4d959a20f25a5c3ad15911f3e3e788c696930ad418d82f8965b2cb44114b4788ae150a5a2c7d510892d0e1c38064968323c4481883f05a92cfe3e788bd0bf12cf63d487429117230446f888a96531e743d48b28910f240c4434b3b95ea210a59cc773166f23bc59ac90f12192cce3398948966323cc47a88da965f17442fc4b2d91be23da595c7bd104e08a2594c95d0e92256240ec8ed10392c9e1918740964b1adc3124b238672214e3eb885296430a9458fc02b00520b5258ec3230e852c6e322873e96331a343b34b178fde21d64768874919701dc3f687c1105208a2416c8cb107d1f1e40687c7105a08a258ac2b50e5a0c7c17d4b138f621cfa588c3850ecd2c3e152836105a12c3648788c4961717442fb4af988ea)) (q (ReplayFast.packedGroup 6 0x25a650a8a110a1228724b1c3610e9a19cc4878b8d0eb1257e030813092b7011c022862a89fb227430d84fd05dd24de33388f50d4923b60d888ec9243190439c490f839a2c3a481c2e105be09740ef48eb91d628f43a5875691fb115c1ff48fb8ca61d1247ac66704aa19ba476c25103b923ae51f8549147923a60e58b0a91cf18cc61946a18f5e1a82011c9530045239649f88e691c724ec47248e19266238a46fc95b11c123564a388de9173255c46a48b792be22e245ac92f116d22ce49388b4915b253c45948a3929622b244fc92b1145219e49b889e83c724844334041805e010201bc91d006d022601981e2809700bc0254027811600e4013401b8036022200cc0190111005e00b80888047264c01148e79302008a472c97d0045238e4ba802291c3266c01148df930e008a46ac997004522e64cf8022916f25c401148b592d2008a459c98f004522b64c58022914725b4011489f92f2008a433c963004501fe03f802280fb01f40114047808e008a022c045004501060208022806f00dc01140818102008a021c043004501664338058801f219c0074077915a01da3e4c8ad0f91226e456889a8fcb23543f247cb91aa1f2a3e2c8d50f891f0e47687c2902f23b440b47ff91da1ffa3eec8ed0fb9176e47e85da90f723f443d482991fa20a23fec8fd0ff91fce47d87f290bf23ec42f482791f6209a407c8f5101d227648188e2912b240c44f4855920621523fdc90f0ff521a6487889c815721a4055485990d221620a3c8b3028d1fa645987e890ff22cc451483b9166225224bc8df092d09e646f82788e3323ac38c483191d21c62407c8e50e311fee47087188ff3239c38c45db916e176a3f9c8b50bb51fc645c85da892f21fc24b42b390760aca13cc83104f1051e407814681571fec05547e98ff202aa03bc7f300ed1f963f8807680b31fa402c47e38fc601623e5c7e500b1003e3e5800e8f931f2400747c58f8a003a3e1c7c3001d322631a863914052c1e2f68b06971718bc5c548638d52218a5bec5d116f91eee01d87ba958700f45614bcb808e2f2a5e1c7ad178530ee2ef8c8889eb1d4427a4b558e5e2d525e7c32118752ed63198bb4960b1ebc5e740ed807603b214cc08f05312b1e2f28b04831302340c440cf8052033a259c751158d0a5e047829683a700ac0e941d180560742075c03b01d507d601e81f4883700fc20d441d807e1072205c02d081510260168408809302442594027804e012225ac091096932963a4877283c709440f14c698f5231a25e4c329174d131601a8bc8884f011c21342a18132131206cc03101b1037601880dc81b700c406d4097812e0a82025c0410095067604a819c9607011c58140f7808603da07cc04301f10816022820483ff01140ff40fb808603ea0f2c03303c9080e0228202840301141004413806a104a0efc03303bd078601981e083bb00cc0ee4c53812a314a06fc03101bd2f4601a8bd09947115429d4ca188aa19b264fc37517b532760cd85cc993724343b94c9988aa199a64bc4550bca1b2c3334c9588aa12aa649c583149932461828ae0991f196c305484191ea2102646c58b149d322e0a483de99131a3c33384730c11321e0be8352990b13445264c838d121a2c0324c818d261d9a63fc23306a11fae3f5807698fb156c63dc3690eb531e613b827505d531de1cf85870ee931d6064836905a531ce0a182d28fcf016445687e698e315245274c6f8e921d62636c5d114a51efe3df800e98d7143452647e1852e01643f08834973f2e7c1a8486f91da21ba436c8fd10d931a61ba876681bf02bc0a580de83c706c40f141b9837206dc1a84c678ce231962ef860a98c724343744c618e9615243ab4c5f8e561d1262ec6c90f1d316e3d18aa898b307c42ec861890c71aac356807710c60e9262bc23b06a13156206860891af105446b4c5382e205240ce4c51949a14344ee48d7895a10d2462c8d71189313e2688a4e8e131edc2618708989b10443044c4b86b20d440a687f6972b1a6c5ca4c498bee17f42e98408988f0aac1cb833a988b14ec130814d15f2019217ec4230c510bd617e871f05e9310e1cf85950ee9300e6018ac6988320b41684c3f8ada15bc0324c3d85c20b740ab80da98770ec407982f8987300d430648e391c61c625bdc04516f530de3278610986b0a941518a22986707346198bb48fd723ec3f54c3396760b425bec61716fa17d2618c5651551201603b80eb0fe223544024c2f854a0b42445c88b0bf130a63c88c2897af1d245eb4c2d8e921d5a614c7290f0d2fb66148bec98571e743c34c2980b6026404a87b50b95222647a8888869f0d3c39348bf91ea22fa603c79d0e852f9e2e8863317cd2e2e3a486731716301c3ab484d90d22132332c66506b1309e05c8130984b0ad43934bdf8d4e19a259bcb370ee126ce04b8095072226cc5ef83e296f31cac5bc49b3812e02544d94c238e56193439f4c218e56307e3268744983b0adc5d64c1b922a1bbc46ec8df11b9137e00e802109bd3066328870a982f0bb43dd82ea8fdf1fbc03b4c158d721e32609c72f0d921e1a458c8b311613046392845715ae0d3c2a14c0f84760d62606c6710c15302e3a683610eb53026354877091e72ad433988f295df17445774c07961a23fa602c7150c31300e373890d921a235e48788d69803) (ReplayFast.packedGroup 6 0x82e1cd877112260a944888855012607346b4820b0ed20d6c19d816505da2c744d78d6e96572cac3ef420b839a1dc4489891511ba024c5f6856b041619c46b68bc10d2e00bc01a8d6a9adb252c3494d698736244442a891301260a943b3876506b62fb419d8d7b02ca0bb2405cd510ee2244c4208d4d054a2c7c4058397136635a461782d506b61da43b3856b1aea18b46bb8b271add35a63b8891310822c7c48a88dd039a35ec6b78b270c5a35b43b483891ad235f6346894a9adb15ac6b64d7b8ece1d941c38d7995d2247658e893284231b9c10886ec901714746a887711226244442a88411a9a0a946bd835b185e0b4c19d81cd018e032c08e880b070e0e2448e8bed138a35c63468764923b073448988411a9a0a9458f891511ba24746bc8d7c923b070c0e681c1122621041528b1f006a24744a587c3099a203c6b885cf0c1d35f66b48ae90ec935ee6a88771122621046a682a5163e1da43b38bed0ad635c416a80cb1aea18b45938d771af200cc01a894b12662f14690894e9af318b45e08d1913c935de31e86331aee2f0c5bc894e9aef308c5494d758ce2244c45f8d6d1ae713b42fe4d71922621046a682a5163e024c0e68d6d041718b41058b2719a235be5168933178135b6338891511ba35a4017803512961a5c6b5c9530dce12b4329843c9ad319c45b98bc11312270c5458d678dd21b9c14984ae9acb17b411886689aa324ac4d38ce49a9b0a941af80cd05a51426284875114b914262d38d511a9a14226b1c17707c1358600d80170089357e1698139067534ce3068609035e34ca6aec809105208a419e809f0239190e2ee86850c85356e2ef86910c1d190e321860a9ab306242db4d578d1a27123eac1cd0c7e1f546174d55917a354e0e685fc9aa3169c6a68aa51aa2160c5354d51940e353e58e8a351846348454b47ed84e21fb2622c7690eca311429e4d4d927626dc672ccfb0ad215ac6724d4b8676216448c4d498c8a193c53f86a91501351e1ad8b188aaf1a3430745538aae154c56e4d45862234c61528d309a870b54273c71309ce17e26a0c6a90965102e1f6840a9a7f133426787bc9a7b1cfc3a18b1d065a27944ec86451a42279a26cc4d90f8534ee4e3898d15bd34e626b889c9a6f07b40f48ac0966f2cdc39c4d358c1a1824699c25f03b934c61ae81c905a10686110821f034207d2694c4d909ae045c56045a78b4e34a4697ca5b1a5b2a14695c50314d534a66928aa89a4f2a1c536850314b9349632985df0d1a1d943b3860908fe348e0ad85729a4332bc1cb830303de347e2dc8cd09a3b0e5c56a4d1b963a289a68cc32d0e8d2c9e3968b269a2f0e5c1764d1592221dc2689c6a70e0134462ee86450e56188a670c5dd0c11169e2d3833119c11426550850914d5343e1cd839915bd343632487409a171cb4192874299df04645694ced8ffe1f8a4b2c03f07321dc42498965083933963498b430ecd3386676839119de3404670875319ca293a670caa907223384684ccf914a533863948ce114a234245264ce18e52338453085110e860cb44ef4ce18e5213242818507150a27f450a89e318520a943a1873f19c20c04192864d113a28ac53f884915a933862e88ce099df34046778aa899e30a9444e4cef99a633c46778a5d14a629445278a4d141e1dd426882a51226203c2e88a550e5634262858743065a2772677ccf119a633bc5318a6d14be2844530877509960a94489880f0ba2144453289df0e562e3a677ccf119dd341e2818a6e99df33bc682c50314f933be264850319de2852676caa919da340e394878a99db33b4680ca3f147233fe2818a3a99bb337408d4ced99e233b467eca0f142a140c5084cf18ea21d4c53d4ced854a334c6788a5d14a629445278a4d09a2142c4ee832d0e861cac3968a5519da289267dc7650ed20e243494cf199e233e653e8cf78a06298a67ac5d9083920161cc880499e333c46724cf38a0627e2678c4cb054a334c6778a6d14c214444ef832d0e861cac3968a6519da289a677c2a50a0e140c4f18a87065a1d0c395872d14fe28ac676c5d119d732bc674c89d1221339e0c487cb102933965378ce38a06297a670c6c914fd337e3648a6499b7174c66d4cdd90122afa66dc5d51581336643d844699af335c18583111415335e4f8830713e533563a8874f1479334e6698cd514de162c5304cd58afe160c52f4cd3950e29b42be8a7a99a30aac1754ccf845a19aa666ca830a9229da665c49b094a10ea664c23b1895331e4fe850913f112be25884af15bd33161c182de861b0c344f9831513b10c36186830b13a9330e143828b037d33060fc862a997f28cc5238caf154532f611d8c830cd132ee64186669973021c250866f11ea08f265bc64b0c4532d60c080f8996712942134cb182fa04c261cc033187132be1cb877495df2a445048a9915de28da656c4a90dae32ae04185ac8b5717b415c87268b4f16ac04285a69953020403e85ac994f1bdc37d866698671d343a48a4a933f179c311499b8c7a1904546499785721c9c0da82dc93270b7c17282b903bd263e4ab89cf00c9262e5028a47143a258c5464987945a243c50548eb930223ac3ab875906c228542a48a1293031d2c3a68a3c92fb025c12d8979849e19a24bac8d50a1223924b8c74d18161d5c3398a1692db2a0c534850b13d5))) (q (q (ReplayFast.packedGroup 6 0x70c53e8db914de26fc4a28985054a0d841988c3311d6302c338846f0aa21f8c6698a610eea13444898911101e21542e7833b0c16046432287c30bae29fa6dcc8ff166a334c3ba4db791e223bc42a8b350676147c3ba4db1872e28ac58e8aa89abf21546d8445d844a0cc41058c33054a0d8422e89611282260c4de8a4f0aaa302c47f8853166a0ce43b9877516da09c42c38b8292c315242bf8c0b176e1dd222ec397155211745278a250a9215fc605890511fe210459a890f0ee2294c59386450c9e29543548a5688bb0e641cd82a506c21554605890511fe24244208869166a22c458f8c2f1a9a34c4169890f0386031c0658d5f0afe132c3b88523101e123c1f9845d1023111c43e805912c2003a22ec05108ba16dc2818189102225fc3f54d5f8196155460588ff10a60e5c4c189bd145235a43968d3c82cb123c1f98ac0814b0594052811c844b08946af8a5c9b6b174431985f89b67059c3e34db1813e0cf46d7c26f0451357e1128d5f14a136566ca8a2a9b5b0a941b08c0b0eb211bc59188a5027a050c19d82d31082215a6caca831a16278a452c5610f9622926afc225041636546af89f69b57006444f4d5f866230cc6af4da985ae027c0674d9b803222e26c9c5831a36366a5a6c7e71b2500960128b1f169a24c26c9c7c7105e01c41144d5f9552357c1818d929abf0a941b08b1d144a36a463e890511fe21044298d5e9b5326d449c851d054a0d846498775122624444208093120221541768c0b067605942ac87c69b4f31f45c68c748fdb16142c382a506c2369c48288ff1082214c59a82d306760ce43b980c10fd9369e2c28587054a0d8460587590ab22c8c56e87e7157e234c6d387731226244442088550f8e0cea6d3c2a506c209c435883390d02215c420890e96470a945914ced99da033a6d2cb1d1409368e0d18241045136863278b269b2b08946ca4d0d8fca34344008009019d367e3b88b910d4e2a54399864b0bca1c0c312866904fa0a7c0fd823c9b3b072416b4d9b8b0629a26cacd95155136661918d978e5a23ea6cac3971b272c745124d89838608a26c2c9731a16259a6b4c39907360a941b085851a1b357455f4c0d985e34c4595c1c315a51f1e1528d3105a61f2c04f880d023908961128d69150d0896152820b06c20cc46198d850f8e25144df822500e22984264859516561dd2112caa913fa27044df89450a3a0a941b08d9304ca30341808303061e28ac4f1872d14c21324686877312262444407890110aa173c605875906760ce42ae855f0ce2088c11287cb15ae2034334811d0cda026c25188d5057e2f3c00c4d0d8e5a1ac435a8a811a1a29fa606c9bf128a0a941b08c0d1b121dca606c2a506c21ac435a8271150229fc19c85e50c92215c42c8841121630bc48787590382303453e4d93955227f44df89450a3a0a941b08a610992364c595c9131222203c480885518161d6419c855d0abe06b41218b2a9b2726144a289bf1b1a0c0c51583610ee62db43f280770fd620344178d9118161d642ae855f0fbe19fc53e8d49164d3646152890511fe2104407885306760ce40d6822900a6072408e8d8f818e0b5a6c6c2a506c22e0c5b68d8992262444420890110aa35346988c0b067615746c488070fbd2e0e15283610fca1fac4068b8318161d642ae855f0fbe2c8e6988243164620f25c1c2a5120a23fc42088531b120cea3e3c2a506c2155460588ff10a62cd419d83390ee61dd45c18587155227e4482851d06c21f1c1818d1a8f8f09c442087c69b17033416b47c7985e34c46c481c30f8d36261528d4d05a6361e063811c9b0b0e5c5548d85163a28aa6c2c3970a06346a6c1cb1d13b13606114833c8417082c67e4d7f8e5618aa6bec58314211f0650d86a914311a8e3b487670d462ba22d3c5090ff617e415787c08a1317542e987be8417169c1058509150935be2ef8d6e8a1327044a38ce4841714241058d2a899b133426787be9af70a441f14c098b06302268fc6a903de347c3b94d79836e08f2402c39b100935ce07387bc841714242d3820b0ea235a2105c20b1ad135be346860a9adb13245364d698a0629b26abc7fb117617da6a8caf50bed2fb601c803d043926ce045808f044109d6111866884d709ac13a82188417082c554480b86b61da2105c20b1aa20c0c4058b1d135d202e6a883031af62efc48e869284173544105880b1366160c6b689bb1ad126ce6ab8bed13661da43ba835b122621046174d579aae140c6b4c93f1afd355e3b3876506b60e1c5f68c2f15d220f459a8caf123930de2f28668901707040e6880b0ece1d941c38bed15d200d44a58611186e19144a986a9129d202e6be8d571afd082e6a8820b0b0635cc6b4877309660e444d98d6f101619c46bc884315ea2ed46c08933129e19345934d81901635fe5df86929af30a9461782d506b6032c3b48d7707ba096c6bc4d77865a0c8c4ec480b8ece1d941c3880a9ad7194c39f4d6992262104617835b0ed22fb46b58913108230bc1ad87670ce21da45f688bf054a35a416a4d6f963a35ba6bac5df0c1d35ce6a881cd0416160c49f89bb1ae52efe2b58bbe9ae72f045314d6d8ece1d941c38bed101724fc574420b9aa20a943b88913117e2104698880b041630bc16a835b0ed21d9c5f686711ad2140c6b5ca63127e2f026b4cd771ae5) (ReplayFast.packedGroup 6 0x25fc4dc8553854a23fc429833904e20cec48288411bb601dc3f28abf105e20346c884cf099a04740e18d8a8a97089c649808d86c21d4415287751226244448b8841120221544588ddb181631f43ac833b1b4a02342ac85550ce21f8c52b87ff0ce6294c2ef848d038236a2246c6530c15089e3a8896106c20a942468775044e15540c484b1971a302a113c30f044e1d441528da712c224e44bd87ec891b0c3c11382a51b4e0d8448989111082240442a8ddb161e34c4605833b0672070c2ac8b4c83130c3c5e9413f872e1ecc09f8583031235dc20e8a4d137225fc1cb858314ce0a941b08c0b120a210447f8853120e23743b7848d0962152c33d82950b6a1bb22a5c2a5181623fc429875106c20e6c06685851b2a20242bf80c7023a0cf44828d69035a138c40744b185ae084c10781cd0b6a1bbc6ac448d854a0d842bf8751161e0b4c6988d4d113110762aa8a4c83130d84152830f044e06244bd85550196302c205cb8d05a5089e28889b483131d44152830f1b4e15fc1b081891816241447f884110a62c3c1698d31113106263a882a5061e369c3b785850ab215542d989391b96295a09fc39706c21d446d98d771bc623fc4848b3511621dc404681890a9204fc3a888ff166a1dc415289051082376c48488b110d2214c1cc839707361cdc11384cb0a96331c40785230aa6379c1f9805719b23652113c7510ee221041cc839b054a295c35784b083131d446f188ff166a1dc41cb813f1bc62424458808d0ea223fc59a877110a62414448884110420e641cb839b06c20a940c4805300ae07246ce841d0816031c281848d1b2a1f343f78dbb101222143ee881d0b6e047401384b5067a1aa414a86e1044e07d410d448d8d5e299a205c3990736102a20ec39907361554205ca570d5e1aa46ca87cd0ffa21dc0678a4d09aa10720c4cde3121222c4046875111fe2cd43b882a506c224144208ddb10a622fc1cb8de5102a062402a80cd05ae070c0e6840b1bce3652205c88910da1334407840b09dd06263a88771054a0d844208ddb07320e5c1cd8553039a0b5c06384e3101e14244098d95031212342db45539bce154c6acca311b2e2a2a40ac7510ee20a946ed8399072e0e6c5128a570e5a1abc6ca87e5105221b440a8d5900aa04dc2db86e10dba23ec52981cd189137962ad8de4811b26d42aa808c9bd335746ca4de78d5e1acc5458dd511f537962ac85551a1e1abc52b4de3872e0d843a88c0b0eb215545128a570e5a19cc47d8a529b670e5c1b08751054a0c3c6d9890511fe210459a890f05a61dc40658a2514ae294c39683230d52295432287449b671d44152830f1b4e0e641b08c0b0eb215642aa8549127226d44bd8a570cf6343c3f386af105e1dc44898911108221546c4cb0f1b6636226f0c009013e36741144ddf841e1bba6eec2950cf61ba26edc02900560b5a6ecc62d0c6e37543a24dcb9b2a343c6e582950cf6210c46e86ec9133070c6b4451791221402258c7e51b2a2264414887b096204dc6dd44b18b6e12c428b84d1101e148c1f98446811b024404685b692cb1d443ba839b195e25944028500986f088c35386b1045220bc3f38c37138d12be04884ae9baf1f9c0e68c1f91a61a0209fc99112e61aa43968c1f131904de02982a5027e04dc6c482d69bab1cac3968a2e99e733cc4fb4dd39552082c3d48d2b9a56296a6e8c4c914d5373e1968c209b9b358416080f505f1154e55f87e50aa620546ac4dcb861e13c46988adc9b9332c42a04d9d854a0d746ce4dbd9b7a14ea6e3c6850c112d465a88c0a9b8b23b43054dc189ba0b04393454b8a9637026e1cadd0fbe2afc3de86af088a125a6e0c1110a49118629284610a511076067800b013a10742804dbf888e14a26dec17d0a8135662578d589b7706243f288149b730afc2f687269b6307dc17b40d9829602bc06c4d93945234745394abd854a2af26c4cd890679336e346876a957b0d7c63944f1854a0d7c55e427584ea0cf2112c0050451082e112820b066230cc5108a1513e2336c6c989131222024c2784da586c61d6412183389b2b0e6c1cc8abe89e313c42858a1089e3275c6858b8f065a282c508872b0e8e0aac1cb8a1903de0bc4278889d0ca6174450b4d93844a082c1988c331442336c50a8d7d195e2c745054d178cfe23a267ac2ab1a2d336e1128968959f18e40f78acf0e71331e48288ff10d214942918119066e123c66d880e98e326ac00b801b003222d25d2ccd1141508961128d2688bb110c2914225844a0cc41058c3308ba0c0463889fd13f625841cb89f3198e2e945024c7188ba0894105830306220c3c6388d95066230cc4b08cf514ed31c622e830f06220c0c6ca845d061e0c0c1808225054a0cc41058c3318e233d42a48c0b120a2c7468d87430e8e1344395880f145e194c2e88a2c99eb28a468589e098e311741818311061e082c1128d9307320e6c1528331186629dc6668955132a2734605890511fe22444348b350ee229a4268880f0a46149424783f302322afc3f788050f7e21d467a850091d71554638445d844a082c1988c3308ba27f44fd8961072e27cc6638da482cb132c063880f0a46069c0b2445d844a0a941058361066230cc22e8a6f1b6223ac41e8b4510a62cd4485833b0eea147c60548eb9b622aa41b08331186630bc698890f0382)) (q (ReplayFast.packedGroup 6 0x1c6c61c8d4692a7272c4a98556806b00d44d38a0695b7220402449a7811a1ebc495c92b134e155e67d856f0aad271660d819b095a172a4b4c1cd054a34c46a682d515ba031c33a850912772bd43fc480b807200f44c4821d839a08723eec091011e1bba350c75107320e263588772841726cc0e689c28133277404ac19b06420f7a019cd470bbe00ca02dc80b012a026402d85cc806b35f4046820b0af6369c01a8957139e1f7455040359ad20c4449088f1107e35141528b1f11ee208c45e86410ea202341c486a11a9a00d449d81cd0cea26cc16a8add0196139c3ed889d004e174c2ea821d007a2b6a49dc57b129627143eecb050aaf33ec6408387187d00d6188892111e2023435082a50af61d443ee84cb113a173c405893b006700cc01a85569277351c046480b812a02642e547dd927e26ec5e08a5e8d430c442bd86a10faa0d6c4db893b160a3202350ca530af62c1449f89bb0d410e262c58505071113c63ec802687130c441c48a4f14a615944054389936e24ec5e08a4e852b009c110c221043a099c14c420b9afa1d440468da7041626644e88aa11ab20c4432088f711de208c59a8775195e1dc41c8839b073228d435486af0fde1f7440e896913da009c0cd83211af60682105c751011a0cc410584f113d6066c1c48911052a29a21c4c9cf12ae1dd43b88cbf07221a9c354832107be2a542f283e307121fdc13d897c852b023427882a50ea2296426489eb139e255c45e883f113a2fb44898915104223746a389eb033627344ca89cf12ae25543a882a50b622a344cd81cd0ba617442ea867515b60c04181835f052a2b743ef87db1036220c3de8027018e2f3416b829106b6086c1ef81f5072219de03a804918350a5611f82950cee30fc37884ad0b990d7e152835f1b152b6e1528d311a9a0b5456d87de8ceb101c33a8d5297db02340cd89cd132a25543a882a506621dd43b88cbf07220e6c1cc86a70d521abc1908abf152a0f7c66c835b10262a32278c751054a0c44320892111e223dc47788bd107e208c59a8b1f0eea32bc3b883910d4e1aa435784f10a0a364453181cd13660b5427380c717da1d442d38d949a8f2c641c486a089e30c444ee8d8f144a066c52983210faa0d6c1ef420b841629642838a6884170c3c3a882a50c82248447888f711de22f441f8823166a1dd43b886a70d521abc10584f10a26294a278cd8f1a8e0622105c30f09e20a9458f8d31039a26cc16a80cb12f636541058d0e9017202c3ea4da79b122a6a6cbc19307c135f66be808c844f0cec11383389b2333645324d8f99b229526c4ca670a0a295a6bec7af1aef2a846b4ca6b0a0a296a6accaa1153a0c4449049698a1a29aa105c1cd0cea0b542fb80c10a11023610589690f6602320e9c72b0c921d12046c08d144228546be81d298371ac41498c1a974b24bc5d287df0ab219e43ab4ba58ab60d943ad49ab857e36c20e9c08d144227c450a8d5912d2074c50d492f86c61f2633d875883a71d444d4896f125a24bc3ba8913122a22fc410809300f223744d58d771bba35a450582ab174a286467981ef040e187430c8cd105e20fc41848a1101d2039c20c87c90f7e20643ed8abf03a6009c149821a974b0aac6108301065a0bb45d289d69ad335dc49787510eea244c04989ab122a237403c88bf0e5a0c8c6108a191ad2081e5c38673040e2c2a6bbc751125e1dd448980930c6e28643958d7706020cb419189d714160aac1768ba581ca28424d5c6a70d5228642f2872b0c9a18940f38c2106020c8c5d2492f8ea226a44b7892d07220e6c1cb8a0b0e5a0c8c6bb892f0ee2244448a890111ba37744d5855b1ace19cc6b449ab91f625c2497c72d135624bc35386a91432179432686250c4607ec0fe8421084637340224d778c7a35a647d8a169ab302341058a1f0f5225a260dcc1b0ee535260f78cd099e717640f4861899b3179434686471b8a19a263ec86d15ba072c624496992d202360468d26902b22c42db40ed813a03b22a5c269043d02361058aa90f6602341058aa90f522a141b089fd137e26143a882a51502152c5288c7d0eea2db43b98cd911fe214c19d8169102a154a66cc6a914fe179435383610ea21d64338867314fa19a46a48dc498fb29441b089bf128a0a9448989111082240442a8c0b0eb20cec19c8da50a9a15742af86710ce61f2c3f38a7d169b203441785df091a070416b80c709ca04744078071113306b411448158a3a334a2a5c20b155202343d48a81150a27f41cb8a2b064629442a58b4d120a22644208a61130a25144df8a511b2a0e5c515872d06c21d441528814971b0e6c1cc87eb110215742af8d0f0cf60a5402486ec969b0d844df8945130a1d4460587590aba157c33d8d0f1133164c530454b811a2944554839704161ea4542836113fa26fc4a289850ea20a942da854b120a23fc59a87710d5e36545308a5114561cb44a28985102b132440788fb14fa204e0e68d8f0a111fb62ae855f1a1e13ac6ce454b86c20e5c515872d0ea2152a370c7e7105e0d841528d888b6b0d843a8883d168a2cd4485877118161d64357855d0abe19ec687454b8eb219cc47d8a7c844f2db43b981c302d209c4465408d811a33ca09fc901109102366e98aa9041604fc3d9875112c20d84113808d0b0e16142c1854b0aaa302c47f8b350ee6) (q (ReplayFast.packedGroup 6 0x11bc3f388d31082243c3404805872e084e5bf8a3081d700d404680eb1b4e20144b28919179a369c40289cd132a15ec1b0875114d216542c9821311fe2cd43b9855314b1084e18789eb033627344ca895506c21d441528c0b0eb224bc2a286790b8a12b452c855f0f962b744068abf12d21a8410989131222210442a82d71b0e0cea48cc9651b4e20144e6899512aa0d843a882a5131e163c2c8851f120a23fc4208853166a2c3c69883390d42070c465451f8b22163c1b08751054a302c497851f0a9e154419d8add10b22afc48c86a0931f369c40289cd132a25544c788ff131629624c7cda7100a27344ca895506c21d442d88c0b0eb236b433c855f131620f44c7859514d1263e1b08751054a36343e38d4b0d41262e1b08751054a214c59a833b0d422db40b48b8292cb369c402898b12ca24144208a690b16369c402830f13d6259447f8853120e2374482819b0ede27344ca89550af60d843a882a514d2164c5f68a5909921fec4c782150cf219ec60fcd0f06be084c6ef498f899226544e68d9514ee22241cc839b0ea216c425685c50ace158c4c7823f18362b6e1cc839b0fd62b6a60dc809054a015423284ef018e357408e81ad0679085637382150dd92fb64e6899512aa16c45c68a5896a319cc37349658ea225924c5cda7100a1d444c58b4512162596605892f139a26544aa8a5912ca1fb24c5c80506c22c3c0e1898b11fe2d445e6c58b14d12d4642982a505a634c41cc839b139a26543a88a591a9a29a42c98de8931734c44e6899512aa0d843a88c0b0eb22af433c8d0f12cb164c534480586c21d4415283110c82248447888f711de240441f885511ba2cd46058759125e376c16886a1157a19c433c81c3100a0ce43b986a9186d201655e82a506c2376c3a8876f0fba1f7c37088270a3e360233bc2a506c2110e27582d287db11bc13ac7e7183d03ae01a83610ea20a9404685b11b4e03ac13a87751226244442087d1120221546058759125e0ce419d86710cf20fb409e82a506c2376c3a88331161e24840e081c3139a262c56e87df0bbe220c413860b045218b433b427584ea0fb61888a6884eb09d448987d1124229a213ac2750ea21dc44dc8a690d5e1aa469882a5163e0e641cb83610ea2190449088f111ee24044118c0b0eb22af433c86df0fc6343c0d0c81d00720682075c08d006a369c1b08751054a16c42218311061e0c0c4aa8995139a0fb43ba891312222244480885518161d644978339067619c433c8673044604f456e87df151a200c40388270bbe03ac45280a50cd21324280866d0946203c1f881ad0fe608a430982650dad03ae44884d1022e046440780eb035a14041f887bc87db110c18889cd132a25541f685b514b10fb61cc844306220c3c4e6899512aa0c0c1b08751054a296426483ed1226244448a88911202215446e8c0b125e176c2af855d0d5e1f2c3f3880d105e13ac2a682d7054a084c0e1820f04521bbc19e8489014a14021f6c4c90ea20a943b886a90d5e0fb406388050bb62414448880f0a020fc44b245db8ea2302c49787ec87db36541b08751054a367416b81c3039a1fb460589051112203c27783ed0bb51fb62af855d1a1d1b762a785511a1d110e1b08751054a09d416984430eea244c48887d11202248460584eb14b1110e5dd87ed09a21b74221891312221f4448089211816153452c46dd939a26d4490854d16a1110e3a887710d5e2c3c0e18d31054a0d841698b1f12c6365436e892114b23534063854d1a1e1efc6058443138b23fc43485228dbb1d443b886af1b2a20a4354839907360a941b082d3163e23c447b8901113a302c3ac85db07e22af42a786dd1abe370a3f6c3991a620a9458f87510fda244c48887d1120221544908c0b139a29642af855d0dc11fb61cc839707362eec3a887710fda1aa44e24bbb932a2c16282897a938b2c3c0e18d31139a271449081f511e22c1440d47ed8ea21dc4357839907362c3c0e18d31054a0d841698b1f1b2a2c14478892114b235343f68d5d181621644854b05854a0d84169890110aa302c55e8d5c84eb0d843a882a5066220f45a28853166a242c47c87750ee2302c3ac892f12421a9c35786710cf225544ca89cd1316177c687813d04e92716045808f139a250e3208921165a087a495c1190222033a01ac08d006a250c4958a06934f162c4fc494f8336171a495c7a71255250e01a808d1286253a4a9c58b14cd250e4a18a9d12a629aa4b4c751157e365460d49538b2616543da8953151e25644e889990af61d441528b1d146a0e5c1818969107a2b3459a82ed0d422eea4b4c63d039a25644e889990ea20a9416a8a5b0992032c4b489ed138a2afa4a9c751163a272c51a8a97072e0c0c68f494392a61ed458e8b0506061ed458e8737134e250c3da805b127e155a3fac7f50b2d2c1602d89330aad250e02d857b054a162c5828397004a2f3448988411636250c0e6835b185d2f361cb858b0b2616543a882a50d422c6c0e6863d12860d6c6178843107a208c56689b310160bb45ddcabf09f6039c28487fa9287155c3b4856512852c6e4a58556960b016c4998a290aca2eec3b485c308fa2d0a4e5c72b1635254e3da8952929f00d4046894f0f6a1d446a7491d923a155a4a7c7b51846016c58e85570ea2253c6908932934f1ed402d86530e7e) (ReplayFast.packedGroup 6 0x2afc40488291b460b5c1af80c7134e04720a3c82d05a504e63da874281870e5c4f98b7f018504de16b8d87067903fe31d89fe81d7069c0e840c3940a01b64fb80258a0a27e2005c035011a03ac03680c3026e009418186df03420094187830302720d843a882a50016073431e86730eb2241445f88410bfa13b416b400b804a0c3c18181390e6e0d843a882a50b6206a400588ff10a62cd419d86a10ee62db40b485530fd6162c44b85188017009418181a9061e04e41b08751054a16c4605892f0a3e15742af87cb00b22b743ef880d110a09c42ca859309922afc35882930d42244c4888915101e215446e83390676111408e800b0fe618dc07f41398ea208440e1814702722682108c925044e24c20e1c45d0ea216c410889110ee6070c109421186c21d44152890110aa302c3ac892f0a3e0cec33c813d1149070e35481399baa09b2012c211027200941b08751054a08540e18139004a089441e83f0844b302c2af8751125e15743f3882f06c215341528853166a262c19c86a104490fc609c8677181508563a8807300de01d42c78d8c827300941088138804b1cdc1528b7f004908464b187511386051c4e387b51395051e31b86a919361f7209cc3610ea20a942d88139028e070e48288ff1082024c4298b35161e34c419c833b0d42070c0b48229105e01dc01d82ed0351051e3a88dad0b1625fc28f41398ea2163c5b68bb71b5904de03680c302720a941b08497120a21046ed88ff166a214c48388dd121208441878399072e1cdc3a885b10352068410982150cf219ec1f8851b0b1e36546878829019a04dc08881468a3716c439b8211092e241448388dd11fe214c59a83970352068410a867b0cf20a941b088411bb61dbc2ed85930a36307a2edc39704e10fc62bd83f0842b0c3c3b7839907361d4410a885b0fd6225c28d858b0a31146e1cd83990f9a22bc15283611082376c3b78b8d1b2a22243a885970992203c28d8ada8b6b031c3e1451b80ae306a108c76f07320e5c39b83610ea20a942d886df0352068424b8905120e23fc42088dd10a62cd40c48d4d161e0b4c69881c30a36084433c8d0f0b1e1b8228dc39907361d4442d8d950fd6225c28c858b1ab9125e1cb81a103521b7c2ed859304e10fc62a287b5129d04e61cb813884e31ed468d426d8f6a2e3a109c7b51b0504e65bf8a24818701b440289c912a22644061821306c21d44152813906c21d441528c0b0eb215742af8b230fce2b744698681121e20f44298b3506720cec3b98b6d02d209c455f40c38426030a113c7b51a15030e4e4899106c21d4415285b1018604e648288ff1082214c59a8b0f1a62089a061c9c912a21d444a98dac80db0d843a882a50b62246406187751226244448a88411202215446e8ddb18161d644978339067619e4339813d02721f2c3f38add0fbe01b4406882f11060c0c0d4826d0a9a0fc422282291a7e01c4407811d00161fcc31b804912d1111642081c3035a0b5c272880e87e301cc03a8de1023909b618181a9027a04e43ef80790ea20a942d883f1114a18dc3548cf3088904e63a8806700d201ac0d089c30f6a34844e58d3a80db2104152836105a6027c58781c3027a376c04987510b621f9c56e882f110608a4038806d00ea1ac4149826d0f8e30346688521101e175c6ea8b4f0c5a03fe02486ee81870e5c0d08919072e06a409c80c30ea223fc59a87710d5e0a941b089051082376c45f839907362afc07f81cd0c7a19cc40985f681ff04e43a888ff166a1dc435480ff072e0fc2061c75111fe2cd43b886af0d52241c46e80ff061e0e641cb839b06c20fc431e867308ba030c048808f0de1030e48288bf0c7a07342fb85d30e26354c42082a505ae376c47f886910a62afc06187fd10f6331c495846b1b7d11763da8d84818722fc31e81cd0bee174c6a98841054a0b5c6ed8abf10da14240618d0d00ae102209cc0ff06020e641cb83610ea20a946058759125e19e433981a90dbe068409c85510dba1f9c3ef86af105e1dc46ec83f11226244403c885519e608a419e8445823214843de85d7101d04e61cb875106c21d6433981a10dbe06a433c892f181603fc1cc839b0272157c3f685b50f961f9c406882f0ea21abc3b8891511ba244442a891300f20c041528dd907e233cc114833d023a031c16b8209041e187424486ee8273068436f81a906021d4415285b1114a050c09e8dd907e21aa43b889131222210403c885505ae33cc19e813911950fc66ea830f0ea21ed469e413983860c3c39b8751054a16c435787711222215419e8229105e226c28d40ff87320e5c1cd83610ea20a940d486df034203fc48288ff1082214c4348b35161e0b4c698877103861abc55f882904520cf409c809f15ba35743df854f1a5211720d0cb7f135903fe3a883610eb219e4605892f072e1b7c0d48399054a068468787cb0fc61f9c3578801103a20bc3b8891312222454410884110aa2c3c16986e10386357c2a687c3019e135c222880f07e2175c24b81f50dc61b9407f821e8dbf2dfc49841a996fe25ca0d0c399072e0e6c3a882a5157a04f4421883d1046214c59a833d0ee21aa435786df0db606a4114882f1056068403b41a9838606a410c491986c21d441528951139220143ba89131222240442a8c0b0eb2369419d891904270c0c1094919827a))))) (q (q (q (ReplayFast.packedGroup 6 0x262c49f498f8792171a42ec71d0f0d0dae3e5885d06d5262e00a8013002225d628288e292d31d345d2496583de0c2c5b0892092a70dbc1a8494b8502025a49dc71f075a1e8c499c59b0f1524ae1ce8c790ee524a611c8668924b25d445c491d8c7e073457187389233141447248ab8fca22ac28285969217174c2ea87bc84e3073413848d38c4618a436681fe91971ed45ba48c58e3e22be1d6879d0f15226e2038897880a2b4a43bc7fb11fd214e3688788908b1c7c3a1482d8d221a3c032481d83de175c17780e70f85206e32a843c9027105c20c8ac0871b0e2c1c6806485d31d9c3b2860b02b60ba2402c84d0e311ff65368a5d065a1fce28389ee8fdb130c21d47d587ea109a3e3c4d1101d1bfe46386188dcb2bdc42446e386a6094c1ac46e1854618bc2e88bb503de22ec5868acd0c320bbc175816b10c51b7e3738b310e711a6e45e88d88d03012463e88828cef22fc42085f70bb71c5416845a7927617d22a9c74d07cf0f9c51f451f9382006400b88d48a371754153880e8a33071c56844f38bca211222ec3670cfe1d62103c5d5054e22720a2c7490ce6174431786a9040e1dc422e861716fa2e2c4638079005a11ac45e890111b62c2c3ac87dd0dce0514124805910b616cc442804888bb1aa43a482070ee218bc2e886730922117446d88d9117e24042fa875707d2146443984f308351466235886d09d2102224bc31f05ed119601f849688bb1d2435482070ee2124401f877308ba05bc31785d10ce61f7437387eb0f9a220443b84650bea2bd4483875708ce16cc024446589220fa4232841b0b060122103c6a90c5e17443a486731226244448a88bf00f2240446e8b0b0bea2cbc5c382070eae1d643ee86e9049211ac13381450fc1125e56e844288bb1aa4317867304e609a45c388c50dd111161938ba6888712441aec16f157d089e176827305dd089606082a905a508463d98da08387180c3028484818718fc39c40998032006c0214095806a023419880c30eaa02543db8361072e0e4404c8211088a070c5194211813200d4046833101861d5404a87b706c20e5c1c88a2d0387070c112845c838702640618035011a070c1084099806a023419880c30eaa02543db8397072202641138a33044a27aa113c099018602541138035011a0cc43aa87b70ea2130c328835d11fe2cd428289df033617342e5815b0af60e3c3b8869b1a25089e04c80c3012a0e5c1c8822687e3066c0854227806a023419887550f6e130c51289dd0642066c1f185cd04b2056c1c74099806a023406187b700b60d8415280fd0096089c0c48b4512160262113cc6b14b105962c78b9081330d8401a875107e2023204ac09901860d841cb8391006a02340b281c3044e111404a42278f6e089a0e1c361072e1d4415283310a2606244aa8995139a28cc546883d168a1edc59a890b0986302c3ac85450aba157c338867f0b86343c2bd8d9e82cb02641cb8391006a023424b8165012b1edc04a41658622030c1b08399072e0e6c1c880350ea20a94046835d120a23fc4208869166a376c58782d30886138c40785cf03821edc02d86510986182c61c81c3172a05542b383df0b9615ec3b88519064225cc4d68165145114664b389a102ca27821aec08d006a1edc02d84c306c21d4460587590a8a19c42e6819b00960d7224bc09901860d8401a8751054a023407e85130312273c5a2804b12160fc660587590a8a0fc222ec9eb13ca111618887d4813300d404687b701860d841cb83910132084411384450faa0252108c0c306c20c3c52c87d514a5026601a808d0f6e0e5c1c8821101310256519809513d51116180831107be066c4f5409981322892108c08d006a1edc02d80fd0096030c1088b451216302c2a2875106c21d641f8c67106bb1edc02d84c30ca210ec2e6870b0e0231942538193053a0a7c00c81dc842300d418780c3161e07043288baa818700d404680c304221ec41cb8b1d146909c616a8b3b1b6908463d8805b072e24720d0c58b14c5030e01a808d0186068455087ab139e255c2ab41a1872e0e4419881a10a26084451a89ed0f6e08960cd832107c609641c7815b09861732108c31106b6144c3ea839704221eac02d894b13ca0e1c112819b187e13042e642118f56016c2898397042215b4112cb43005e00c4499892703360c8408542118d2e1eac3b241a186220e5c1c881a10faa144c10887ab044a089e516809513c906861cb83910342144c10841c38f6e070c5ca41a18ea21b641cb839906ba068411341c38332070a0d0c311054a17bc0e6863f0e7223c447b88ef117a20fc4118b1f05aa202c06384e70b4e227440d88350baa17440d042278f56016c58d82258f562c6210ac4cb0a49030e0618a58842729e42c58a6a835323c439c40c3862200d404681a90faa030a108ca3513da1edc04a41f5853e1c1a0e1c3e10dfe17320d4c35b072e0e446358a5b13ba28943d58094834307d414c82188187296c4db8a530f5600ca01ac08d006a002c50180c312d626941b08751054a27dc0368a0503521dd4350877316da1a9c3548a010386241447f884110a60ce40d0833a838717941b087510eb219c433989ff0cd219146e241a9925226941b082a512262444420890110aa302c3ac892f06720cec2a6855d0abe19c433987cb0fce2d344ff41a182d2) (ReplayFast.packedGroup 6 0x16f40cc8c830e0d390e0fe86249c830e5c71fc89d12221dda71ec5950eea05ac2804e3b8b3231c240dc05b0caa130c57b85c3065a012c40d843b07ea131271cca0d0556282a71bc4c91c6b21dc3ab4e33948a29044fa8a431362288c4bb86e0930f261c4f94e318a8614ec0a781309c5f017c2bc4e2d948a19cc520409980b6005c04c48eb91d629442a68a6e89330a842a1853b029e11ec2bc42a1893211c41504e2b97a2150c29d814f08fe15e2714c1811c492b861e188528dcb1b945704e2780b6006400d801711bd38961458d3c9b7f14444ef4d3d80b634f204ac2c9012900d63b68034889317ac224457580b6052c03245718ae201842ba468181221a0242fc36910bd002e3b6800a9b6f1d446db4519805614624b2c63912c9204e01f8812806b0b2401a4da58e9a36924b0c74d12c134de01e8d36889311246df491d8622247269dc94d1a7519d631e8674925f1d344974cb9895232e2705c74d1c15345e3198d1686bb02441ae41658e9e0592221c03f088533062f48cc0995f1d446574c478ea2311a6d4c5ed1b5133663648cd88ffb1ca43fe4899848622626bcc2831af1346e0d88d1a9c47016c00c8017003622b248fc91f1c4130e605a8c389c43016c00b801b0032256a5bdc05b16f534f600c8d3c864b0c9447d4e1f86ea1da270ec70d0ee1386e15582ee9c330c6c1d982f69c2f0e5c6684e15803a076461e4e1385861c9a6fec79d1bf9030606082d49c230ad461e8ddf003a2e3a707c8ed0cd12b8e3a6836115c53836065830505a5382e1b0875898bf191462f4e098f663462703c1b103bd381611d86689c0702d429e46e18ce61b82700c6b90f4237fe1d687889bfb1ca45ba4dfb85460bba6fcc83d159a3342648c6b5194a09cc5f449b78546324202dc05b136d37de2aa8c2c97d3174430c49cf83820b724ddc1af03bd016e5f4805b13761ed44e7465d8ce219726fac5510a9e2b726f9c23d1be31b5c3344def803a04c26f6c55f0eb537ae19287449bd3148c3ab843f0ce2199a5c0c7311701379e32287409bcb136c3934de38d620e746524ae789ba2b9a245c48b092a1b9a6f0c4570a75377e17080ad18790ff61fe84269b8b04bc1ab49bb9b8a26ea57ac67315ea17d26edc3f908253766097854095eb2bd448387569ba70c0c4734dcd89a233a45f647c5837207fa159c7c50565042e0858109015a03ea6e5c7330e4d371628289b69b8710ec3ea843c9b7f1a3c2078667094e0ffa6ddc3a71b66052c5644db386360b7a6d8c2b706a12fae3978bea971f0bec5c782f89b5b007c06d4da9847619b26c8c2e105ba055c6c84da1856e0b746cfc37706f201926cec2b90bc60b8416e860b0c1a055c2408d9184c201926c7c2c3058a23826c6c3bf04721b443c78d8b8e3619a26c1c23906a20a343344d8184d20e226bec7570eb619e41b287de9af71c7c1a9835902b6094c0324d618656012a6afc5e30c1d1366241815b00c9135e26b84d89abb0df43b34cdd8a52148c0b3813d19b92dce3b4876506fe2dca2edc8bf1082176c2fc4d598f6635641ef818b00c935663d9829f07b9217e1b083670742217c3ef4d4f876e1e2a4d7c9af0032005c00d88e09a9b130c3db85cc9a9700b401585fc9347268c00c801b002e22ca6a3c7250e3a0bdc17d817f01ed02ce05980dc871b29946a48a3a802300441c6409980220262416c011105932060088c8085d300441744c4580223112351c0110d4533960088ce49a7b00446b04cfb802233ea65ec011197933260088cc880ff004403f4cbb802232ea03ec01100f9010e008804281030044040404580220112023c011008d256e008895a972b00445ca4c3f802230fa625c0111895320e0088c82987b004461e4b7380222dca5e0c01117812d0e0088b42978700445e14ae980222ba2584c0111611019600880648fef00443fb469380221a4a576c01115d934a60ad814f06a91b8618186e09a431d3c2c587709a3f11cc22c4ca9802232a268dc2510479331e0088cc69a27053c0994c41860e0a8c620873886bb122c1ae4d0d82b231f266cc5e50e5e18aa663c6a70d52256c4564c9b83be0b722abc0110aad31f60ef82e291d31e543b24519880e101428c42478ba2326c4748cbf048d23a658588e918f9091e69b8abf0432091c56e4cbf83da09ac30c45578f5e155a64dc1cb18fb07145694c6b838e0a9c16a44b189622c3a632c5e50d9a24a261cc17901ed30de2c8877481930da406482d8983f164c5c84c1b828a008a606c7af17b52fb63a7858b0ee92f363d48740975714ec5d2c4a90ccd058e36785a30f1d05860b081630ee92c6e100828b16352e3e1448200971b0c840cd83da97170aa444e4b7d8f422df25c1c1930b892df61d9878896f3130c2e54b618a9a1d2c3ad4b4d8f622de2313c5e50c4d2cee2aa8c0a9657205c0e84b238922185a58dc2830cd1262e11c83bf06b1255e2a285c6928f141445c493f83922caa493c9050eb500be3ba8b6d0fe9005611c83588027140c47240118026004400a88e31316255c49f85030a0e251c01789268dff07bc37f4af78f6619543a34ae388161d6256dc85b00912b463d6876682db0e7c176816d0ee9272e33e8d5308d61d5a4e0c09f02351f261b387c8934f1434472405d8f5a0172017c32d005d00c62ae8756805f00c401783f09317)) (q (ReplayFast.packedGroup 6 0xa346678e6a9e5f22e448cc91911c53cb600b84a11bb313746ec4f2b949628dc1558f129e532aa42cc801b002e25d64ba8eb29e2f291c5518f171409263e1e5898e9e4b3c1418d84731e4a3c1c29f4f2794922a94503800b143d0e36513838d13f13a5674a8a3a96432c8449a4f25856a0b82791c7b316391cee39d872696af0ad45ab4f218b4614ec78fc4db09ba020278ec50f147d257e00d801712be104a783c0af1e0d3c6e26d84dd00fd3c460a28a9a9de3296c2878a849dcb14145354dc99de2372477285e30c0a3b9c788823b0cd2191c32886d69e230b0c1448235846a06fa773c3bf07820062772cee71b93008400e8ee50e4217fc2098bd100c2372429d4ee59de210b478886531cb200647728aa89e3330cc3a88a489df31dd43b98ef50d523be278bc00b14393c5666b87389e2728245518a210622282454c8aa3159e28da788cef117a23c2c00c828d0ccd3c3e3db87069e1b3b5452e4f0b830605ec29f4f099e1202345244f09811a292c5208a43028a2912783c14b02612e962508ba497470a945d14f018e4e06fc39882049de311547784eff94ae13245334e779cee27f2778ceff0c0a178c2468ef11dfe178c5d28f009e0b0e0418d82dc9e0728ec2648a389e03021400e853f0262052421685c515513bb67768a529dff3bc40428bd1003a008420980610262018c29f84a91cd53bf62d1853e9df72a3c4cc89d1152e281c51a8a1f06db0a8c1b64583954a29ac2c18a849df329fc2c18a649def274c4ce8a0915222a6451086e1146d3bd654f8a670b062a02779c205037d3bc622a8da89ddf29a42c18a829ddb155453e4dbf9b7e3bb44ee850b14a13bb62818eeb8a0e278a6dfca611b7e2932774c2a3159d3b9e5e88da89dcb16740ba85c4998f331c35485e511593b8e23388a4934f05540ac89a69dc307bc56c49a78036005c0208099020a269c4d14ac395860baa60dcc1b11453b7e032844f1975394e15b86690d12320c6cf8e529dbb05e405a80fa9db72a5c2a68a729db30184031838e9daf1edc4e04ed58a0a29b26f0c4db1bc13b4e1c98395157d3afe00c8ebe88f311e423f85cc9da30ebc1f1438b87161a7c3b34ecf80ca0e047524de9920222546f44cef822233ba748c5dd1d213b361e285a10f1d3b2e15f807c9d930c8417a4ec79c4a18a2762c3a706a53b0e13f87069d8310fc2914ebf802e006c45b4ebd8952060c14680189d770ec45bd82b506360ebc04c82fa9d731b343658098902f205c3f14eb78d7e1e843c64eb588ae39c2759c01b002e00644724eb18c82280221dc04b08753abe31281fd123d3ab612b809683870b8416f890303860e02062c59d01893aae0cd81069d5309f404b4c5389061ea475483e107ba0554196806504aa0d541a88c5302e20b142b281329d53120c12d80651a5209ec3438096837b19ac33381bd04793a9e1db87889d4b035c16f4ea38a0a298a1c0c38307020192750c53d0a76049c2278064982f024c40785d7182d3a7e47a8d789d3b136c26e88ac9d370df463f4df58e5619345e6469d8ed21d9434e80108dbb1d4c47888ef12022cd43508df50dba1abc2c787708dbb0e6c49787530dba1fac6be4df591de2cd435088f1120224bc3a9877516da16443f58abf1bea35f274cc04b08693a5e11b80189d2b00d45084e9386e60dc40324e918c8e247a747c37f06fa0192746c23b037d3a2e31c89f89d130e9c17b4e878d261daa6accd590bd617b444f4d598cce19b414386bb190d016e02d8d5889b3016c26c4d6180b635826bdc05b1af5364602d8d909b43016c6d04b7380b62dca6cec05b1b39155e02d85568023016c008482d80b620b2640c05b190100ce02d803285d3016c1744c4580b63112351c05b0d4533ee02d8cfa997b016c65e4cc980b6332265dc05b1975006602d8018802f016c00b401b80b6006a5cac05b172930fe02d8c3e9897016c6254c8380b6320a5e0c05b17812f2e02d8bca9687016c5a14bc380b62f0a574c05b15d12c2602d8b089607016c581406580b601923fbc05b0fed1a4e02d869295db016c5764e85849a0daa689c35706a205ec6894e8385a20b542fc814108da1f8a740c631039e2c2c73fc24d05a139f632586c10846189a73dc05b1a7a005c00d8019008e189a73cc5d10c6217d26cdc05b0036366a73bca2b03de29fa6cfc05b1b3d39d606b8327132536ae02d86930cd1321e02d801b1b55124e0c18c8686db0c0c0f786330ba207342fc88bb11862c345668825168a2fa430d82eb05de32fc10c82d105aa124c0b5824502821fac1b6499f8e3e1c8c314899f051607fa739ce73154a1d2c53d4e738e921d3c53c4e718cda199c143823c9cdf14444ed486780b6006400b801b10cd39ae3338e6b0cd539b638d87810ccd39ae2f68e69850a08f2733c05b0ad215ac0088c809ccb056416f4ce580b61ea46724c078e52301a087c49f07f61162062c05b089e01942b381210a7902ae56e87bf018a043c0554e63858a0b0c45a4e61803e03da72fc6d50f1d39762a18e5b869a19b272cc28d050a19a272bc54d1859395632386249ca7049c1ab4e3b830638ea4e0c19b0b9505a6293852302d22702728c6c50f0d393e1db83b518e139360bf80bc8097016c02546638cc6150a725c39705560bc2724c1930b8d2fee3a48bfa9c8f051450d4e4580b6) (ReplayFast.packedGroup 6 0x62c2d6895f085e06442ff82c70a7a3b7478387350e4e02e4613805f029a04146f9832f0b5601fa0c5c72509ba3ea474b808708aa2e9465086670cda3e5429f80971f3d05de04280831f0e1b5c4be83e1031605dc032853d1aca3ea25c1c95f03223e9c2ff8b830e6a1c9c7ce8fab85763d527cecf5505723cba5c1c42d1706257c0c886050bfe1c9426e8fa91d2e11542cc8f9d0a7d3ea626e8f2e9d2f3a5c7a34fa78322257c30284111e0a3c5c20886051e0a1e127d2c259071d3e8e0c88fa28f0b1e147a54fa392be10441c08f4b1e2e10441c087849f4311542cc853a9e8f19a47128f470dad2e0e2ce8b829e6b0ce40b3811c83233cd42d28aa9085a17140c88f7f9efe31467a28c509b5f0cf46d7833a9ee71d347b94c8b94761074605422d802e04941168064829b05346454f9f82920f8279ac2c71552166c79a871d0f461e2a7cec131029210b42e24f359552166c4af85ff0a7a10b42e28149184e1c9c2ff8acb082214f479a87791ef619a47ce8065045a0d227cec05f024a01fc11e4105832a041220ec41d14c13cd656582c70f1a1b4400b80191e693ce62d18f389f370aac5194cc19c4233044ad4f9981ce204a0a3c1470e713dfe5348a590a0e27aa056c0ad0085257e4af872109ba1314209842d17a2018403186670cda39c47ca8aa90b3a3dfa7cbc55514fd3e560988e97095214fa7c8cf91142214344eb4f938cce0a1c3364f91860e0c4c4ec4f8f9f1a1aa45188caf14893e365218caf145d306e00b8e271c46006460d8ebe9be700646f94f8b898a104c5e8806100c615046de8cb1003a32b42d6866b010e08f27c4c0171c4e388c00c88a3004619cc73c4f8781061b5c7b84f85948a302c50d422d8da208b43344ecb85823b2a7c0c6731c15257e4af8f810cad3e0e7c18c5d8e5e31727c1c5e5192e2fac2d2877d19b21cbc33482831c413e062f28c97098a104c5e880630cda36f474b8e709eff14fc2e2817102613df651681451461257e4af8721098a104c5e880630cce19b46538e710d763a5c554859d1ed135266a4891292bf13144af8bd11b793de60c98d4c9ee70d8419e495f9ee61af435d801912bd3dce2168f731ef13dee2f68e970cd13de62098bd100c614ec333866b0bda08f4043829d1e1e16b27bbc5ed046219b27b8c12102563dc40324f758a763db42a04f73898a1ae41638acb085a1e843c6878903ea1c1c2d2871b053a19a400c823c9ee3359403e4e39986a38e27b7c39714493db60be8f069ed729241cb8a349ed310b42e14f67839a287a7b2c29d0e0d0d2600b8130858f0b1c55c83489ec715ec2a14f6186520b7a651c59909550d261a48ca31ebf17fc302848c994713146514f37856e3cda1a4c2c715720d227aec28504fe098a7a0c543029e15e255cc3f907ee136c3368e5915720d342a181831e81372e15e8dca9eb708cc3364af38e662bca789ca3714420a8c7894f378586078264ac5a30d9e325265cc2b71e6d0d2665182c7098a17fc323865119720d227acce5904663d5e334866d1ea7115436b4349898a0d2426e85311cb236a43338e5d81021b5a1a4ce59078a0e9c1a484551cb90d2672c86d70cd20d2439a8bac9e6305fc04c4f2b95d20df43514cb9875a0b1e6518f310bfe396465c8653058d32e60108f0b1972060c00d42c7858e3cc42ff8e59194611fc79585310cce19b432386510dae3c7c11880650ace2aa2795cca3058e3cc42ff8e590c0a11fc1c886470ca23d5c1e387351ea63cac7a58f170a0a3a527abcf051eab3d2c78b87858a0a3a5453643c58a5a199c25486d6858f3cc42ff8ca3078a194c16343c58a5a1e1433342c79e6218142ff8ca308fe3c2c554856700ca10b416384dd0a6219b41188f2e858f01947aa83c5076e0b1a799ca4718162872163ce591942270416387271cda11547598947802e268c28388e2878b39641e2873119421c9c79982c11d66251c4714f5593820e041e482dd05ca0aec06d42c7858e309c5adcb5b002d3c2e26d8f0a959f0c2c5674f538e4e16ac15d807c9ea31cc46124f0b803e115c7854bc18f522f027a7ca09144206244f74f4d8ace01926e8cdd114b53ce603f8f389e9728e452e8035141d3d260ac815b05c53cee0428f3a87930f241e585ca9e0b0ad47824f47837e01fa7a2c5130a0a277a7a1c797178127063d189c09e8312a400d4f3199463d042968f31030611fc2628ddb004232e400d4f419e82328a650c231003217b46504f4197a2131400f84db1e15352604987d10e72291c5028a951a9228ca761c28d1d853cfe1c08db29e77021c1e34f33857e0b040404f0b8a8637260a7817b0261328e78585ff1cb23ccc6e48ca303063cb4329840d1e5d328e6518f0a9e6f367c1714ef79dee2a7a785cf331b922f447858dd91cb63cdc79d87850952006c0408f2f1e7b195432686d69e77199c3358721069a150279bc28d157201fa72dc53b0a7e1c8472d4f339e6617fc72c8dc91e6e32e43298183002e006c7974f39802e3ca46cd4f379e66328e2ff8e591b9237843298f371e5e137465180169e6f05ec03e84dd0a793cd66f088e30c0a17fc29e8131091a10b40a488b90b8a2aaa799cdc91e653c465468aa315423c4454a4f3397a23c2c798895f1e3e14ec65c84a91bb6018c735495f97a2257c00d854108261c840318e709e63))) (q (q (ReplayFast.packedGroup 6 0x98c62b860506da0674316857498af36a429b8c0e8aeb0d6c2ba871b0e4619946ec88b9116a0114021889f11460bfc0e68c4111c1199639185370cc915d65af84731d1e15d435c8cc30cd115d65af85370af615d474d472181720b1c3908afb8586315a390c26301720b1c390872306a20d4c2498239025e3ca445c472184c60db405c819d058e18b43b587210d72199c29b87a115f51c862bd872108e614dc1a98355058a08cc65480651cc706646a6493b96be14dc60781050af60d0c1ac8233047201940ab8df112763cb26f8c8b9116a22b401188b711be309c3548f8a86870b141a1807f1be135662bd8cab0a6e0d4c38f82c51cc622e401188b711be309c74e46058ca21812390cdd91b7a199c6ac88b9116a22dc46f86a71f61181679b8cdb06da17fc082860504c615ec31080b9033a0b1c3168721195614dc1a98c0f0e3e3eca79bc6511e6d15d616282bd068622e445b88df19ae19a43a4857496bf2d7c2a04f378c0a17fc131862106da067405c82c70c5a104474781050e4232ac29b8f37181f0b0c6074f378af63ecc38f8e9b86b2330e119837300c924ee0c080bc8e4316941408f3905861c82140c5a5058a04bc4c58f2c84c70a0405c836d1d4208cc31082c70cae0dc41a88b9f1e6e1be413147219992330c00c428181720db475082330bfe19a4302853b08aa2b9c31082c70e420d4413182c30df20a0445c86d712762ab2390c0b906da14ec22a853d025a3a8411985ff0cd238943028ae70c420d145d68721117219444718f470a1e1de47b488d4998f1b1c3d08f64984f010c0228301060e0bd4470462181720b1c64b8c650c961884161823b00322cfe09683588c433e0c32385e506da02e40ce82c70c5a309c6aa857b167e179438f86210ed63a6c333837f08e6019259fc4011f6a22e445a8023116e227c4518cc7039a0c4439c8b3711e21c3459f4d5586da02e4750837d0ed5309e7c18647017217941b6819d080218b46aa857b1f6e1ccc5e88c269f6f15ec7d9cfb31f6b0b143934fb3917222d401188b7113e237c6638fb18e923ebe1888b369aab2b9c45c88b50046227c45188df062235544904f83858e10ac7c14e9d998e3e2a613cdd90cce22e445b88df0d4e335c7c5462b894a12a431542358bd208d40fc80188e4308bc0df436d81720cc40ce82c708021c8438e872509ba309c3268faf17a219546d48f93116a011402188a3006e078c040807d1d3a008c44f82ff135e1b841b64faf8ca6309a7b3cf67140d35563398d5511e13c7678e8a56984f137479780b9058e36a43928539181d15d63538b36833b02e41638575033a13122bac0b9058e15d46ec8c271f6219543268faf1b52004e471801311a93ebe6ec8b9912663eba7d8c0b9058e15d46ec8da91e5d3ebe6d484969f5b29547cfc50514c908d611a80189f171d2459b4edf8d723b7a792cda9010232aa65cc5991957199c7c986d6984f02e4163819c96bf0d1c336419d8c0a0adc2088d9f033915d615b847317a2367c302819d86a22ffc65c82330ae902e605c8f97033a13143d487649377140c53245ab810e32aa24bc07f010201f460d442f828a29020fec1fd05ed070e0568b8e833b3e5c0ce80b90caa19340e18f09038602e47cb864d0caa10b4262819d080218b43da85cd03362dfc7d783d59c723eb47d48e32838702e47cb864d0caa10bc2098bd1098a067416381c307aa1c847c5853a87ab018c0308bd1092e0ca461383d51f3e0b721eac32916523e4c336871d09ba346c1ea8c3c892f2f445af872d056a125c2d589bb1e4a32c66568666838702e47cb841300c22f4421684c506521ed44658f690e3a1c7c7ba8541038600746584faf9522292c5528a99153e28dc2e8867318660aac0c885a69f5b38e45248a97153a281c50f8a351ed607bc35484b30606212a7d4c035143628644f889d7141607bc3548309072e212c259473d8e3e1cf41704c0193e223245054b299f26041460043d586522ca41ea810b0b5604220cec19d01721e443b28767098a2ba412e85ff09193e9e28589ec9c6738cc5064fa3839a12c20cec2c7017224cc3948f970826018403186550f3a2dd43c587891db216944a583dd07c20cb40ce4f9f83be06c43364f978ca602e2783cf0714a9107620e8a6a9e3b2a742aa8a809e0f3e5c54b42e385c60b7419580da984f1c942a08dbd184d24ce394879b1265257e7a5808d1e3902e64af864712be194405c478598661d6a05ccf07017211fc4af8785152a2a8c54d86a9148e18143168a051e2e3c1451981ef0966244c04980791c96187427b8a688f0b3c1c05c895f08fe1814217878507023c147cf8c5101a60c9c16e82b91552066c03e810a9f3f0e041728f9d864e3dfa6f9cdf314713c1e7838aa89f2b063c1974f07885a166c7834f8781e60262783c9c11efd3bbe386874d13ea290c5228965144502e64af80b90ed610445a14df38a0a28ea6b6c07b0965040617b810105fd34f669e809905e9359617083cf05c532865228035143502d605a804297571c746de45ab830216aa5c1ceef154516ae0bc853e832335b452e418b9f1e1dc205cc95f0ca2257c32380b882ef167429f81710b9102e67d1819112be18142ff82c708222e0c3dc8177031602e4082c455175502e6163895f0bfe18140c88fa31f4e2e0c3dc841102ee) (ReplayFast.packedGroup 6 0xd5a46fc37104aa0d42462c68506851c8615e8ec48e0f0f741f08195065d0a3e363829d051d14d62d18e5086970d2c22885428a5b1b143834343802614b42ef860f0a6a1c8437b877d06862ba466d837f00ca113c6ec8f248687177c12e8f590686336a37bc5df0dee383a390cf2b0ec91b5e1be8ae887770eec1dc80188a6f0b146e245359732076c574452d802618b432885df0dae14dc296877d116e0b1426e812f0e422e94655844f0a6a39640c18ebe8efb136c46245378efa2e94655844f0a6e115c45c82c5116a14d629a8d9f06a522d672c81830e751b5e2ef82c31b5208ec45a844f08aa19a40eb80650dae049c72c8c0e8efb1df426d84dd11711df64628721117114b62ef865100261df415b860f03b6076448c88c511be2e94655844f0a5a367c6c184931e5a3cba48cc4db09ba246246fc5df118a1c847508f25010201f403f8661089e269c2bc477d8bbe194431688df174a32ac29684570a6a39640c18e231e5a006401186a90ef914d65d28cab08ae14dc29a852d089e303c49d8d5891bf177c32880131aea249426d84dd1e4a115429c88df0476303c3348e590dad237e26d84dd1e4a115446f4925802619446ba85df118a1c847928925089e115411d81d70cd23a8403286d71cb234a2390c2c5025e1b8c57385431eb23964227845500ca1c8400b49258026231404088df80fe1b5c70748c588ae0ffc33384a7195522d66d4823b037e1154334828b0dad22b65dc87728dc704bc57386e306a6150c330815b08ea15e244fc6610b8d20ce1938ece8efb15ec00c8e27002e31c43a48faf113d1c860bf87208ed70b1445c473b802e366a390c1590179198e35e89288cc3158c7a645ff88aa1aec333452b874e3b22082c3a902090a663f588330531126e228801a885b018c71742c783ea019201bc8b511c222b445c889f06163ba2009c4130c9a104c01b82c718ba004a05cc4db003604b42a14013802630c42098037002611fc163842d0172007c26d83f70a86053c098806502e22b5c3258253049e3d547ce83da885b10b4009847f0bfd10b632384128857289c2828a24882700dc163842d08562bac209442b802630c4216441388562f44009847f0826136c01b842d0a8615ac00f8ddb093604c40428cab08562f44009847f082610b45748ddb15ae094c295449b88562f44009847f085a126c5744621952a28145468be7143910b6215801308fe104c26d801f085a2f4401b8e2b0a86159c3308621026205c43d185ca8cc3004c23f842b0826136c01b8e2b0ace2f442a1801f085a376c3108131010a05c42e58ca719551886009847f085617fe20984db006e38ac2b3806517a2126e6ed8f5a885710ac2068f968857194c3308f430cc217fc01b801308fe0b1c215842d081a325424d8579024e056c6948d7b06a61e3c3928662893736342b380651eb614cc24d86e3058a1882332c24f07b919863298037002611fc163866100ca049c0ad8d2906a61c9416182c50a86115c22a82390c4301f431046618ca217fc00982c7081a0d0a310cd9b0c0b00644ba457593ee07bc512452f9eb614cc0f143439eb608cc299845509361b8c1a1835487f33bac53041e39d260d5201bc3f90b4a168c009852d08fe00dc6ed81e3082500de7af803687f314bc01b801308fe15d41fc85ab1bb619341e243f98aea004c29684c507f23e4c1b645758a5e00dc009852d0bfe191465880370c8a17fc29780130a5a32e2297c655006f00dc1fc80130a5a3e4c1b68aa88a57329c3b3449b858608bc1ac403780260b1c05c852d18ae00dc39182c51f2622e403e8f28806f11fc2978d7b0a5600dc262436d8b32167400d434f94561554512434794ae299c28389e8868b0adc1b7832906a209ec1ee4105853a0f82009c01307f20fdc08242ff944a2b644ee4281941e07344fb426381ca37ea11ac49b09521c1a082c4db1b7a04140f1cf93003506765408a670a06295a01bc5ff0e4d004e131836d01720b1c01b801315ce14ec29e8ea11aaa0d14096834704ba0674394878b0f1e198439d419d8caa115405c819d0bda08d474b419d8caa115403f8f3d0cd217fc0f14013806e098c05c82c718ae004c1bf837d0eca01943c887a708e637646544013858e02e462b8575006e098c0ce89330502004a0cec2c70172315c1b68605033a37645af81e38bca125a0cec0b908e63a4a01bc26306da02e41638afb0ed600dc5738ea100fe02041198351173e231479e40378aea0b1c05c8afb04c60db4198819d0c421ca47c18281115a008c45a8045008600dc0f188df0ca6228c3908541069e1c8c17f866511c11c8645181e3006e0cc429b8353170a363c332c6e1113d18862ba82c701722bec131836d0c0a18846ec8541092e1cac2f2834f869e19b2310c53706a6193416284968c0b194c13145758caa098e310836d0172067416384010c5a098c3028c570aea1c8449286651bb215046de88b9116a01fc456802301020d1c6138ab70cd623c436b88bd0efa1d947c4492596be11cc7478c571276166c14089248e4318842ba82c70172098c62b857b033a18b439086650ed63764492859b1be11c863108575058e02e41318c5706da04146618dd90e4232aa661c36d020a18842ba82c70172098c62b819d0c5a14dc3b583531ab20b14390c59b124915d639082c70172)) (q (ReplayFast.packedGroup 6 0x2682438c08f011618b44d9821f038207bc78289ac90db23bc59a862d0e9216c428e886d0ee61a9c432c57b0feb130c3db876f0d1607d23b7c0650332227a27cc23300c911ae344844f0ac61212158c8f107d223bc59a88f70ef6324445e8d17165e16c42e8851d05621d244778b350ee61a9c5b689b511ee1dec56d84c3149a165455f8add026a320c3db81f50cc221c2158c9b50e92174447b877b15b623c445e8b2f0ede05bc4648cf30c2e12443fa8077102613e4432889d05620e821f4c901117a19f473c846b1859014e31685d111ee1dec56d88f1117a2cbc411883f0db22b641f48a1f14b63d9c1888247123a32fc2fc86b308da1014029859514d50fa631685d111ee1dec56d887307d12b6e01f803d0c3521ce3a488ef166a14742d8886d16da1414508800d8ba223c445e85b51a2e2cbc47b877b1202073438385f915ba1f7c3f1840510e6003469f8b8b0f8521b62e888ef166a23dc3bd8c910ede05bc5f48617007a21b256cc9a90622082a1f4c8ef166a18b447b877b19221d2447888bd104620fc48084c30ba215ec5078281136a0c4448e890f139617e43388a3907d21a9c3db8f0f03ea0a44330889f04323a84573819b07ae079c6a3857492cb070c34148d18aca1eac5d7487180ca113c242486d892222aa383c3691bd91a0e7518a52882718b42008be5082507a61288e06801b00340f4841b0c3516d6203867d0be913363db844383362de2123c1cd06221ce447888bd0bf2101447b877b104632fc41f891d19e6110c3888e810999014e18887eb11a21a0c0298e810552091a266ce830b6a0b52221c3110e7223dc3bd8cf30c2e18644778b3511e22cdc3b9849102de110c69b84cd17151026438840887d31ce44778b3511ee1dec59b8617194a110c1f4886d08111a8e75d82f886871c1c56c41c3838618041a185df0d1a183c3518a470aae2b6c04646a38c02070c34685df0c1e1a8c1a1896515b70e1456cc1db15d2336a4b2c55712bd1c1e12e868d0bbe0764008844f1ce11bde52284b314610d0e0e1868d06851a8e0e186010d2e0d0c35185df0c1e076c0ec8ae91ce2336c22780108d47070c30086970bbe183c37b87650d46097457441c3838616ce7868aa289ff141452e44958abe15743ef42f38a86053c41641c3892a1c1c1798a470ca200d450e831b092a0bcc3288707148e00d450e82b50bbe1804470877d0386076c0ec8e711172113c03280d5198912561798a33152a194454d86a90c5a1c1c52384b3122601e462c891511ba24444808093154227344ca89551e3228140f78ddd1c96186430e85d714d2106407480e710261efc3de8293110625a46be86e90dde11bc02442f392ca2b6424a82b50e0e1944300862d05e61ce41808c510bbe23840e184ff03b6076472c8e691ce23d4c33444ff8bbe1df40e181f703b20bd4078c0f100850b864dc897f0fe9070e15a860f05c21c6c2f085e303850bce78c8d690bbe0ad430082f30d4e13fc3be860f0cd2199c0ed81d91a36113c032807f01aa3cfa179c5df11de2cd415a86010c5a1dcc3b8839107320e6c2bd8adb0b6619c43be860f03b60764738844f08aa01945af812509ba0bca56dc57b056a180477a831b11c2177c15a877d03ee183c17b82f503b6076438e86611c06008a2d9c8f1120224bc47b88dd0fba23bc59a8c6f185a1b9c245836508ce16cc56d888111061fac48d8adc92cb1c1c6f944ff8c061a3c782449595b21c1c78c86510c0218b427f8495085618b439c830b00d92386301868f1b21125678c88ef166a125454b8a9d1a8228d224ac8ef166a23847c784950ede259451886a9145d259635388ef159a2cd4478885512020aac6d289650ce220b4616813517321aa43588a0114aa0c2c2ae816d1a752e665018acf1525259615588ef159a23c442a87d10bbe1df430786690cce2bac0ed81d90446346c227835b067e3c6c03f8065021a0aec06a80bd05be03841808cf491c323bc59a88f70ef62374478890109661dcc3b889f312e624c44d68a31145e0e646ee8cf311c231bc61686e709160d942338d0e91c328bc51889ad126225cc2ef86710cf21df430781db03b239c4470844f0136019409a87e308ca1f0c49dc5d70c2d13fe5248a43148a27d4511893b0d52259439c871511ee23bc3bd8b35159a13fa58bc24508c92b66383865112ed07de58d8ad903ee3d5a4bbce950a0a3d2a27fc9771362290c4fa8a230d5225940f78de302da1dc42eb82ef0c3a13fc2488b168cbb20fc4808e0b0cba2c3a5c2ca0f060e2892459cecf11650bce29e8c2501aa056c05e82f305bd2d7e03e807f063634f21f6c14307d92bae42b891306721dcc1118bde95b306dc58d49a786c20a9419c481d8bb220724bac311062a275a2a5c1ed0a9524ee4fa830b144518063008412924b0d843eb47078686180c347882d024e249438389299d261c82492c127056e367c7a488c586ae197c4924707868620b409381350d221a3c46286710c5a1c1c4aa8995139a2a5454d8aa31542281435480370a8a19846168bfb1506241c2c388dd1bba359a383c1270ce218b438380379d26249432f845703c60d5c29b8391058600da383c54502b619843dc89291e260e443838d2904f6025a494cf1511e224046168ef0924b37642a0872509b60d5c11d8f2e92333a8429f87250cbe) (q (ReplayFast.packedGroup 6 0x48468a8de10a7e1c7439284dd0cbe3b34779807c9a871c746a1882d0d22159c29e8149113f1e8c44f4d438bbe183c3338669194e113c22b8251045a198429e4d3d8f461e1a662c6cf08aa05d43308cc499331b3c64c4d158cc2031429d4cf1824214fa0cbc1970b890bce6f0842d05e5336e65c875a9917322c50842f388ae37841798586994f177c653422d9ef608b403f417588aa23d2084c17502fe0422667ca931512290c78386730e9a1d5a649ceff192628c257ec44f15f933261da83b71c4d331625c80851dfa21940a485c49987292452d8a6b146a132415587fa8caf11ac32b4cbf94b6141c53546c78d8e0ed43c64aab878201f42ffc4dd15550d262ef85fe82e305c40a4834899730d6c43383e11f2a0f72654ca390aea33445124c718616289a17fca550aea0bfa433cc7106c2219a4d3c74d134d329e3348d1b0c1d1a7e574869f1ab9325615583611ba5324e155889c89fb23bc56688f70ef623c418581ef055613f25bec73116f9321e188890e98af006400d88a298a30f0c3c44c3183321722613c3bf0ed601fa570c73115c12f9e38f82de851f0ed414747f5876e16943c6450f89b6143a235caa9001a1ae42cd846b0fe9099e3bd88dd0d5a2fa413386e897cb13245f1c75117aa34525efc12f01012f563a88cf0974b283c586c5051421235e2e886a9161622ec45e8b0d11b2185c46b86e69733399c5c941c3828a2a02006c00d0386195a0a8c15102a60b7a5c5c6711eb12d7e2b184bf0b852cbe52b814514b52b66533814514d52b2621f84848147028c067400d801a16ca553c6890969259676a8aa292330b0c1ab49098306358a462c2a51c7d22d6142835291630a7435e8e4490cb14ec5f1853e8a3f006c28f46fb99061af466746f3917a20fc6a1889c8dc7203c2648a688c433a4c438446b898211aa2acc5590cfa30b22dbc67f06c631ba2c3c0210bd63ad2263c4c70a7916162f5845711e912d62278da8830f05640324161858a1b8c7268016806f3994032400d8c421a1c0068037148e2a840e186210de61bf437d8671140a2a3454a89cd12aa1b64316868b19061a2409a81610b0e2a0c0468585030e29643a485d11bee15544b288d111fe242456e8b351162220c2db8b910969161e3308e628b0b291c1c18bd507ca0f84519830107223524657416190ca2e0a01bc00d0c421bec36c868b19061a240e18a95151a28145508585026a1d2433885d1139a26544aa862d14b200dc5418df70aaa2594468890511fe242456e8079166a22c4441886d1722058201bc1270cc200dc15b8d9f1189161609a86710ba227344ca89550c5a15ec52c88b5150616142c38df712ca23444828add00f221b455f48b5824e198444f8153123118865e18620912f13b416a46218c422aa23b5c5ed058633220b0cabf096a05842db4621916a070c0068a95154e296450e8aa10e922a342e88a050c5a29a4264876b122622fc68b85b50c411dae3ba876b012a291a310ca1d151a2a542e889cd132a25544898911117e146c40789010c420aa438388968ed7130c2358e930ee21dd435383911e1e1fd462b8871053a0db43b54aa7954e2e0a55dcda915f6113c7494aab858a1b8a553c57b098611ac3db87f50d761af439d81930b9523f635984190c2d22d600681c3151a2a542e88a0514b222d455348d19a2e19fc47e48b5898622d43db8a4711a216742cc873b0d7a3d92468c4c308d60e043db862d0ede1fd414f86a70d761af439d819317aa28cc6b688c8916b130c2358d9f09f223442ce85990e7622d411c85ed0bd614dc45c49658cfa16d447ecabb1bed23466cf84f9056e23445738de11cb622e422a85ed0476198c1ab812d1b352346330823315ae14dc1ab88b90a6636a201bc12706e61c8401b400d9f5a2f0c00642c7802e321a158c4890c2d00360e18683001a01b2029cb911a1e1dd2006caa9098611ac006830106160c4418a82c700a616742cc82b0858f283c4ee87b70702066c6a683e5053e1982158c7b70a0a3dfc5138a111d66066c1d7824787020f7a029c4c308d60ac2006c4c308d61744029862d0e7223c447b88ef117a1dec59a8b2f15b621b4123859d0b3221cc4688b3717221dd400686a714b60fa468b87b7058e04d46878add14722afc093839f12522892163cc83058d13e61c082b709f22b22468cf190e92389c3db8e930d7a0a741d48e4507c1003639c88f70ef6174456d88ef166a2cdc5c887750d4e0e442828eb30f6e0a7472283e114d600341c08a1090e726d41f3c5051371091e0e1862d0e7223dc41184c308d6014c1f3824714b61d2443942478c5a174439c88f70ef62b6c47888bd165e130c23588d10e922d7c3fa8a1f0d4e091a468c62d098611ac439cb370d4e1fd2438c35309f30d4409384f887cf130c235862d10e22b62029c05311a22aa2135c75107cd014e0298fac84d309ac652826904e60862235c689002611aa029c06d00a62aac6498a508a1f17ac47e4413936a143c4df40538af618b426180530e720c543db82b10ac6170a158c4c30f6e1fd476b85cb0d761af40c989a280a7070c26189650ba215ec47888f7117a208c209805308d621cc1588d6896bf18b43db83810fea1a9c37c86bb0d7a23247138a3503262f52436c1ed0d6a2fa2158c4c308d618b443682b090e7130c43883151dae) (ReplayFast.packedGroup 6 0xd8418280cb08152cbe6958adb0caf195c6934afd965e294a24cc2b509ba136c6a3849918792b6e06d8adb06020c8c1968afd150a29f451f8a87142a27f45158e77121e0e5c6fc4adb8f6602243a340db8f662b6a057c0af0296036a65fc72d1bd5328668d866c98b702346804be18a06289a5dfc48308f61c2a58acafd07f2294257ecafd011a39ba57ec08d14712b6e044897d86521d1a4a3c38302b22f9a47eca5b147229743eb8a2490cb1e9c2b28d7082ef15943b28bdb0aca2efc5a18af908fa05dc43248e1806a2a42081c1030ef302345658a3a82071b647a540898206339404446ff8a062892258c7a507162ba434e40898206194c04487790dfe2a5c52184b11526040c3ddca89143228044b188b9060628ba3bcc6ff02061ca43bc879b16e91de604486748edf140c53f46ff81121bfc50c80891532022452184b100691bfe0818653020612c462d81030ca602245218a990dfe28bc1cb84b1152e1d3466788ff166a3be237fc0890cea12c408181f718b519d652a89bb14fd18067598019128d022608186530111146628389ec815738e45068fa9144102263008675011212c40818c5702062bf40818e331c721ca431686ff0ce61eec3ce8d030f0e0e4435386730ba218b43a688e109921de42d3880f0ff622745af802d10ae241445d88c70ede2dac56d823f18020d845d18bb50eba26944f9855f0156044c28c48e1942227e464a8a268ef3132444e88c70c321de473b47bb9472283c4fb8c9514491bfe2e88729148a1d3437f879d17c119d604488b9020504c64be842e811323843dd81030f6a2d7c3b7805f011213145e88013003e136c2a1825b02610d7e52489591332274454e8a8f14b6281c5528a6b1ece199415285d109923c645ea87190ff6231c4888b45117621b447e835f0cea343c3ef87770b2a1faa470c6010962040c31688e11e121ed42e3819b162a29245478a5b140e2a945358a35143e19942e884c903de2f544638be8962b10bc46b897d87aa2a445048a3714420c0c4b148e182062dfc3dd48d799422a7a3bec145006a285a332ca9d0d522a9214dca8b0d522a42098c261026106d665f89ec8273120c3524089820602241808139065a06d213ec673192906d625886010a8a06d2098cdc91b2e04c20dac3d5036a2882118ca5d0fe629b20dac3d5154a292c5488fa3141104e60818323011104ae5478aa51ece235a044c4b10c02040c09c8f090cc21ed409581e10112097c12b81b504ba19a47bb83dd09460a3479e412b8ace198408184b10f6a1d0c38d871d0e3e08c40958f0b0efa096c13083dc8257040c3da85630cc212c424b812b08aa109c332827d04b609841f2427d8f6a09f414d8e5907c519960cd85c11d3109f63da8f3d12fa306c334819304a60f92095c543126e04ac13e825b04c20f7414683c684fb32ac3368f3b04a61992118c231037e081413e828b05121fdc1ee413982061cb409c87bb8c0212c478446018206194c3dd431f857238520fbc5df0c021cb418f82b5184a238426e84db0c1e07dc0ec80431629324e0308063089e158c68a88648f771eec0818c930e52232a649c1030f7612c462d442f885e292a62dc7b50652232c5af871b0e3e1dbc1c082dd03aa094412f825715ae19a433683dd07ca125c14684550326005a3ddc7bb1a5d315e394879d1a061e1c3678cc88dff280c5188c930dfd2bf6394879d1a061e1c1da83b70d9e005c62b4acb8a0628fa3ddc7bb020637f469348e9901e0aac2818a2a91731e745c047bb8962195a217c42f1489195e684861795b22cbc0a285798a062a02258c655020512660d7804488d7241463744359ede28e2116c6cf0f29075e12b825d07c102ae15585d109921fe438c85a70ef6101c20286170c32316420c81f30f7602ac55f417186062872090c0e506120bba081c657001a3d0c0b8800d02061c7409086cf0da21cec44f8aa88243040c0068c5b10b9040e0b886570c0200340818de1159614f429d844f045a1b4439d812b0242075a116c00d020614ec227853d159637840b886570bbe08b4416812111d21cea081c1711542195c2ef8601148e00342a281030d9e1b4439d8a0515521e8c65c8cf1146635243078a1d03820c0c25841038cae177c300817108d6003457e88b911d21cec4be83b70fea1e8c24c857905e6056c0aa814f084e0f6c0c28e99020610d2474c3b518b61e3245cc455198a3d020ebc8b900ca075c6ad453195d214c434a8f76845b3dc4116873a8f2b0ed41db873a8ef3155471b41718ef2003455487950aca171c6a186cf0da205c429f865911d1350e2b2879510ba311266dca170ba2286265cc7a31701227e3d18d4e8ef335a40068d430da21a9c55486570bbe11ac66286010c5a227c38e87310ef21e04777860519e23454307825104ae075c0ed8ad700fa3c5409588f10a7a24042a28cda913f00346a186d10d4e2aa432b85df08d63314300862d0c0a32e444f8cf1905a19642b38cf0913f136c26e807d0da2177c3078d1b03ae19b42278065031a227a65cc5df0e4e34543488d5b04a2095c0d981db15ae01f4765812b1dde3c5429e88f10a8a24043ad87a3076e32e2302c01b002e18126a4c5df0c1e346c0ed866d089e1dba6a1c00d1552195c2ef8cc50c0235246a18d3c9a93177c3008083194e180c41686910ace)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24cc09b81770ba22a342e782c91e2e1e8c7bf819b0b8e1e8c2b38661105a32643ca81d70c1505de3db8a6914b2141c22189ea826f24cc06d8177151a00cc06d8177151a24cc52382a514d229642648a9515421d341b087fb0e32203c47f883d10b2177c47e8aa30eb219c409b48fd948e0a94264874d0ff620f447f8361059232e45198e0d13d6066c3d189571e6504de4898a4706c21d341528995139a2554164851d0eb23ccc3838c1f11fa15746878d950736092c1218809026d05de49980db148e25c43d7817692e317bc1528a6914b21324550874d06c21fec45d88ff12e22a6c55786730bea13a43ae49718f6e110c7bf496989861c02499c0db1551235e3548be2913f24bc46b47ab8eda3be23b1c74f1b991b1e3b18c688d3b0e0c44f45358e661b1a1bcc3790a690e2e3d5838b187e1a72142c6c90e521e6c3c3859b0bca167c3c4818316f635fc71082850cde396423b810e924b0bb407480e715851a066a5868091fb1d4457548d78e9a35f227ec63909f9058609781609173352c62440958eda0252459c7511805099e31782668533023c14c48b18036306a3b1c76318a5227e02f8e7490db18c4648400b8592002a2dfc5bf1161219e2ce8cf0868b0ea41a2481b8c6621b23f9c021133d1f561528ae28df7017c37d47618da2309a3afc5a1113d07f639981fc8e830a947b946e58e9a2e8a363c5e917b918062ee8e548b0f1cbc72f4535856a36ea26cc5ed197913563d086c689630c6c5ab40338f5e00ca213c76d1e310d261fb8d1e85e7098426c42a1854a15543a68877181509463558abe83ab1a141a44103813e36ba06dc08901b6040c3d38565188a1c7439f410385e6180406d808902062e641a18dbf06560a843a28ae90ec21d7c38d871f17ce0b74069825103aa2b5c334807f1cb9040e30082f30206235a1a1c5df0d1a0d0c30542a18e8a1c7429d82a1084d0bce30080db0f4a12c45d7856518b506d64b88a3881b702240da832901b604c63da874681b734bc0448131036a0ca458080db0b720bcc532841d14ce29b421c8a270e5a177c3728dc109b6239221cc6a912fe26e449e8a3b0fae12cc1b183651226244403c8901185a19c433c85df0c161f8c4fc81db0c6e232467985870bae239404d87c285e702240da832907aa0bca1c6c3290e5a1352179c089026206d406d83251596022409881b501b60c943b78089026206d41948b0101b60c9421c85791b7e03f42648c330b721aa43a08913122224044978503128a26144df8a2b0556203c2e785d70bb223ec38e82f3071a23542af855d01362b4a192c3291602297452685350e5a0c9426ac4990dc9134e26a84d28dcb177c61245b983b2367229aca3914aa24e44da897b14a2289452b84f50d52244c488809300f224044b489f70aea18dc4648cf31c96175c6b94439811206d41948b011a4d0e3638f8c330f0a1d5c1ad867117ce0b7430480d303b6076420888b281b7036c0dac089036a07ce3968bf4836b04c404481f3098a06d404484c51c721b9429a8a65149a28ec5338a271422277c1b080cb060a0b4c41e8b35159a10e44998391071914d63728089098a14d42dc88b90112131471c8fa9098a1fca2dccc3314aa29745078a2514ae10d44ee86a9136e16e43b94535811213143da8e390e5224cc44f878707220ed43678e4f0032005c433801b134626bc29a88e28dcb022421dc4c50bbe1a141a4860909861f5421d453581960c1437241f39a5e340429a860103e6299420e8a67144e284453686a9124907ce0f9876f14a907ce29a86011866147469381f30992140c4a289bf14562a0450a84c78d520e5c3b9891110aa240448983610fae157c2ae881a83e730cc28e8939136a29445078a2514ae10d41b084f50d5223f448989110a8a156c48088551c1625a46238807104e043426381f28e832f5c2598a2a8c030224394879d1a061e1c3a083b5076e0cb436786008a6b022429a8e09162914d63d987291a061b1c3a08535076e0cb4300c01b0c012b6e27b861c8fe71fcc52e481b8f92382c3ef8807104e07ca3bec0d305bd10e66a08a6c86bf3e4c650434f865623ea098c131152e0d3c0448c57154a3c643da8a8f0ba2292440d8a9d0e8e18bc18083230652330c50f835f140e20f469843d58e5a1d12098cadb069e02240988a8914822a2c3da84390e8e2a44194877c82630d3c56d80890262290c21c842e826304c41a78adb07a913163da8d1887ab1ed404484390e8e2a641918329065a0f52098c34f0f6a022459385d10e9a0d3c3da8adb01121d1c1808329065a38e421c8bd101561c640988b45121e280a21cc7b50e8e0cb4025872912662f2c44f83b5131e0f2421c84b9003613120f9c0930556311c4078339014a22640f98e4a97a33bfc0a28190965f1ca439f442797a210cc1fd849f084d2b6e1a789bb8f62206a4c3c50713cd25c651d88b98a0e276a3ddca630a0e27921a7c9bb18ae26ec3ce8d03072222e456d8b2f06020ca41968e3312c61eec78e8f071dda15541a78673142a32544fe47bb9c6638e461e8971120a210404987bb130e33440f789f113aa0d845e9496394a6283c52b896313ed2cbe04489bb16031ca43a24adb960226ee56d89bb03872a1453e8a7f03862a1a4ddcb2f137629525f2caa514d6160c5f24c3d9c72286c51889e91f0a) (ReplayFast.packedGroup 6 0x2a1c489839f073a024c03c8dfb19e63e6430e44b58ede349c39b805b078a3a4c25a8871058a1c9457d88fd0bbe140c54088d50d52115c21d8671105a049c2a085430a8a15ec5fd44b59a4e1cdc02d83a907560e444e384c90372140c3d58a15128a26144df8a2b13fa147c48982a30606121c60b43c5896a0f12543c84b0f550f162ef868f089e0f1478f8caa938f23f42818552936f0cb447d44b58d1e12d247ecbc111f910ee22b8cb1182106e62ef872d074e0af4191843b1b822d9c17b804303722aec4c5c3731059124e2078ab909f10b6e53281ef14ce1eac35486371226024c03c8c0505d503be15b85ed0476262c72986bb003204b41ab8aa71b3d00de09784dd056e021407789b705b614dc2498036936f04bc26e80bd196a0582077c0d301de02f24c5c6bd0472394a4c3c51f0a0621624bec1c30a0615e24a8c1e903be097429b45798af2295201bc12f09ba0adc75085ff0a860d0422780368d331a64626493b8bbe0adc0ec8e8c91d3017c0ed8b0891c30cac45b43c58bbe1a3c2278f9319562ca41e284490a8604bc79248b7856e367c6d082df03b6035c03240138c1e004c305469f885a058c34f8eb286ab14cc1aa47d7857a0bda20bc41712751d86327819e8e7b16941e0878a8daf1d9436b87668e1b0f0434f442d885a0b14097898a8d3f04b460780830b4a2aac05cc457017110b636882390ec217ac22b866e869b168c0b184550d9e2c1c78f8f210a8610b409c834d0cd519d615188768caf10b409c46178f4a1a7c5b946158eea1dc41c886a70ed510ee2f58de48537194c3a3419181b616742cc8b7f19ca0ca43da859b0af610ec458819114aa299454c8a89152e2a4c3398f8d122224042838c6f13ce0d6c0cd83e504fe0f7a0c8c26519ca0ca40c8829b0b572b64531429b89ea15e426487b50e8e18b414d45a78ba238fa27acf7d14690a6e1168caf0ba2176448989c3129227fc14d8093112201e40f784f50c3a03a47cc419199ca15e41b183290f6a29b40c88aa5152228dc54f85d1055619cc317889d0ff6169c46587471412231c45d84010e361c7c2838aef11922dac4f784150d4e0704287869d0e7a0b743fb80d3046e22da2bccafd14b910ee06d8599071902ae06d859b0af210ec3298b7f098a02aa2bcc0db0b36288450c8599142e2b8c50d814519ca287a1c6c655071913d638985010c2a392a1c6c7b109861d1c6b08dc286c71d343a88aa480b7016c554422d8ea20aac67541f78f1608b43c3419f8bbe371a02dc67519ca34bc09b8cfd00b637f4672865701b632b419486531b7e30ec1a783810e3e0b740ed883280b704dc0cf8cfd00b61ecc2e8832911ae33e202dcdfd0ba20ca42e780db14a61a140ea864f0c1216b420881830702016a0cfc67519fa34046728dfd0e1a067c69782b501b632b467285ab065215ec3a681f706c629b45308a67083a2b643548a630ee224444808df70f0a19c41ad82dd0bbe26da1b1c38d06c510e61948744871b1cb41a7838c86c707dc67283258a06070a0fbcce514ba2bf40fb8324833f33946978dfd01b61c346568ce50b5615ec3a684f5137229b449e897f149a299c20e8a2715b21aa43eb8bfb055632bc531836306ca19c433c89130fbe203c69f8ca7033e004c21c44f59bfa036c3868ce50af613d430b84c90e9a349c2bc86a90ee223a448946178ca60c9227ac74d0386349c30b8afd145a13241558ce909e9235e32787468e1b19543d9897c854334145294137826e014c52c8a95148e0a842ce85990b361cec551800d0e1a174454680350f6e0a7434286bd0e051c362cd800d14d22a542cd8aa30b3a166439d84c90af61c3446b8a9a8e1b0a7454342a19552014e09b857b0542166c029870d0e2a238451d8a431496174452087b50876291435487711226024c3298b7f098a1d1c51189f513b60c0477048e18b361664470895115312386470895195c600d2470c5d10f6a2a44213c6531145014e09b82a10b3615ec029842719ca2a5a213ca5514ca13242138971130d109e521836115321d4415287fb11fe2f5448889c7129a26345498e0b17c61e1438387c90eea11bc3578d0e80a704dc150859b0b3215ec0298a4b19ca109c7818ae3148a1aa43b88b7f122630d4407405399ca014a451c8a30e7d014e15281370542166c2cc859d0af60b24561805314d62a942648751113a244457186650eee2dfc7b54053859216742cc859b0af62b0c571805312a2194c4704951898a1d341b082a5059200d40c88b5d1e9d014e3a682a517a21fec44e88ff1222302c3838e0b08ba1574339899112a227240298a9e95c725c432a8ad389862b2e0258dc2958721645618f4a8877193c21d4ac3853a1954543c6bd0e11228e3fe8746854304dc1508675114634024dbcd1b0cd1228e0bb85a30b4a1ca43ce85d110a6005c00d80191ad6228a150c675026e15ec164899f136e0a8451d8a6d14ce1d443548771122224046458ce514d50a865618acb158626dc4cf857b19ca132456982a11502235c5434ad38cca2f92561c9b7133e0b247a549b78b4616944db879d0e522b0c4298eb295871e74394850310a6147a4dbc79d0e522164429c3b510a5267e6df8971865a2bda150c4c90541216600b801b10b124ce28189fc91fb140c54248598032238a0bbc2c9011904de06d8089152a)) (q (ReplayFast.packedGroup 6 0x30a4715447d8046011c21484dd025e2d6a214c3bf0b0d0d2e21480190696008a214c04700461cac2f28045085212342c3801a88531b4c2128622871b011c142c2850045011e01185e5008d014e3a48bfd0ee1011e02980470b3a008c1b6cdcf1b7d03ee1a58018808f008c02980470c9a1cac1b685ac808f008c395864d0b32123407d838d0b32011a1b6c4a50952188a143c64d0919011e14386cd047219bc4708457008d0a1e2ce836d002e0112077c283050e1892029c0230bca008c07780530696115436581751e3e198429d405381de008c5a68052817308cc345866880a7008c326802301de11f4029850f01710f2621485c4817312d41c6405380461934077847d00461cac24b80530c1a02e424685ff07920114348845700361b3449b40b980461cac24b80b91f6a01f2077c0230bca14bc01180ef069711543658b06858f128c24f8534845f08bc1ab40ef81de14bc011872b1e3e0b1c393834b010114be01185e50046193407780230a1f1cac1d5848c892f136c26e8044891b03ec5bd8b030c4905860dc8160858f13747da40ef81de185c2ff80230c921cac2f282c70d82188c2128496858f008c324872b058e0b0c35b812a858f185c01186490e560b1a022c045008e18a2163c5ff096a0f2435b8c831c42256c0938f1b168d03be01182db0bfe14bc163848d0a1e03ba2b4c4251589143e39586cb0ed63444212895a891b0b1c01182db0e56123416d872b0c8a0f24347882d0c42049c69487250cbe150a163c0230a5e143c163452f8bca008a163c5690a5e2b9c01184b5071a136c011872b1e36011c4ad8f3d058d15a657380230e563784750837115f60114023895b00fe3cf4314452f8f52387a077cc9701de195a287cae70d96378424bc76b0101123632b864d079317fc25a8c650036006402382c6871b1dac3668018858f3b1c660419188421fca095c62503f206dc59f8e7a81df15a47478ae90ad61a4c11980ee81f718a4712862281b71b2c48f40ab884210342874023804600dc2cd80db0e5222ba029c0630ac63a82011c0370e6e008c02980db015616643da832919ca0e3414d81910dad008e01b802315ee25c432a84c306522b4c2cc89bb07921232011c0370f6a008c15b8bc906de0ca41a28ead05360f9416f81e9033602bc1ab4023806e1ed464f8b7f066203ec1d583a9004622c42cc84b90b86172c1e4866103361d0c3a3871b0c5a2e2c095402387520eac1c887b517820a6c18084970b3238ec1b68ebf0032005c1638e231c4e26bc151802303de1d2446a44978a5e263a1e2c4c5159503ee01b82db078a15e45bf88d10d3e1664458823911c2125c07d871f06b2037c3528231846216ac28386638cc627b224bc0370f6a0b6c1e288d10d3e16644588239092e19c439e862d16fe0cc43a1832d0255125e4708abb15ae125a34fc0370e7a18b45bf87b505b60f1419885ff16be3a4c3108afb0e3e125c3a18c11065a19c4095c579009604ac34f8ef682572a5c54e8efb080204aa39ec7b5098a1cfc025871d0e3e18842b184bf1f42370a1e2c0370f6a194c39f871f078912363da86530e7e1c7c38d8b5f1d261cf41a8812711da019446f848c878b0f1431048e1858a2e5a46bc1ef11ab1aa42ba48d18b3a12d245ac35b10e31d243ba8bb718dd212e38f871b0472312a39ec71d1af614f236bca411486292c52281451491042e196819b02151b1e2ef8233105a19b2352c32d1d551a7e33185070b5716ac532466393ce27a40a289e48a5f0f142ef85670cc220b41198f590a5d18363308ea08a6f183412f860889f328dc27a8a2e896b02e409685ff181e01f205cc083010a02e223ec7a70aca2f6c36b8e8f08fa170a24dc3ad0f15124e50c8a21143e391c50b443b80c2017c352441d929226244e18ade86ab126c2a1434d860a248a16dc7a9069909762068d3483ab178c70941b9916a0d5a0b1c25d03c903be1aa8f5a806f1cdc02d8163006e1ca41d684b50d3d00de0b1873700b600dc0dc81d514222f24077895111ca07a40ef868b15ad07560b18a6114da06e45e18a6b0e921b64532803714c61744526897f1e46289c15189f9039a18cc468830303de1bcc40f88c7122208645f4881b18ee1acc14c41b982c600dc5318a6d14ca339456c403782c61cdc02d8bc1083a2f2419481b904221ecc1a281db03b207543b086851d66124c01b807c8373058c39b805b083a27e45368bc114d61d240dc83c5144e13e4470839113be0c2416d441d82c62f0420e873700b6284429b843a8aeb212c3b9440b88161d6a29bc64f0bbe075434286630c163acc4768699075604b40f1443b94da2f04535874903720f14513843b0c420e444fc830305b510ee2ef8a6d14ca299c354872505860b144728457087619c44168bfb024e3d8a0b1c99f02c512d61d6879d069b1b1c70f416382c61cdc02d8ce5096a1ca43ce834d085a1cf44c344b599ca25f40b1c163065212d43d988d6896b058c6fe81630e6e016c5e481db056e0f144198dbe82c7058c39b805b0c9e177c0ea87610d0a198c30588ed0d32103474985370aea140c42c84b511c515d628f88d5096b0eac55d41638e6e016c25a87290f3a0eb4216873d02c6261a25ac73700b606e45e084b514aa24e44da8a51141e295c52d89f714ba28942ba86a9060618dc3a482a317ae) (ReplayFast.packedGroup 6 0x1aac15886e6908f0c0c42344038f7e100c56e484785462ed44238ad4900b0adc1ab45718ae2057223bc2ab100a33421e5c669094619b21dcc6690cde11dc22c40d98e4a0f2c19483d1065a03641a94015877200524d7c32d167900465c980110101268e3548d2093371b3c00b48df86a6237c0a78064931f141c52a434d85460d324c3cde115ce01f226dc4db168d246611d891892f31ad41cc877292c715244e28c6092b71edc61849518bae34e24a2c6731cad24de61f8b9292473ae43338c650896005a481c25f03bd13c62f286c909e2336237bc8f711de237459a86e90dee2a7a42ec5e508ee043c42e48fd9a962522472c71f05b9238e1d5835091c31b2c366801691a30eac00b48b189ba136c03e48af92fe26e449e8a6b14da28ec53386dd14bd217632c862290b31a24260870090af3a4c1d583e0905329742a68a7a8feb29642a68a768d871b0c36080168c57179436087a10e5e304c70084a10c563a7c56347f3884632da3f6c5e51649090e0448a5e835b1d2c42b88a1120a0cec19c85230eba06b41f98463048633ba3e3caa100a62a8a3cdca710c7a27ea3c0ca6713d2142c540463b94a618ec52b4743849e025a39ec713007e00ec280473b94760aac51344fb966a2b3465784fb19e918162c48ed28b57153c3ae456f899638d22a5c1c7001231ac168814119d913c66bc866e84ef1dc413b877486f720a43df81191b5d0ba6394875f0f36214c5b1801685c72f545054255865204c20d8c5df0d1a1d94304847f05d102063b4856f190101fe3d48081008a01fa040c37b0ed213c415b801d1902017c686407f86f61d9c3b4848309e20adc689825500ca0b8c0ac81b118f901f6040807f00fa005a28fc1e905b913c61bd8b18892319cc630437d97221acc248861c813323bc56681ef061623dc3bd86390c321c5417782eb02d6175c30e8cf31046039407388130f7a13c42a5404186fa2bb42d5401b8c9e2ea200bc0190036005c020809911c63acc28185070a3e268c5b78019002e006c30288e31d66141c19689a28e1b19543f646058c0a1cea36bc05f046636aa36ac15b0aed1a5e1c2869715a11afe5a987388d4b0bcc307469f937a02244e9446b8cee11aa306c35b00a50cae5a6832a885b18342168a4c8caf1534456460d885a313a195c32b1b7d170e3958438845f0b0c11745ad94f639cc3e345ab8ed21a5461f45a9946e2a640f78dfa8b37076c0324585839a18f433986768adb1ecc5b8454791d629e4542854714b50df63b3876506fa30fa2b2c14514e912762d480890b5912362418572801b0224006447d8a0a0a1a216c4cb0992297a143c5ab14d9030618982a901810a162ee86470c11091e24e84a90b9507de2658a7a830b0e143d4876682931e9c3b38765002315b40084089850e0a14143859b0112021c367858502ea34f2044c089050e166c3068c1303ee15940a48137143a1c74649871f0e361e5424681850e7507de044860d050e166c0fb4149811210b423e4089850e166c3068089010e1b3c2c281750f0d02263068247050e166c60986d70112362435c878710ba1c6c12b86611dbe14f40a485c684af1a2c4bc8702848f1834143859b0d7e1b5c386869f0e361c7438f8c93091a1a9439e8781048e1b5468a823f030a095c32b86351c72057c353874d0a3a23c447b890110aa23743bd87dd0a0a24f451385c31422125462c8361028e1c1c40388271b0e36ba12bc50519bd0616143859b1a2a064c2468c1307020f841ef8257049e096c6b283271e022b5c05680af0309091e306869f0e7a1e04143859b18261b5c35f848d0e3a324c52a88590326091c55b87d1120a1d0a123c301048e2e123a1c60d0d3e1c74143859b18261b5c044848d10b2345438686a50e9a1c6c3a1854518161d5c4798a0f0ce2294c3c7c1db0c151d0e30682870b36123472488588e7b0a1c2cd848d0fea1812352c6d71be51a7e14388530d4a141434f470d8e1a35a236bc6d70e1b155c143460d8f460a1a2c2c4550d9e0a1c2cd8b071e3e18342a1858517bd1b5e216870d0c091b562828eb28d7f0a1c2cd8cb88d4b1d7c759469f8ebe21621dec731077a1e2a018c6790061195e55b85050b85159638e82870b36159462242879552008c39486c9050e30aa297c96314710b8e7a482e282eb115438d871d02ea19bc297801d047912564978495113d18863d08c148c2f06dc0ff45ff83de087a2e1ca27060e28422d2c11d0679168e39786bf0f421e1a2c3c5e9120514de282897e81ff03fc54d8537151503fe4cd80ff14090f0e36883c2850f2aa401182870f3a2faa143c0230bca1ca42d285a3050d15ae3988c508ad326a410589a48a6f18fc501426394d627b450f8a350626098a297c08508aa38c2287c6470bba14da25ac1d91abd127e5a08738892f286c31d8a16891b0ed4368878c88fb1c3439d43c38e620f0a214c3df1f4a0f8a1e1c3c30f1d0e3645f8b6a869718f457a412b8d22182a07dc79d165d011e366866e808b008c02380450b4a0f0462e40458046193402380fb0b46008c395812b008a10b400b432b86563082095c5e90586006477386d50255011602380fb0b46008c395842d0036179402240fb808e008c214847d069603ec01186450bca0e3423e8023008e10a4395848d0d923882246c04700461b4c78f80810ad2))) (q (q (ReplayFast.packedGroup 6 0x23c4480892f1dc61d5a06ac6710d0a1a3441681350112058426d8019008e00f46d3800d0d2219842d880ab0d1e13242828aa1154625544e68a47152a04dc3548a1d03320e0406a80f90ee2244c48889151122240446e8031125e2b7441a8883024a012420c85011efe038406b8327020d049637386ed0c6e0a5a07cc9cd12aa0224551857b0b2a164c6f087eb092a23fc59a84b314660ad418d818c81ab07b4502404789b61a140238da6817b049403e40478032136c0238fad1529011e00c868d0d0a022426d85b102c2147441681350ce2011c52c8a3914b6297449c89b515622adc35488f10dbe2404616892f1dc5011e26d80890d1a0584055882d026a19c402389351362291c5248a4b156e18d435488f111ee23bc59b890111ba1dec59a875900621ba430e8ca5048a360423240478ce21a14346882d026a1474044816109b60064023800d0d2219842d880ab0d1e02f407c8aa3156e23c448087591c160d6c06a8a2081f319c4342868d0a3a02240b080ab0b62136c00c80bd105a04d4023800d0d22198434786a901f21dcc48989110fa2240455b87591c160d6c50e80d5856a0c6c41985b905be126406a81491ee903e626d8089003219c4342868d0a3a058405585b1017a1aa44168135008e003434886610d1e03e40ba88ff166a1dc42bd8de1026e287415a831b070206362dc8ab905bd05d63ac8e0b06b6287415a8abb1efd03e61cc839b0d522adc31a88f7166e1b7c46e877b0916024430e803f115502f6552899913a22a843328ab70c6a23dc4778b3711ba2cd424587730d420e6c4554047815602f407c8aa5146a3dac155804681f303e44ce8aa30d3e257451b8ab70c6a0aac47888f7008e24043bd8395072612543f586ab0dbe122430e40f981f228cc1558397008d03e63548ab70c6a23c447b88ef0dee2cdc480877b166a023c6c08031125e187465284b31262119205ec0ab126a26c45238a4914962adc31a86a911e223dc4778b370dee24043bd8b351b021d64018861d162e3292055c36318662922023c2eb109a23e455b88d51545006634284db02c2177c055804708aa197c32c80bd0031031656b89d6803300640fc80890c021c7c0df81d91ea902f6023865901561a44330882d0bbe06342ce80c50e3a18040d78647178a0f24311404781561a4433081610bbe011c05e866f1af203e4042859902ea3a4207cc0191756180205ec0ab0d96219c00c4047846e011a055c0bd015601f205ec691105a136c346868502c21a3c33885df024a198426e853d0b3a02242bd85b30e3e1ccc43880d5017a20cc07c48719aee262c4388505143a2a8c5238987146521c651c8a0f14ba10d4438498b942229b45138a3b130f0e5c438c36110e116ce04484dd1f561c9a26dc02308931ed46114161808a02242d98161155216742cc882d024e1a44330801709b61a342bd84491aed136e26d8f1b0a8122d60448f0c89b7303c75e8b06889319c422b865f058a0d641ab839111690586416812702c2262c48c4161905a049c26d82c50d221a344c3844900fa0bcc0ac84dd02c111264c38f1f08aa150c0a7812f00ca112403e42c585860b12575c19b0b89036e06d80169037120c1ef83dd02aa096c03244f18bca23d427841bb8e361c8c17d81bb171d12c606b84b08efb103403e476384fe3ab228bc517122506766e7819d004629d20cec32d1b9e2a4c4c88aeb14621d8c1518c07153e1d3c0ce8a0305361d1c1818a8b0c5a299c2e881cd09a21c6444e8ae9168a39fc14c419d8f6a067214cc63303de207c42488c7122208640b6881b06fa0a6210ec1ef060618cc10e434586de2e9c1a28ead07c91d8e3b18653098a06723b1c32d180e2a7c533858b15d628c46e78a9314362a2c2e88185153a1d8c21782b706de1a7428e8aef03d21df4581476385560e5c3b18a6696070dbc40288e302652bbe2228a45045a132c52b4aeb96fe0672574c2a3039a355a573c3ad07bd2b8e326874695b31cac6f34289851208124b0c39712c1242614f82531211198e33189ee95af00d44ed4ad38d9e1b4400b4ad193f6132c4fb40f58caa03d23b2ca2709a228a221ac43514b903d63438764808703d402141f783ee29724c7c98f13cd1e963958a19054637523b2c7a50eca1d9c5688bbf0f4a0f3c3a34ad18f4a2d0c3b34acb94ca162c53941a1834229c24d5c7290f3a37fa34cc3b7002d16f60cd87b707c91356328869882a70ad41d9873105ee054c2d08eb7040206bc70841538e620ecc5a482b5053a13541fb89ab07ba16f40a98cc7172a240c6ef4705853a0ed41f143d38e0a0f4c38048df89060bcc46f49938a9a27da127c2bd07b6264c127835093270af404b827b06a124de0cd8d4c87ef0a7476842618e622e043af826085730ae41fb476983de15d2246c769091a1d9a0c2c7a9070a33ec0c28c810d2a264a130c59f002d02063d380808293115c03e4081829224dc1308080881f103c0324ac5865237d2561c7651a461d9a15dc2b9057601f255dc0d7063a0b7a55cc0d500f916862cf85a083ab137c0ea4aab895212721fbc2b7057639c41fb807c8037177c00d4aa787be0f9413f80969327056419489928b43168400b42c5858a01f2543c4a50302005a451c7b11145285e1a484a30cd11af635d86bd002d271e1af860e938b27143ab42b18c5e) (ReplayFast.packedGroup 6 0x23b43048a170cd9195e1a188650cad0d0e329807f068601fc251c6530bbe35bc346835f0c120d24208840d010e346c251477d8e5a26ba2d6c3a705b50e361c6849083230ad40c882ba871b0e3448240118022349a213c08d036909f655c8f6083ef064c42b40118f6a112454c8427152217443be8655153e09f45108b77146e0044552867316ea0ca438f8a6d068a06d405582ab004629740fb8a7b0b5a15343fd89050eba22ec1ad89cf16d50d165ba871f06522f241b7834503d23d84402819b015d05ee0bd801c84fb1df432a855716fe28dc54f84271522112454c8a09154a09f43c5477d88922a6412a81311442184c3c0833100821df43c5caa505923bdc213c7b5084d1e063c0855715491e060da8a3714120b243bc8427152209f454f877d8caa228a0abc4c5065a066c1f183df1db20964032815b02ae173421883f08ef31ed404644a38cd219b425184588ed315342c580528adb15b4377476399961d166118dc28def021c04185ae8dbf0cb43a246ad86522c02332c665152d1a8e3228ce08d331adc334456b8ad606e429e85410942005a2b5c12d15fd0ece1d9832103360f641ef8259012e252c2b54103819e0024081407b934601ec5c346598e9e1abc2c78b368caf023402281b480831e9c02045f58aa21f8a128c6ad04a10a361468f308b671e1c2b585a08ae31db4046456d921a3482298c55118f514b62d0878689ef1e8429643af875e0ec400b44f1856a1a8a26ec7b707020f7c1ee8199053e0192259c5a10f1905e632584bb0e0102d605a8179003902d605a8179026512b65c886b316450c1e18382a302d91266151830706d231cc35f448b8fda095c6bc44898f4e308a098c323026106d60da8a3882ff0c8c61040f782fe03da0daccff036911965fb88c2836b28fc22481b4885f164c5b443638c6e2b5438a88c8836b06d41b18653098a340200dc1c10035100e3278b1286c706d45218a3900460d8c2018a490f3a1ca45ba81750ada38ca201c5571a010d8e51e84cb149633545258a410ba225c4522842f0c5e1aa452487a9030a342c5118e390f9e27d20e3c1c706c6081a1ecc19b06420f8a1e8c557149202ac044898087930fa44368ade87870aa406382d486c71c3c38987170de50d1e28485f70bea071c20142eb8f463272160c1db082220ca158c71510390a5e2e882b084c31b24278425d8ea225e211bc2b51575005615e8014824714c445840dd857e037203ec12300f904a6094807c81a3034403e40d381a601f2097c12f00f902c6058807c81bb0b0403e40b7816e01f204dc09b00f9007e00f80dc8267007c099401d803a04ca07bc01d01ed07e64c989fa82c3021c041849d078504fe3d1813795c20982065c19d0f0103161628bac80b7366402d40bb833a27a202dc68d0032058473981370d0a19c405d80c5027e19c43428019026e1a340b08e730176031402d86530f6a131414d8301008e032c0fc8a29144a097451741f9854608dc0fc8a4d14ca09762a686a9115908de4fd88d714e507e65f689131222024c4808e5705fd04fe54c8a2114f6282451b8a5d0a9a0a8c1818757027e2b52065ca130f82195c50740c5954a287c54b8a35140e199411b40bb8722058409b86530176032c21a80c5098a1de2065c68f0bbe3a4c57d825d03f1031605d86530722058409b86850196097421a8dbf0f6a1d1c3fe80c50a0e3a5212ec71f105a1a3c2ef8e9315f60d4c69a81230ef9032e329868d0d0a19c42ef88fb0e7e0f443da808d01962bec0fcc1f9175902ee09b8019105a1a342ef80ba8197032c51f40bb8e3a26dc059865309be34d4206807d0176091632988fb0e7e0f641e887b50ae108de15183030ed107e612e82c4832f1e7439488530f0e1e2c367869882eb1e7458e41618f3a1ca46b54137826e194c21c41378e3e1a44416868f0d0a0ca46c8871f02a20e0441981250f6a36fa092c3e50ec60f7a02dc7ab0a8e2ee2023c19d068d006600c805b006e016c02380f98652317a06ac39107bd011e00c80d501f225b433886850d1a02240b0801901f2011c09280cb9e4e04dc5258a5d13de2824510830f01961f5209bcf4b0a220312092ca3f142a2a144f18a5101961f541808c5e81f30354023868502c2373c0448f1681ab1cdc02dc0191551011e0448685003205844af801902c2016a00cc4db0d0a369c02384db01120064006868d0d2219840b080ab105a04d4347867101aa2a844ca8aa312aa27345238a59152a29a409b86a9099228741c08125140a052407c87711222245448b890111ba24bc374820d0ef600c43ab87e30c3a1864275841719e62b743e1841909ee1c5455f81130fd10526350829318c5049631b8a0481ab011c26d80190d1a058441686910d1e3eb404486610156147445a85b10ce2049406a8d68824b1aa431a890711fe237459a86e70ee23dfc256857b032d03566f986710eae1aa431a892f1c1603542ae8467141e22cc51282b510663dfa06ac13501aa230409285051369049628288a481ab29345088f45106627e415a8c70808f136c04480190d1a1a142d881610156147441681350ce2011c01e8da7024a0354535893d14da26e45348a6514762adc31a86a911e223dc4778b371202237459a848b006224bc6878772824b02ac52c8a3914b6297449c89b514aa2ac455b86a90dbe)) (q (ReplayFast.packedGroup 6 0x20fc152800b04de0b5c27280c7003622740fc833a8423040c48080eb0db2382c339874d0f920d843ad885504b20c1452e800b04de04f43a0821103462cac415426f8056240470586730e9a0d843ad846f0f920f9c42a82a50f961f9c05d880d103220bc44e81d1042202a4137430584b200ac4808e0b0ce61d341b0875b08de1f241f38855107e0a9438384950fce201c41388190422006c169831103a20024137c1a31e69006e480874d0e0e0d843ad8e0b10aa0a9427280c7113a04740b3801a84b30d8441f8449185d07e61cc839b1132169200dc9a70dca006c44c410392021d341b0801301d61b643ad8e0b08de1f241f38855107e0a9428e8b610aa21fd452e893912f61f2c3f387e3100220bc00581a7185e0b5c1898102834f24043a683610eb61544705846f07ce215415281f9034d09066d189a684231d341b082a506761d041378da2834f02ec44e415b8f46214c32740eb802603ac10887a310aa24043a683610eaa0cc40d3813f14660c144f5815b076a1e542d086cf091619c43ae8545129d056e18087a30592066c1f183df04b20e3c0ad8241067b16842e3424195c228cc1818a04834f03ac10887a30026088c54a8137034d088e3d1872f0d9214b20d3c83f161e022400980eb14ee29a4268874d054a22740d38a3309ae2a6c4aa899507ce225442a890106c22544111875d049619e41bd8cef06761814292422381d6004c04487f481d708443d184d701120f9c44a8855107e24043a68361054a112458f8b0f01d616845c08c130c9e1c6c2b0899114ea28c45498a6712a2134444e81a70ba22a2c11186cf0f1a0e4424589a70dca19c412085ab19dd088e53a84d1132207043a680170326255c3ae86710496183c1bd83490cda088c19c833d1da633bc2c484410a45193e3d1852d0ebe266a2b0c83f054a2c7c3a689010f920f9c1b0875b1c1611bc55e8059114e08442d880890c9e158432ec50514bd193e3a689010f920d843ad8e0b08de0f9c41f82a5163e2af43f3882f0f962004169801310aa2d8408180fd1efd03ae043883f06c20a943a689010422112416987a30da2214c38d875b09d6135c044885512021d341b082a51c1619c407583490cba295c3398a5289af2404705867109ad191638285a08a43174453144e7932a255456044db802620fc53b89fb190e29c226bc2110f3e215435c848b0966131e2618cc689170e441da89a70b42088c6c5878684230224480821088930c4403641f98a42135c0d1874081d719ac33382230e362fc419c40bb8496205c075401386c2004c00882e9011224043a687550a8e1d6a00dc0710239004e41f890106c20a94164801b00461cac0fc844901762cec53e85dd1c1619c400981c105ae26dc3bf40bb83f224047c0848b0f6624040fc8f810916006c01185e50175122e3aa8f1d181502ee1528361107e006c011844912023e0405d872b0662382c33886b70915112600d80230e561db448083311c1619c42248f8114ae179435b87b30c92122e2458668889324041b08e0b0ce2008c41f82c90662294c32285dd0c160704617830115b21ecc7a540bb8c9202ec0c48a0283f3136c00dc901042211241f3883f12020d8415281f90036293c5388a730422131c4f0818913f5131e3da8941149e1d3468584c51452193c21684c714e908463aa85471815006e0fc883f05920cc42738a530cc6193c1088a2512c2294426289dd060a006a331c76d1e95139e480836116c107e6480836103f229545b08a7283f31d341b082a5028a174444e81f9149e2b4441f88bd039a18cc27382d683f324042658a5718161ecc2658855107e1d341b08755054a0b2419885470a420cec1c8828103f2055c617830f13b917c62f286988037006c58743e787ce26d2296c8530a59100e2ef801287cf240460585550a9a26fc4de869f07ce2734011872b0be2270c20180348be320fc4d2890f060626b4326813081d717c407545a78aa21afa2b2c29d0f6e066c2de83e305e63b0a236c06300be15da0b4cadd08c611b40b484ee887310e404480108a13319400b4439916a2a8a1a5c01114120c44551434580222a8a1a1c12d0f050c961f58446855f2cc4378400d8c8e003213ec5d5055e1fea12ac73303fa3e1c17c4245875e2e320d0c5d3023233bc2848441157d0616288866281f3031400880f90f6a112412a8b7f00460614216834501b215e414381b5048a0684565858b0aca29e2122c4f9055600441cb8287048a09f45478a970cca169a13ec2ab0c5a32bc1168913122222fc4488079120222545b2873d04fa270c5388a89092a153429286a918b2254408c87bc84fb05143398edb1859091628380ba81f303140c280f883b730b44e288ff10d214943398c2d11fe2cd448288890ee21dd413b86af02ce2afc43d81db08be101422341db869613bc04f850881f3076c32680c501f1076e062818508721cac07c41d58a060a1a07cc579064a0a1a06cce73008a02aa062c0d9018a008c02287790369031606280d98bbe194c19485b901f2016c305860903b6104420682b9070209f403240c58f161cac2ef83430ca61de40da865703aa20b469a840d018a01f439f8c5f01b209123bcc77918451e2e329805b0cad1e065db8e568caf177c32b468d991a293232bc7810c150d0e32983430cae177c6b7868d0f03) (q (ReplayFast.packedGroup 6 0x18f40c485e5011e022c46d88d910420f9c105821b13620c0418181e7135a0bf41d787d68027004c0c485e5025603bc09189cd0032182c0878253105a18941b98d78824702f44e489a903121794091412b817a272400989a90312179404780910e56182c4e6867106221904157892081df02f44e489a9031217940778019139a048e1888641124204ac47b81e711ba05dc3124019817a2724009803313a206242f2808f0122048c30586a70ce200644de86ed11b224046308b4f137d04ae047808b0622250a091c01303121794305801910ba19ba077c1890bca043c0778624821f004c0c485e5191d03be2f2818901de004c0db81ff024608cc390810f0d96196c71286110252047c207410f8bca188c087882d00fa047c2128016821f184433383f508e604bc0874123836e04ac11e40bd802602f432189c2817b058c05e89a90bde048c39589cd0c7e0c440618b2d0ad1048e0c485e50fda03bc0db81ff006627440c487ed03ce048c40f83e71362208c47b83a70e42030c4e6804506461ecc5b381af829a02d20b1c0bd002626a4035806900ce0144026804f0c861074129835b0312058c3f68d79031200cc4e8835b02c61fb40f38123104623dc40f89010186273402289bd16c226d2061c3110185058e0e681b2817b1adc4d4803313a206242f2806b00d2019c028804d009e06a420e81cd02c602f41ad81af0246079c3f681b38e561ccc4e689ad0c7e31020d7c81f07ce26c41b987f682c7013c028806700d201ac02681890352107401989d10e3e13cc3f68ac707f6079c16281231362006c40f40bd809e0144033806900d601340c481a9083a1adc4d4803313a2179405e81e70246207c44a83e713620d5c563810d087e19a46418163024e1cbc4de8e7313a626e4268858b0a51058e641812710b9048e0e6808f0116085c188830f139a25c44d040bd809e0144033806900d601340c481a9083a1adc009803313a226a42f287ed0c4e06fc38e872b0e5e1ccc3348ac7139a274c66b86710d12320c08783fb0c7e1d245fc80bd01d615142b589b0802726a42f2806b00d2019c028804d009e07044768123083a07840f28163036606bc12f80130d322722009c03313a206242f2808f012219cc31e805d139a1cac31282fd0d4e1b34375801711b2004c47189b083531a142f8412391da26a40c481230352067c4e441a9935223b409181c1006627440c485e5011e024402e89cd0e5634d43518d33036619c431282fd0d4e1b243668011002e1bb446c8901002631bc4d8835b11c5048e0e086070be2272402e89cd0246022406241238bca19a433686cb06910176188864102462482019c18900ba270c0d887a900662732091cb2d136500ce019841280bb062402e89cd0e562f342ab832d136a26fc28889a080bb01744e4863d0bde023c048812303521ce447b88dd10461bc42b48671162106a618a830b062226844d689a909620e1464041238bde17943d781a906020c541858311134226b44d484b1056a1ccc1c286931d0e1c9c16e812303d215cc23a866c83531cdc02e89c90c7a17bc0c485e5011e022c39c88f711ba208c3ee85691366087c35383850382079c3128f9d11c901760c487ad0bca1adc34386670e0211c45a1805c834f26e40d1c50313690626439864d139905de35387dc826b21cc4e6411d930634844bf41038bbe1e3a075c01b062206a205dc2b51b6502a60c985c10d7a3c3a051c3270b790256119835680e3297400889648037004c075800b154620fc1b082a506960b4c0818a091a8a321c015801b07ce24043a68e0b07da1d6a005c01b0422002c081802b07ce2154480874d06c2382c3ad824b08de02a404a89a70346375c4808e0b0e9a0d843ad846f0206092c01583e70fc6004c4ca82a50176069c038889c812b040c01589011c161d341b0875b08de092c1f3800b042202a43e588511002004c07e883f054a0e5c04a80bb06320b4c44e84e5014502a6009801b1536215441f874d06c21d5415282c9066204d42ad813d157a2a0c19d83010f6e066c1c8842880e3040c4808e0b04961d341b0875b08de0f9c01587e7105e1f2c4068855054a36bc054811d00e2059c120400b8036004c0bb8a9b132227a400582590a262404705874d06c21d6c2378103049600ac1f3883f054a0c4c63a8515114905de0c480eb02ed0626081801b00260f9c3a68361054a07e4108826f13d624040e081cd151a20fc0c4830f044a31d40e48c670eba153c53b8685080507260e68a8d039226542d8802b0382240449f8305114a09d43ae430592a2190c54a426f80262814108c06d02062404705824b0e9a0d843ad846f0056006c1f3883f04dd07e62d881030056006c1f3883f12021d341b082111c161d6c237824b03f209be6438311157a09d20fcc1f913a9096608189011c16092c3a683610eb611bc01583e7034e17d20fcc1031202382c125874d06c21d6c237802b07ce20fc15283130a2631d40fc88a50fc601bc0d34211802628140098103039a194454641f982062404705824b0e9a0d843ad846f0c5a00ac00983e7107e0a941898c750e7222946db809512d6343a081c83f054a0d8416b89010e9a1d6c275883f06c230bc224801314b1006e48083e7002608444aa80eb0db2296424a8827100e1d343838aa302060d843ad8e0b10aa) (ReplayFast.packedGroup 6 0x4c21686bf0eae015449c868d149e3a1409d852480ab004c00186bf0a0a24f452f8a671d0a378c09d8055042900ee01f80a500c600340cd804d064e00ec553810f06de023a01dc327001a00fc05284bf015600ec64e84750906066c23c85cb00c602441e98433048e1adc1fe8cb3004239c2048c0ab064e024401f80a5097e32740cd85cb08ea120c03181bd0d7a1be40c183e281570c9c048803f014a12fc0cd85cb193a120c031800d0e6e0dbc1ef83ab002e12a40bc87010e6a19441b78327088a077c26f8996807f1ebc01f40a5870200340cd804d064e02942618d4d007611b415b8832814b0e04193810f11e2240404782b7116e02ac0528a4d14be299c53580bd928a298a055ce7314f62a9452e8a9f1522153447940a58a0a043c4778b351ce61a342bc87710eea1a9c1c885e518960f6c11c8742811f23bc59a88af09fe141421a8bed149d00360cd800d011e0e0460684cd0b6210ac026810f11de2cd456680bd0156029421c8c430e7605b205ec19b001a02f4026842b0b62023c2668381181a047400b84b90b8a198419388b7023e048c299812b08461b2c651412b88fa15e2091c22f11620d54069411f856e0b9408381e91dba0d5a08ec38102be029415b8342814b043c47788f1015637cc0098003159a2cd442a851d064e0aac21c8cf512560e5c0528e16817b066c006808f07023034215804d064e066c0478381017a13342d880ab0872004c0018327070202f4132810f11de2b3459a88f110aa14746f982ab19ea385c1cb816d014b03845b6802f020e1f9403b84fb01ae203441787fb00ca06ac11f822906720cfc09d80a4801b00342ab8d68801b0c9c2cc859d002e02440cd857b0856013439b84390e92043c47888ef12022cd465787710d4e04741ad838106de31bc716800d1875047605e8df2821f043c4fc892114cd043e282873901df27dc3208a56817b0ea46d8827b07b502460cd84c30aca353201fc385064e066c01f408f897e158c2e2408b8026000c2a684cb0e9219cc0ed406f8f46066c3228442809b01b4185842a807f0e2c3b3803d87ca096c553403b83361edc6a68ed70aca0f7c2d08f3b030616ba01cc2bb0319001e3998bcf0d863aba001c97b000614dc4ca40058f4601341d9400380062634326872b169e25fc4c28003131a193439586df011d000e4bf803d000626745dd80050f32264431b896a800b2eec001899d0e5200e439f4003977600fc048898309a200ec2c5850111261dec4488913111e2254480874f00de001c0028003123602f44c2808b132203d44cc85490a4614940778c610eb619fc33e813b102103be048898309a200ec01f858b0a02224448988930ef602f44c2808b132203d44cc888f112a240448d8122817b00fc048898309a200ec2c585011122244c08e8091007a00e430986a70d52264405e89890c6625aa05ec7b10bbe016c3b08701097a0d24333403d8122260c26880390c2600f401d891b007e02f44ca80ef1332043c280888f1126240444a877b1712186c30e89890b9e1a9c02d811f133a1aa44c88123130a1ec44b4412380261d2c2a48c610eb6148c292824d08c604ec13a411f8e960ba44c286670a923b02087c58b0afa0044174898481df02f44ca80ef01ea2644048898309a200ec01f87a70f2226746698517134503be05e89950122260c2688039007a00ec01f81b113122e24466883b0e7e1404394858b133902f629b897a81232eec3098022811f142c4b3408b807a00fc3548e1d0c3d00e65828995007219544c840398116262401c896f160a2654047898505d226740a280811331023e01f803d0c5a022c4c48b890ef62454466883b160a2654309803b011e14042be80231305023e38784d113060224604899c81172c14329899480732c144ca862d007a00fc4c48b89118e233c45e8825011626444c4862d007225ac4058bb5061e0874339896712e61df44cc408b931218b401c896b10160c3c10e87b31b090156009858f0b221ce447889011cae2d84126854d09962254443874b157e21ec0458055028204ec27783250a4d022e009880909962254443816880fb192c5e3827f16a901ae2818a4e80d30f444c0875314f1019e11d82330252047c22680648027004c4d2405d86ea1c7c70f88df0ecd014603e8064809f0af4744404d8636054c5c085a103360fda009c013026900ce39882b51c31004e00981a7137d004e4dc82e913a600cc4e88013004626f40338069009e01ac02680511a7603d44e486a90c6e023c048856c806700cc02e89a91372022c17480f88117068c4df405d8066272404589c30ca6019c034804f00d6013402880131a7618dc05e81c101de236c410805d1b3226b2077c9c9011e024463386f0817b00cc4e4808b1386194c164806700d2013c035804d00a2004c69d8637011e024405e882111b61bc437786710d52274c0448656817b01744d989ad06020f52045c06700d2013c035804d00a2004c69d8637011e02440e6867316d61a6c378405d80ce01a4027806b009a01440098d3b011e022c18185fe806725c44d089b90a0e26d200cc1d703b9004e0c480130b8604d2009c03313a2023c035806900ce01440268091009e02f44e48013083a19cc31e86f1006627444d480bd1392013c028806700d201ac0268013083a073402e89cd0e56))))) (q (q (q (ReplayFast.packedGroup 6 0x284c1508a6f13f609fc53882eb05f628a40fb8671020a0e4442382be820b0bec17582a114de1ec40fb8c830332041402e87c507c20a4437e82190fda29ca0fbc2db03ee0ea411c8b9e85b70a8453782eb0f621af435b83ab032629cc1f08291043107de17582a114de1ec40fb8291057e08661718a1313f60bec514830305460a8453782eb05b609fc53881cd056217440f78219103e1bcc52741f79e1e12f426081f7002d0bee1508a6f05d61ec40d7c05d06462d9c1d381af0e410bae1508a6f056629e413f8a7114ea1ed40088145184629ca171c2a114de017446542db93f609fc5388633057f2d3453942b38542010453742b1802239cc0208cd4855f1abc0c542a199c6293a14dc39d071109fe13f879d01890a661748d068377178c2ee81ba84ff01746b5427b856e254a041c08701061272137c557155109866098beb075a1e5425084a504c103de15f80f684d707a433741bb8bc203c40dd425b8bca1b2c33742538bca372a0b8c59b1e09042e2ef89c6821312043038f0481bf1aa447b88ef11ba2cd46c086e88197367c0dc40a581aa1fea040ca8314d22e0c2be808914ed01fe66b8a0502e228ca035c1d9088901a638a88ef159a0c2c04c81c918f2062202ec72900ba1cac034807f12e201aa03fc0c5050d01ae03489df01be29842888a4c80d3037c4cf80df00ba1ca439580690bde25f2034c72901be0314150405d8e52020406f8cd300d20044396872b01ea0174388871505460aac0da807f0f4a284450a87c10ee2244c03c850b13ae1ea419687470c5a300202ec0810e52004402e874f14be037c035826a80bb0204216805d0f5203d406f80810e520044395871b02121a9c67d80a506ea0b6c36b83a9091a025c0aa80cb07ca1aa4196898f14c9029606f87290102334c0348011036a08b404080df0f5201740848d250e52334c008872d0e56094c3548a5502160292129c0f50eaa2a4c2e8825a8217042c02ec7a900d21ca40088391072e01740da41098e52020406f8cd3002238fc3bb810b0e560424118cc6d14a904263d4810882171ea408581099ae21ea404080df0e3608c45618c690ece2be41af810884631cac02d410b8f52037c034872b19f6055c08583291622251c349410b8216336a0abc52114c9042e499891301260c0c56a876e81bf155c06f41098e3611fc35240df84de1ca404087b50e3608c419684c5033625c414d80df086232742e5846d0dee2a9c04b81390daa0f8c76c8475068219b206fc23112e2066c196826f0f6a1cb438f810b07e2042406f815707c6023c1ac423184f61ca4395804b04a6031411842538f6a19542618af70e1a094c1e284a507ae172a13dc27f04f609bc39480811ce61ed4216806900221cb43958a4d141e0a8c181829905fe212444e85d1018a294a14cc32d12e20a6c57e427f93ee1ed439480110e5627e4503850713aa0cb44b8829b04a2011a13dc72901021cac5008a7300222954532850713ce13141968a97159625343298af7008e09d60458a8884df1ca412fc32915ee03e212dca8b01ea2a3a12cc1790281094e3d8865509861c3438484a70e890946500814513fd004e00984e68343004c67340038006004c0d0402f8006004c017424d8006004c128424b8026000c1a3424780060a62120c00300262ec211fc01300060f2211ec0130a9506b60018013035902660018013013108be0018013113508960098494843f004c492421d8006134a10dc0130fc1085e009836a8423000c0098cee8417000c48541f98026000c36e41e58006004c66e41e18026217a0edc013113d075e001835c8393000c15841bf8026204a0d9c00300261b820d8c0130006343a0d5c0131149069e00184ae801f000c00741a380061efa0cac0030f85063600187bc8317000c0098abe8313000c00987ee82f3004c00187ea82ef000c00987cc80ef000c009807682d3004c3e5416380261f9a02cc01300b1054e00987e2829b004c56e414180261f7a09ac0131a6d04ae001801310c50206395802280d31cb40958a3519ca1cb409a812b146a128c396812b146a03d45138729002228a42c5872b026a06d403489110eca375451685d105c61cb40958a350282020451541418e5a1bfc51341358e5a04ac51a8a2700821bfc515412b8e5200443aa872d1baa04ac06284f482571cb45138a250a0e25c44ec412386de238a08fc003056503de17d80f705ed047639886b90b6503be0be8aaa81ab3e6c52340a59f1a2a62034c751031501363d08704807f0aec052403d81aa1dd201dcea500c90036193800d011201341c2803f0f2e00ec2468767032a00f2026c04d001a1cdc0348aa881571e84044832706de0adc5a583ad00aa05340c78133003a029606982de811f09ec3a1406981120c9c0cd87a300de0154087808f00d223c41ad8381120212fc17585450eb635a2047c089154e049401e83df08da3d7419e405586de2b9a01dc7ad0d2e1a74246400d955a10ac026819b001a00fc052806308b612fc01d87b701562bac2bd86f7012e39cc19382c9021e23bc0478b3506620dbc6b483db00aa0e443ba882880ab043c4778b3511e222544808054815700ec3db803f014a116c006842b009a0b2439b8545021e23c4477808f1202225459a83311aee015602a80910a0a03ba048c9f90c82299a02ace731e1a) (ReplayFast.packedGroup 6 0x560228299002a0684198805d00b601ec007874b127229444fb80b701de294c05a8a0f05020a8c18181b314ae380400882bf06d20d9c12388bd120225446da855900b21022077c0c5016e184c07782fc816f016c03d800f06da295205ac045056e0dbc5e48f6103d220141a88123015e052c099817b01a5016e63486930f52387c57681550d2a03d4553832d1b7d005602e804504ee065c2d6807b001e0af4191804f16ce005407885eb02fe02d458d87b300b615e200ac05d0b5a01ec007832316ce013c1d3804504ee065c008868d085a0a643a582bd05ce0cc461c8721002a0d641ad820115e6074c05b808f1cc205cc1f187b50a8e059c47f875a84ef137c6dc4275836a291a050c5ed1c0900d6050803484db178c2ee871b01e20c745c742678f122be4578419d8d721e4c3438bd9033a1e24747837f0e362be465d425185520652127c6190c3a175c20d424386de0adc63e422586360ad417b411d8f3e0472109c2390bbe312a102c321049d07de19082bd04a907ce0c183c680cf130c328870080a308e41198067002e112c229805083ab0ea446841c38cfa05320dfc4bf193906de3508179044906be07381be834f17640ca41a581321aac03441a1944a003c0828be1145506761e083bf002e1b1434381a115ca12840ce866a83431a1c38d8669033b0d043b3418583360c741b783a707be1edc1274175876a0edc0ba801703320f3425e8c8309ed05d61da83b7002e12f43cf85a10b95055e18d84c1097a0ebc26e409d8bd2179c0698586808f1e045f64035813a0bb2007c00f05d20314007805d05f600d201bc6550f62130c4b889bb00961d8a01ac755001e0ba407c80370f6a011c0da8035002100de00782e90eaa01140ab80f90f6a05d40238b7f006d011e1748c23092500de00782e903ee15340088047006e241461686730f7500de2a684cb1112210401b87bb030a162c4ef89f9144e07341a64185811627e428389d482eb09b4007415780ba0bea06cc203040a0a24145876a816b017419183a7035e0be417b8373016a303c00a8200806f00b401484ee801f061402e800f069e36fa007cdbf006e02244cf817501b207dc0e1819d0a06289c532893d14c6055c3a584cb0aaa1244339862f071a24144838e3515ea069403c88dd04ce0ab42028407001e068c14b887d031616042238962830b05d406c8037011207dc3a584cb03861d540c281a10db2140c5138a110486055c33a41a19b7e25c40ce418582ea0bf401b4175806e193410980d982ea00de06c8f23006d059e59a88690eea1dc413b85230a4a059c247824081b303640e18755018a075206cc64d03e600de01b81c3133e004401181f70afe1d5406c8555018a03e427c84930546061407e819d04a20c0c0db81450d5207bc5fd894900a61dc42ba867b0cf20da448b839d073e06840d38814836f253413a41858eaa061201bc64d038600443aa80d90aaa017401b899f01f217941688045036e108c21082830ee218543538625077208e40ff428383860044062899f01f20b4402281f7122236fc480819d092233da0dbc5e511a6188c31482c3036e1a9c3658e250c1a238a0e1c1c3018a0a0c0e182db05fb02243c542db8386194c10981c30ca632fc6df4283838601741a783f883870b6c141864d133e1d546fe81c285b70a0c326802303ee132c53e8a7f0ba223ac4cf8755038627f43168a810ce6154c50a82db15d228aa141c99f150229f433985530eaa0a0c0118a7f038607dc2e8862f09960bf451586ad142a2ba44fe42fd91d601745cd82db933e2a043398553142a0bf4482875d06c20b6a17eca15117e2ed44fe42db832e06d2141cdcf07f1084e02e8282832f26ac3ce805d06460ef40278b67095238a2082c55700f701ec02e82fb1a5d01ee03d8045032e03e4793407b94d6296c28c8213032e2a7416d8aa5020a29ac5478dcf00f62a5a109ca5b04261ed4696421383ce0cb40cb80f9143e281c55282131ba2036416d8a8f00ba2b8c4228a970cca17440f78a3505ee013c1c888c5036904a6094835283d71ac40f5857485f71ec45b842eb841617e2171c04900b2221216dc19701890a0e04485e50d921894311842308420ee41418616832f0ba45428a6b180e0cb47d340378af6065c0088cd3008a0b442bd8197006e334a168c571036900de01b8089065603e210fc8f111de2544566821e85671ae43108e6d0f0d0ac63e08d20852b058c0a688390fb60a52150c3110541090e5358a6314ce0a1c2488242854318fc0e6849e853307dc53b865d149d086642584b283ef041452f8299149d03be3ce82e900ba2d2c24d80ef135504161508a6f00ba232c08241498d620522082c1f714f20a845378105036a27ec13f8a1309b60a94424821914ea09b44f0830f020a06d41508a6f002227ec5bf8b4d1b2509b602e826c843304140da80110db200d20fbc2a10aae29ba082c10506b627ec13f8a7105c6284c0e682b314f20a84537801100ba1ed41b881f714ea1e6c339846b06020c3c18189e11452013c1d38ea907b107de08283731d260a8453787b506b60b8c50982b314f20ac400889fb04fe29c402e86d903ee0f3c10c885909b2192453982bf053a08040278a28857f0734151830305a2239c41f867f048d08663da86f90e8d07de34484c10f6a1954385410585c6)) (q (ReplayFast.packedGroup 6 0xb8e17b82e286eb09bc242436d8a0e02321b5c12700c90d76147801685c70b8c377432584da0c92128c2a704a10d660e68104825f04bc09686bc856328841588a10865b072c45c42c3858619ba163c2c704b50ace159832c81ef07ec07b4035806a033a19bc717066e14921abc0f504ea0354720402180421364583806105850d562ef85ed193502a6141831d07020a7c34580a907c90d4e137866c86a315342b742ad86de0ce463281d5002e04b45ff412f824e0ab426c812e855b09dc2f5866683c708cc7ad81d5055a078a0ebc29b0ee2075c3b9434f8012046a1a6c58b016d0d2e0cd831d057e09bc74980d100c90afe7c98da9002e09b414782be869309fc16d8da9065d0d1e03a8596814331942f280a10cce09fc13b826f03aa005c1a1ce9300b90abe35882ae867317943658338868303a40738012867b38d426880b681a3049c48c815d04da034413b8298867709b415c433984fe199a197c31d04da0ba2196c28b057d0cae31b863502090ca60cd8122864b04bc15c432380c6017c168431d85060a240324319897a0a2c2e44315825a0a3c1a9872505710c462618c18861713544748ece860b0834377412183de048200ec133003a034a181c30f01190bfe28180b685fb0afc7b68298822f045c088825885f70c740224197813227c203ec54d099637a2034ccfd027e27c404e819705f6003c03487a30c722864261807d0b423ada17dc2fd044605fa0cbc09d076a0edc72782fb1f2201a4026817f032e1cbc3698e9085f70ed42d082fa85fb003c03442fb9c9e087e25c89c080d3013402c8a11141624b450d82fb02ce01a40118391075a393c71c8487043e088c50c42fb8e720272034c5571422282c3d1809d125a27c4034878d0d4e026462e8a1880d327c40078a0b0f4616840348beb143101a601188ef159a027449681ef01321a9c355815b1096283470d84fd01d201a217cc4cb10ee2d82022c5dd00890bde37484690ddd0ba6145827f057d06b638a81ac8007045c0014001854e0002102c3a7040908b62f0822c85b7017c36342d18a3a15da00ec51d003904ce28e8132858b147426f42c38a3a116214cc54105310afe29d8298857314f414c412f825e0a62159c45105310ab62998298824f049c14c412d825a0a6214bc53905310a3e2ce82988517166414c42898ace0a62141c563053109fe22a829884ef115c14c426f889e0a62136c8b10531099e3aa80230eb508f63aa802311e50006000823c83d70e740f5424b9a96092a131c74b138906be07481ae800f192c00342618bca248a12fc2630171091e3e980f8845f1e8c1d940db8bca036a016c02d045d08b615d826c83ef0ebc0fb4203863613c20fac2f31035074e39182b8836b1ccc72141b38d821fca048c091016d068621580f482071a44081419d8c7602d20cbc497013905fe559809c82f714fc14c41758a860a620b9c6350c3101fe3a88774801732bc0058910801f003c03f40ff801e03fa0b3c00f04dd029600780a482ab003c13040d5801e0352009c00f002504c600787c68257003c3714129801e3c42091c00f1efd04760078f16820b003c50240fb801e2a0a07cc00f12a903d60078a3281df003c54d40c5801e1ee205cc00f154102de0078a68816b003c52c409d801e2872046c00f13d5022600787348107003c54a4081801e2a32028c00f155d0136007808d016e008c02686b901120a6404e8aa1151a2df405a8a3314d22a5426885d1010219c40418051143a28143198ae88107003c66680d51c690206007808d016e027454680b5152a1744044829914d2134402686b916fa1e84011808101aa020c41881f510fe01c421f84bb0df60acc3358909002d0206007808d016e027454680b5152a1744044829914d2134402680810d722df45198aa1199a008c70080510e36287433382a3087e20c443f85228107003c04680b7013a2a3405a8a950ba2022414c8a6909a21ae45be87a10046013406a883110fe01c421f82b3010606f205bc6b9033a1e4c3438baf17b20e1c5a1826708ea39aa028c6b91c021c6c05c83ad0ed602345a5824300a2052c64140b58f42013435c872f0b4618ac753849c813b2ab4026c1750f3e1ae4296871b023a188425985bf053a01341f0809d0cce32ec1798383001e24dc197409d8f3e1ae425986210b3e088c08e8089098e1a2432f8459051e0084101408d80f61e7c35c868500cd01ee0078aa880e3003c044829914d21344040802315423334291405d858a04a2028c66900a2199a02dc13f1559008e007802305321d2c6bb404184462ab201bc16b0255008e00780891aee1d240384015801e35da008c74f0a51003e0088dfd002209fc07d86550f3a0ba402e8015001e26bc6df401580ba2ef2007c01500f6003c2974011818a004401b8015036a008c098808c8047008c01b8015036a195402d8755020a023201bcf2301f1008e191802303a603e2011c64d02620102008c0150022008c03d800f06da2d3412f8f4a804700540da8489158a0232008c1a100ba004402d89af0aae36fa008c023085a004400a81b501ea00dc03d8cd3001e08c4116405b80f6003c2bc40038baa000a02cc08905310116391809c8083109c00ac01500820ba40624041802a1ed400a8105001e01046118a5480830054082800f00820ba4008803715f9) (q (ReplayFast.packedGroup 6 0x8c29242078046148a0ffc0230a5107960118774818b059c06241e182ce28d205cc1670171073e0b38a1e839b059c4f641c782ce296a0e1c167153906d60b38a968367059c55241b182ce0e3a0d6c023067d06ae0118756833b008c3ac416b80461d720aac167140d053e0b38a48828f19fc0e1413782ce0a8c09b8a348287008c33f8759049217da097c0230c621ce44778b3511ee1dec478812f06ca169a097c023120216dc31885d1095a0fa411f81b1186d00b63db86bd0e021c0c25e802c81d7059c53540dd804619e42a78bf8819b0ce4284409f83320c62016c29d002d00060b38001013e0204016812901de059c05c80b500b2020c2e88673013a03340b38023017203d41518350819b04fc03d402d80f600b404f80cd0f460552066c09f0002033400787330602047402782bd15e607ec13640cd813e020405a800102ce0d1407780b901f20326082806f869a022a016c223000203fc0b380230192244446c8849013e0d1404080b9000203bc33980b5013a03e40668905117e2224097802d01ea0a8c0b6829b004a03740a6824b0aba101c26780c709dd00b604f8081013a02d400080ef0192212446c8911019a2414016806f023900b60b38023099603ac05c809d0ce604bc42088bf0a3600b2075c167017202741b48585020900b60b380b90ce6027408281cd1aa60f0c01640cd82ce008c1a280b90ce603e43838e57019a03ac07a82a302da0a6c06e412f86ce073c33b40eb80461174018814c81bb008c0c582af10b62d42037c167017201bc082835b0b0903360b38023017219cc7c0875904ea0d6c03740c982ce008c04f8081017200040778673016a027445e89010eae13a46a98104813f01ec0b3800105d6283c5298a5b14ae19cc04f8231123a27da04fc2eb14a6283c0008a57033a11240b3802314b6283c33989390b6208f455a88f111ee23bc45e8901112a208c59a845d0eb20da411189f7050229744e5891d04d206ac0a681410e261c542e9820b0cb2062c43c82a1088e027c2c8852880df094c1368afb04760b1c1dd403d804601d46c082e2804f0abc374402182ce3b92000c07b0192009c1808001016a02740408021020a0c3c01e806f011900f601183450f6e0c0404185d1039a18cc187808d099a066c2bd80b70256132448987fb117620f42fc84ed05ae0d6c01e40c980020274013800f016a00841528275074e1edc165871709860c0404080830ba20414319830f011a3274266819b0aca07d41ef80dd1d26100423a8da90402013c295871b0e3a2a1c1ff80f0804f008c01380010042020404185d1016a027406484e109da1fec41e835905a9032601380210002020404180b5013a041401185d1039a36d413888bb09c61fea013c0010042020c04080270c660412013c09d05520a9c04185d1016a03e40668405031a1f6407580c901fa009c15180f5054a09d43db83a707b2041414881cd06e903260b3808301d602d427680b9011a0d6415482a71616230c5a282d901920d9c01640eb82ce0a9c15480f9016a10140c687d904a220dc27680b90db219fc2f9802d06d20b644218823020a088401380fd0245033604e80b50106174406687170246037649b8545020a13bc0e6888a819b008c0b380b909d60b3c16685db124d009601183690abe03342054001804a294c0108a550462283c06e8001009a2972000c167004618c452d89390e7223c4480883f07d211740758717019e0504526850d00020872075c0230c621ce44778b3511ee1dec25688f1113a0a8c1548167004628943188a5b0e7223c400d8a39127223dc3bd88ef166a2234526812301d6050c5fc86bf0ce20d6c09787208287151449b40eb8046081c436890108ba0fa400d88950b1614c45f68141047e07940c683ef1c7903762248a0e819f008c1b486bf0286051a061c127190604ba012cea3161a11240108015004a18c47cf40258e7223c445e8bb3038e009200ac167002900860268021013a0204091809b001e02d405b84c9068a059c08281cd0d6e179407a82a30986192c05a80b901f21edc49b84cd04ae1c2442c87010a8a15ec14e82d10ce20bcc0a780c3019e09d448c81ff1cfa18940ea8d7a819f0d844878397108206b2061c0230ff622ec41e88970bf5026e32581230e66179435b84f3036a108448f80dd179d008602682eb141e112452e8a53024603f40b3802314b6283c49c86d913ee0a0431f80c301d623c447b88ef147222f4480883f10462cd4446845d139609a40108a2509320a52010c1670046296c22e86b70bca293449c82e70e660dcc0d98cb706f6162c2988bed00421054210850102a605ac0f0809b0ffe033c5f742eb82ce14145868449002a298c49e89f9038f008c31f81cd018623c445e8901107e071c22e870713960f0c0a0802d05d50dce39986b70bca192c65b87ed084207ec06e826d15e50c661b9838484af1edc35b85e50c96130c384885904ae0a74032831d0332256c18c835c8047059c0114329865217321c5c1d5002e064c1ef4389801a36fa1c3c19307620f8a1c2c1d507c10b6e2ef81e304fe0b6a0f3c1e704ab0ebc12a41e78bca07a41e582c71205038607081e70a550dfe13b817486f7132c64241a792a2069c44e437588ca17da17fc0b505fe03ea15cc12d051e0ae209ac13502e50bde25f841106e9) (ReplayFast.packedGroup 6 0x2c01181c3039e11240c388ef166a00040aa81b50c6a08c4556835903660b2c10e816f01d6162c1c780990056078201ec00b0046070c0e78449030e05540da8231155a053c15382a5045e0784567839501d6069416a402380462e9201ac1db041604640c640238892002c011806902fe1ce44778b350562008c50c8159155a01a45108375001605fc3e082cb02de1ce44968173000228442c9802b032e282a015c5df11de2cd41c8833105ce0af40be824101be19c4015402380463eb2015c3491956005c137812d1251008e0b98331000217bc0ac8aad0b6218d455b88f111ee23bc480883f112a1dec5668291007a03741d9806d017e00a40a0815301c221e401a84d1082e0944011824900e600ac0e481a080570024014815304a205a440081631032053443089f303a2141406080e700562e7201acab711e22404148863501ba0ecc41f8029029a21842d8833100da23bc56688f70ef623745368a27054631641a8813515a6057c01a8363074a01d408a403582a6065415181691002058c40c814d10c2200c0e880e3173a0f0c076802b806a089c1d24029805200ac5ce893081c300f455681730b620564198806d0d4e04d405f8ab711e224041d9863501ba0a444778acd029a09340708a37141203a42d4413594da03863d183ad0432056a05fc5b100020cc40368ab711e224041d9863501ba0a44477888d11ee1dec46e889505ce04fc536895d029a05040a98861104e21e450480bf082e33cc0ca822b00e60e8c070858903160a4c0f6827881c313444ae8635022a1064286861d0a0203844f7411583160a4c171407389a201cc2c68115088e07fa05fc6a7049a177c2c6807d14b901b655b88f112020ecc31a80dd052223bc59a88f711ba1aa41ba89a30cb208840b7893d029a21840c58de3032500f602c8f0d02b22adc478883f02e60cc455685b10d520dd401e82e705462c7c0368099017e293201ec3310b6201b412388ef166a1aa4110816f11ee1dec47889010c6a00f416780cf149a1c541548281082e04d201ec8ef166a1aa4110816f11e2240414888f711ba00f40d4814d149a19e414080df048100f6354822102de218401e40e38546053431a80e30181069e1b881e315f60c9205fc3750c6a1aa4165816f156e23c4480829111de2cd447b877b11ba20fc01882cf034e0a8c1ce8b1f05c202fc0f78318834f24c40d381a9852200c4167814c834f05bc43088a9068e0e820b9c159001605cc496806902fe28645108a0d0e721f041ba88f111de0b2c1cd8901166a28442c981b7141d05ce0ac8aad030e23c4477883f00362b345908a4313ea28ec0b98e39144600de0f78acf013200dc6fd41738b620b9c09f8635156e23c447b88ef120220fc00d88dd0ef62cd41488b211476292c1c786a906ea0b2c2ca8241052a09cc0b98715019e0b8a0c9c6350d520dd41658591007b00f41d0418792422adc50040bf8c6a1aa46f180be83070ae4174801682fb0cc413282130482069a0acc00b1b1101fe2ca839b00fd03060b1815310320744060819481c707c462c82ef01c6093205fc14d0436075c377405d86d624a2016c97506060272005c00b00ba0274016808d061e0412016c00b001e0c0403d80010376194449b819b005a0a3c0798167020e13540c3405d974a1124005401986ca15443c2400b809a00040d4805d001601ec00080b5016e0db43db84cd03360ef40be83ab0ca21a1460780190c221044206834280cf1e04110405d9e1a005403d80010016071c1de8fad00f60eac00081930ca21edc033831111e224045b08e5706b619c41f0829f15f601740ee840d0c21019e3db8a4d13ee162c342863900ce1a9c165400b80160d141df81c700f6064c3db82750172027400d8849054a020c05a80b70a0e023449b84cd02ce06040c181051a3a03d4190810707be05640d8400b9e1a2e941df807b1be600541b082a503261edc2618f790b961514091857b03020bac00580bf03420c8408343bf80f600041dec65100590eee3998eae82430a8c09043118e72141474542db85b60c720e3c31100f5008601081c686230004147c7b70ca2130c342802d0622064c147829f063a1722016c685005906ae2a781aa835306a4476864287730e9c5f942579aa2095a1dbcd21047a0aba1abc59100fd069e353821c8047008c0d341d78046075a14dc02305350cde01183368647008c1ab416782ce0c8a1dac02317410cf6011833c8767008c29842f980460be203ec02300f90b460b382d080e3059c03841eb804607aa1ccc0230f9d0e3e011842e81bf008c06f438582ce10ea052c023014909f6011827c86fb008c5fc437580462ce21b9c02312550c1e0118306805f008c0174367804612b21acc1670cc90d460118950869b008c23b433f804638fa098c16702610c66011837c850f059c1434031804600c212fc16704bd0bae011840a85b3008c2ba413982ce04e216bc1670af10b5601184fc8257008c09542cf80461c1a166c1670b0504a60b381288597008c59b42c782ce3daa153c1671e4d0a860118e34853b008c57a4295804636020b6c02302d90a4601187c88503008c60f42718046118210ac023042909a60118b6c84af008c3fc42538046203a125c0230e310926011889c847b008c621423182ce2562110c0230ee1087601187728417)))) (q (q (ReplayFast.packedGroup 6 0x191c14282c10c1500de043800b0e66007c47080db021e3a4431682470672362401b837d0a9a29740fc8a38806f38b433981f91521007e00080390136002a003c001056a0bec003400b955a002c091800580020014006400f800200dc006400b801e06d40d9800b003e0d640e186350596162c075400b801e06cc0da800b007a0d640e1863505960dd42bd82c7059a00b60008057070205c478280bb0512052c0ec833a801f3c34007801f1be6043c12381f91b11009614180610049003e6f9801f155a16c4034810f11de2b340078505005901a60008aad00160c6c0348383051208dc05d831f157209b413b82fc80d30004005801f155a05c414180258bbe0094137804f105a32aa027c085051637bc0bd401f8002002c00f8039801a048a00fcaad0002055c18d8651006e012c00f8061070600e426e840d075e107c21b401f8002194400f8170807b002c1478aac806f000418d8651056a08b4185402d94aa10d4654402980020c6c15a805f07060544553402580c6177c416826f1ce1007e208819e8017002c00a401381520002005c001004a002c531850d001a2792005c02500162a645368a4b146e1744318873905aa2822005c025003e002c01286310e7223c445e8bb3025e004a005c025003e00942e886310e7223c447b88ef117a240442a877b166a2ecc0a1836700f616c4009800f00fe08fc1b2802304ce002c512400f801e289a012c6831f5a3c34318873911e222f45d98df3028a3624000807b025e0c6c3db815701520ca2011c55f06ca099a007c39705562cd4566800f195d007e0008a550a2600344f3400f86e609a40074013800228e4289800d13b5003e0b682e0801704f462340098592000600580230012003c00f8001020a08bc01640018012008c0098001004602dc0058025003e0024007811d007a013c05a4025803e0024007813f00460024009801f0336008c041800b01de0d143548009001e02e408e8205016e0d6c74980b50ed2007c02b8023003e0024007800b027e04a2009c02d0209002600480130446007e01182fe802701ec0048013075a002c0ad871f0036048c00f86d11095007e0cd87a300b2168404b821f0b8e270404f847b05a1006e1b88c7e8027008c13a8009010601ec09f80b50046027415280b906c2002405b80590a9a03d400d8849001603bc07c82f916c200a42eb85d9120a031c0d18105065607bc56a8393072a093403440098016008c1a280ef013a03e405c80130c2600042f785dd003e00dc19880b70b1602d402780f505460024012806c809f008c1a2800b017203bc2c583310bba0b9c39982bd074e013c35386b10d5e084c03e891117da09040af8e9080db1534265861300ce088433c867b122624440b1816904a6225403e880d042a081c47083f302be0d3c3f84009854600942a684cb0d5e1ac4353807d109224440b682af00ee20240d4890511fe094c4348215040e046c1f980090fe1007e000801300f600dc0398e93003e0d2406681d505b60c5200fc0731d261a44416831d0332049c0ae80d1003d00de01180368027002c011834501de027407c80b90252020c35480b5016e1324009827500da268c2c5854d1222019c09888950bbe19c433c867b06d2081c0278141087e03d443c8cab0546121c1a8844680e70a0c2ef868f04de0d2415f406d8046027400580ef068a02d40098275016e132404186a9025201ec2d880f901720414195805700ba03d415181ef03d600941cc82d90bb20e7c03488db120a244c6ee81a9071e0452034c09300f237ec0d7861c80bb3a4c02e82330771015e1418056803f2464059801f016206e40c140578d1e0bda009c0b7010603e405c82a500360d84488807f0d420e3c0db8905108204ac16985d70bb2031c009404f817215341a28221026224441ad88950e42043410a403780160472014c2a506c20baa011c029155a088c0114029802a00a45d2400380061544088820a805f015c1964003829a153c13883370542000c1034029889200a2015c39b06ad00a6091802300021774005802f0052286c5108a1113e2162c4908641059623c4353807d141d00a6786802f00160564027810f11e223bc480883f166a0a441d98029034200ac01b8090809f002c556819b00461ccc190810f11e2240403482bd16ce08145e7835b1d2606743388260805f2e947868159009e2ab40cd80230002002c08788f111ee23bc480883f11ba2cd45668291005206841518307053601a4017838f031606a44fb8641019e053422d86791d260df42a284670dce1a9c05080d1105900be005810f11de2cd414d8acd060e23dc46e88f11202008c00085dd155a16c40488a4d005e06a41c882af03ae062c16586e7090e15ec338834b1eb6018c13b81a680d3002c4bb404f8016008c5568977007b0c84399819b16ce07dc102804f1d2607ec14180f104da0aca01bcd21076e1b6c0d5814c80570a8c39c80cf11e223bc480883f166a2b34148802905360c1c32c80dd04b1008e0058023038606d40e78aad006e07341898ab711de2b340aa802b027e07840f7825e805700ac01181550016070c0da81cf006e07341898ab711de2b3455682a701d604fc09081e0806f002c01181c3036a073c1188aad089205540c388ef159a00f419880690f4604fc09b81e1006e03aa034c03d0057) (ReplayFast.packedGroup 6 0x102002c001000603ba000c0050246001c03d84c3033635342b2804d099a192c3db8021003a1adc000885903e60242010c09b00090076091807b000e130c26689370aca01a2002c04d0009004e00180f504ea035470d884d0495001600286850bbe194426a8021013201fc005c04102450016002807b0026048c000c0a10986002c00787b7000e3274266838b02ce12a425080011976018401d401380060054123807b000a020c04085d1068a09d405a854d0996041431980b70b16048c00980d5014a0c8c09588bb0d661ad44508d170b6a045c10a4013806a130c3db8c9d010a13340b38035004a004c35e86bb0dea2f3c07983b100ca1c6c17a84751af219b2009c035004a1edc0098c8303ea0bcc01583af00020074250826a80271edc01a819b07ee01f423a81bc800b01ec0028003016a01ec3db8083010217441a2827500e603d41cb810503de02dc264834d06020c240098937011901ce03d803500e5018e0018015048e020401185b7028100862f08020801b09b406c8062800b0014006809480ef1794050800f011602c40c188df063a01dc0ea4095801e030c04a80048117002c136823b12322bec14b825b03a9006e005808b075a02bc00d8afb0159000e001812281430ea411c80a080030d5400040b1855a0002056c243000102ae60e80008153042400040a382e20002050c27b0001027e05d8000806700cc000405580aa000201dc03b0001027645b80008013002408f40998206000204bc1910001024626e8000811f080c000408b96960002043cab9000101fe15d800080eb074c000406b91ca0002031c93b0001017e004821680b73d44000404f9e0a0002022c381000101064198000807f0c7c00040398b72000201ac31b000100be1c180008057035c0004025856a000200ec2e50001003e15b8000801b0ddc000400b86de0002003c3270001001618e8001056e030c002826d0532060c13780ca800b0004061823b123217b46cf868906a5000e0008003056e0dbc1938005116e01ac16f806101a6001c02c80ab16960eb4099827b031e023c1ed40078002000c0068001000e003c002c003000a002c008c001064e0dbc02c8b4b075a09ec0f4808f05ca0f6c06b818f0039002e0058001000600360c2800c801700040028007800603141c48001064e0dbc1d383dd011e0ee2002c00100060c9c1b782b7001a0e9c1bc800700362bec64181df06aa0b7c4728b1b0201000e001800b000a016c18640058006001455640038246000400680150002000c01b82b500160c040088255155a12dc3238423082210ca008cf0d000201d4001822d008200bc01b8aad097e10442d8845b00c6002c1808df31f5a0094347860f096a0114008850513f224f4015891112022d841ad8245007e023c4a5803880571aa412e8165005606dc0c48177120a241c43a888500f223741278049060900461bd86a908b624e44fb8a4d1a42162c489891100f2240444a841719e624bc108803500221514564404588960d7a020c0751b1100de00082b502e2017c419402f99123ac2001c1230002003478680030029006601b827f00ee0e1409c804f065d000e000800900fe002c18082b504aa121c55682e7008a066c07e807501fe36246f984b90846006448288ff117e2cd443480410d42021c01581790316213c435831700061414531808b0af6000415a82550d9614d4255845308960e0401f400386f61a840208a53149a19cc017858b00062fb2043c4b9010e01a42e2831d00ef1b2c13f88f48033000403f800b06020ad412a8aad097237cc03a8d89090e021c0cd85b101fe24bc0488019013224e403b8913122a22fc46e80968133141405e4097808227dc5298673185a153c0a9868110de1bc410788b880ef0064350802b036e062c529814700ed024603485c50a8a30b4338803680ff01d4143850505ad01de2db8c2d0032153c0a640658002066c26e8065051a035c0834075802a00040058077024601d4556807f1e19021649b819b0f6e2de41fb83870b7a005c179823480ff24dc0b38545001e066c3db8b790af6002c18083f706f60214616826311fe10fc59a81e507220f7c0fa807e810b00040b385450f6e0c040cd83f7056a19c403e847500fe0f7c1d886bd0a3e19aa03fc35b00a61a9c0de407d8002059c15a838109ba0b441aa83af01ae0f2c0f482e480eb0004005807500ef0034186407580160c045568073824600040ab87b703360fdc03485c905060c741c0829f014501a6145835c8043194462a400b80160082020cb3311f900e6226866a806f000418d82b500e60ce412a401f80021cbc02c86470bba1b240818c3b0c02188c6bc842308420b0a005c00b0082000401c80010016007c01b810902460004287831b0c8e06442ee82551066108c5ac8432803f007c01b80750ce203fc39c837d11e2153445e88fd00d101d60008037001601d432386910d1e0644419812280eb000401c8001003e00dc1c2800b0ce21ccc18d80ff0e720df44788545120206741ad807500da240c13682e51b5a0bf4056827f040501d6000831b056a079c16e406994ba01a451c4037806e048a039c00106360ad43998339075e080c11281fd187207ec00b826d008606041bf406d8e6603da01bc001001600341938733056a2f3c01b825480d307e452b403d8002)) (q (ReplayFast.packedGroup 4 0x23c0fe806d187201a400b826d02ea09dc021400d800a00541238905122608f40db4009801a002403d81230f46056c003819b00aa00440178045082206fc23a882d02150046000812500d500260018083001203d408281ef001a016404085d1016e1344010815b0e3e0044046830901ca006c0094011800a00040018015001a016404180090102174405b8021016a15340ad84d10ce60cac008800701aa029412b88ff038205ac1ad806a8043001400a8003000202dc040867300b203ec2a4850b067a023400880d48013003402c813f006600242ef805b02c20b141004009800a00040018015048e003402c813f01f615241738083010201441c686730922174447f829d10d204140e581c5016e01c426883b508be0fac1508211014e0022006c003002a00140068083068a1aa405a81050656153405b858b1a42019c0298913122219ec33c8079112a33cc010400d800200140018083025201ec05b8345020a0cac006800100ae00b40518037009e00ac014804b0c0602a42dd843c801b03d404481ef00760034055403b8006001407a86a904ea03546a083971226024c03c8adb05e100ae02285df006a027c0518037009e017401f835f04ee021a010c005048e1aa426582150276017c1998211066a175c19f401d8bbe0264304841100ea) (q (ReplayFast.packedGroup 3 0x108c2108043011d00060048001044601ea000c005048e005400180b500020d14064808080030024000807700f500060018005048e005405a8345010204140378001000600541238005016a09d41a280810ce603fc08280b70992052400880f501aa0e5c03d85b1001a244c48889150126094c480885511ba174c2ea803100c6008c2db8827031a053411480e7035a392c1768113041a009a006c001002a091c0018005072e03fc0408673020a0524264823d071e05e40db800d1102241c47f88bf0126094c46e827d0ba60d0472582ed041a082437885fd080e0122008c001001217940128733006a01ec00c83af04aa) (ReplayFast.packedGroup 2 0x90006001400780010bca02dc05a8507011a001c04e868f007900160048001003e000c1a28275000a03d41cb800b0006005400480b50002191c05b80470ce20074091400b80f60024000864700ae026404b800a800b002401280010bca191c01a8039000a1b2c12a8122800b002439986230776)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470922 : (runProg 6 (evenMask 217) (s2470922,get4 s2470922 0) p2470922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h64 h84 h96 h100 h106 h107 h117 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470922 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3417,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z947 u84 84),(R Z4042 u84 84),(R Z947 u84 84),(R Z947 u84 84)⟩,Z1693,Z2579⟩,⟨⟨(R u71 Z310 71),Z3689,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1146 71),Z4143,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1950 70),(R Z2776 u53 53)⟩,⟨⟨Z556,Z3874,Z556,Z556⟩,Z1375,(R Z2196 u59 59),Z2906⟩,⟨⟨(R u71 Z730 71),(R Z3960 u107 107),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1518 96),Z2386,Z3255⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3510,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,Z4062,Z977,Z977⟩,(R u100 Z1775 100),Z2625⟩,⟨⟨(R u1 Z376 1),Z3737,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1212 u84 84),Z4165,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R u71 Z1999 71),Z2796⟩,⟨⟨Z610,Z3901,Z610,Z610⟩,(R u96 Z1407 96),Z2283,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z795 1),Z3979,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1555 u32 32),Z2418,(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3566,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1063 6),Z4083,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1854,Z2665⟩,⟨⟨Z424,Z3780,Z424,Z424⟩,(R u121 Z1258 121),Z2051,Z2838⟩,⟨⟨(R u6 Z650 6),Z3921,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1456,(R Z2327 u125 125),(R Z3100 u122 122)⟩,⟨⟨Z845,Z4000,Z845,Z845⟩,Z1576,Z2476,Z3320⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3608,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1103 70),(R Z4124 u107 107),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1914 6),(R u117 Z2738 117)⟩,⟨⟨Z474,Z3833,Z474,Z474⟩,(R Z1319 u122 122),(R u44 Z2119 44),Z2865⟩,⟨⟨(R u7 Z694 7),Z3939,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1488,Z2351,Z3200⟩,⟨⟨(R Z895 u84 84),Z4023,(R Z895 u84 84),(R Z895 u84 84)⟩,(R u96 Z1637 96),(R u121 Z2522 121),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3443,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z953,(R Z4047 u84 84),Z953,Z953⟩,(R Z1715 u36 36),(R Z2588 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3710,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1153 71),Z4147,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1965 7),(R u117 Z2782 117)⟩,⟨⟨(R Z578 u108 108),Z3878,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1383,(R u44 Z2229 44),Z2910⟩,⟨⟨(R Z760 u32 32),Z3965,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1523 96),Z2393,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3519,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4068,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u100 Z1826 100),Z2644⟩,⟨⟨(R u1 Z386 1),Z3752,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1226 57),(R u71 Z2004 71),Z2811⟩,⟨⟨Z618,(R Z3905 u84 84),Z618,Z618⟩,(R u96 Z1414 96),Z2302,(R u121 Z3026 121)⟩,⟨⟨(R u1 Z804 1),Z3983,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1562 96),(R Z2430 u107 107),(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3574,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u6 Z1074 6),Z4088,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1879,Z2678⟩,⟨⟨Z433,Z3787,Z433,Z433⟩,Z1269,(R u57 Z2067 57),(R u117 Z2843 117)⟩,⟨⟨(R u70 Z661 70),Z3925,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1465,Z2332,(R u57 Z3106 57)⟩,⟨⟨Z856,Z4007,Z856,Z856⟩,(R u96 Z1619 96),Z2485,Z3325⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3620,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1118 7),(R Z4129 u107 107),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1921 6),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z493,Z3840,Z493,Z493⟩,Z1328,(R u44 Z2128 44),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z701 7),Z3944,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1500,Z2363,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z902,Z4028,Z902,Z902⟩,(R u1 Z1644 1),(R u121 Z2529 121),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3469,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z964,(R Z4053 u107 107),Z964,Z964⟩,(R u100 Z1731 100),(R Z2593 u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3719,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1163,Z4152,Z1163,Z1163⟩,(R u7 Z1976 7),(R u117 Z2786 117)⟩,⟨⟨Z590,Z3882,Z590,Z590⟩,Z1390,(R u44 Z2236 44),(R u57 Z2925 57)⟩,⟨⟨Z772,Z3971,Z772,Z772⟩,Z1534,Z2398,Z3291⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3540,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u117 Z1037 117),Z4073,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u100 Z1844 100),Z2649⟩,⟨⟨(R u65 Z402 65),Z3762,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1235 57),Z2025,Z2815⟩,⟨⟨(R Z627 u69 69),Z3909,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1428,Z2307,(R u121 Z3038 121)⟩,⟨⟨(R u65 Z824 65),Z3987,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1566 96),Z2435,Z3307⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3585,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1089 70),(R Z4115 u106 106),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1889,(R u100 Z2685 100)⟩,⟨⟨Z448,Z3810,Z448,Z448⟩,(R Z1291 u58 58),(R u57 Z2076 57),(R u117 Z2847 117)⟩,⟨⟨(R u70 Z670 70),Z3931,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1476 u125 125),Z2339,(R u57 Z3118 57)⟩,⟨⟨Z868,Z4011,Z868,Z868⟩,(R u96 Z1626 96),(R u57 Z2490 57),Z3333⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3641,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1126 7),Z4133,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1935 70),Z2753⟩,⟨⟨Z503,Z3859,Z503,Z503⟩,(R Z1348 u59 59),(R u44 Z2174 44),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z714 71),Z3948,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1509 96),(R Z2376 u106 106),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z913,(R Z4032 u84 84),Z913,Z913⟩,(R u1 Z1656 1),Z2548,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,Z4057,Z973,Z973⟩,Z1763,(R Z2616 u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3729,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1187 u32 32),Z4157,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u71 Z1988 71),Z2791⟩,⟨⟨Z599,Z3886,Z599,Z599⟩,(R Z1400 u32 32),(R u44 (R Z2248 u36 36) 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u96 Z781 96),Z3975,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1549,Z2410,Z3295⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3550,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1045 117),(R Z4079 u106 106),(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R (R u100 Z1849 100) u108 108),Z2656⟩,⟨⟨(R u65 Z411 65),Z3773,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1251 121),(R u100 Z2042 100),(R u117 Z2834 117)⟩,⟨⟨(R u6 Z638 6),(R Z3917 u106 106),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1450,Z2320,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z832 65),(R Z3995 u107 107),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1571,Z2464,Z3311⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3596,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1097 70),(R Z4120 u106 106),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1900 u69 69),(R u117 Z2729 117)⟩,⟨⟨Z468,Z3827,Z468,Z468⟩,(R Z1295 u58 58),(R u57 Z2083 57),Z2859⟩,⟨⟨(R u70 Z677 70),Z3935,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1480 u125 125),Z2343,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z880,Z4017,Z880,Z880⟩,(R u96 Z1632 96),(R u57 Z2503 57),Z3351⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3661,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1132,Z4138,Z1132,Z1132⟩,(R u70 Z1944 70),Z2767⟩,⟨⟨(R Z525 u107 107),Z3864,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1371,Z2181,Z2892⟩,⟨⟨(R u71 Z723 71),Z3952,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1513,(R Z2381 u106 106),Z3242⟩,⟨⟨Z937,(R (R Z4038 u84 84) u107 107),Z937,Z937⟩,(R u65 Z1676 65),(R Z2565 u58 58),Z3408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3424,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z948 u84 84),(R Z4044 u84 84),(R Z948 u84 84),(R Z948 u84 84)⟩,Z1699,Z2580⟩,⟨⟨(R u71 Z311 71),Z3690,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1148 71),Z4144,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1951 70),(R Z2777 u53 53)⟩,⟨⟨Z561,Z3875,Z561,Z561⟩,Z1377,(R u44 Z2224 44),Z2907⟩,⟨⟨(R u71 Z732 71),Z3961,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1519 96),Z2388,Z3256⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3512,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1004,Z4063,Z1004,Z1004⟩,(R u100 Z1778 100),Z2641⟩,⟨⟨(R u1 Z377 1),Z3739,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u57 Z1220 57),Z4166,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u71 Z2000 71),Z2797⟩,⟨⟨Z612,Z3902,Z612,Z612⟩,(R u96 Z1408 96),Z2297,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z798 1),Z3980,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1557 u32 32),Z2422,(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3568,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1067 6),Z4084,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1857,Z2674⟩,⟨⟨Z427,Z3783,Z427,Z427⟩,(R u121 Z1260 121),(R u100 Z2054 100),Z2839⟩,⟨⟨(R u6 Z651 6),Z3922,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1459,(R Z2328 u125 125),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z847,Z4001,Z847,Z847⟩,Z1578,(R Z2482 u108 108),Z3321⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3610,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1105,(R Z4125 u107 107),Z1105,Z1105⟩,(R u6 Z1915 6),(R u117 Z2742 117)⟩,⟨⟨Z480,Z3835,Z480,Z480⟩,(R Z1320 u122 122),(R u44 Z2121 44),Z2871⟩,⟨⟨(R u7 Z695 7),Z3941,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1490,Z2357,Z3204⟩,⟨⟨Z896,Z4024,Z896,Z896⟩,(R u96 Z1638 96),(R u121 Z2523 121),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3445,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z955,Z4048,Z955,Z955⟩,(R Z1716 u36 36),(R Z2589 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3712,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1155 71),Z4149,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1967 7),(R u117 Z2783 117)⟩,⟨⟨(R Z579 u108 108),Z3879,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1384,(R u44 Z2230 44),Z2911⟩,⟨⟨(R u96 Z768 96),Z3966,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1525,Z2394,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3521,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z1029 u5 5) u53 53),Z4069,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,(R u100 Z1828 100),Z2646⟩,⟨⟨Z391,Z3754,Z391,Z391⟩,(R u57 Z1229 57),Z2005,Z2812⟩,⟨⟨Z619,(R Z3906 u84 84),Z619,Z619⟩,Z1417,Z2303,(R u121 Z3027 121)⟩,⟨⟨(R u1 Z808 1),Z3984,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1563 96),(R Z2431 u107 107),Z3304⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3575,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u6 Z1076 6),Z4089,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u117 Z1881 117),(R u100 Z2679 100)⟩,⟨⟨Z437,Z3789,Z437,Z437⟩,Z1272,(R u57 Z2070 57),(R u117 Z2844 117)⟩,⟨⟨(R u70 Z664 70),Z3926,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1466,Z2333,(R u57 Z3111 57)⟩,⟨⟨Z858,Z4008,Z858,Z858⟩,(R u96 Z1620 96),(R Z2486 u108 108),Z3327⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3632,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1120 7),(R Z4130 u107 107),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1923 6),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z495,Z3841,Z495,Z495⟩,(R Z1344 u59 59),(R u44 Z2130 44),Z2882⟩,⟨⟨(R u7 Z703 7),(R Z3945 u84 84),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1502 u32 32),Z2365,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z903,Z4029,Z903,Z903⟩,(R u1 Z1647 1),(R u121 (R u117 Z2531 117) 121),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3470,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,Z4054,Z966,Z966⟩,(R Z1744 u106 106),Z2594⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3721,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1170,Z4154,Z1170,Z1170⟩,(R u7 Z1977 7),(R u117 Z2787 117)⟩,⟨⟨Z592,Z3883,Z592,Z592⟩,Z1391,(R u44 Z2239 44),(R u57 Z2926 57)⟩,⟨⟨(R u96 Z775 96),Z3972,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1545,Z2399,Z3292⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3545,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u117 Z1039 117),Z4074,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R (R u100 Z1846 100) u108 108),Z2651⟩,⟨⟨(R u65 Z403 65),Z3763,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1237,(R Z2033 u36 36),Z2823⟩,⟨⟨(R Z628 u69 69),Z3910,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1431,Z2311,(R u121 Z3040 121)⟩,⟨⟨(R u65 Z826 65),Z3988,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1567 96),Z2437,(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3589,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1091 70),(R Z4116 u106 106),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u117 Z1890 117),(R u100 Z2687 100)⟩,⟨⟨Z450,Z3816,Z450,Z450⟩,(R Z1292 u58 58),(R u57 Z2078 57),Z2849⟩,⟨⟨(R u70 Z673 70),Z3932,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1477 u125 125),Z2340,(R u57 Z3124 57)⟩,⟨⟨Z870,Z4013,Z870,Z870⟩,(R u96 Z1628 96),(R u57 Z2496 57),Z3335⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3644,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1127 7),Z4134,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1938 70),Z2764⟩,⟨⟨Z506,Z3860,Z506,Z506⟩,Z1358,(R u44 Z2175 44),Z2886⟩,⟨⟨(R u71 Z717 71),Z3949,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1510 96),(R Z2377 u106 106),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z916,(R Z4033 u84 84),Z916,Z916⟩,(R u1 Z1659 1),Z2560,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z974,Z4059,Z974,Z974⟩,(R Z1768 u36 36),(R Z2618 u59 59)⟩,⟨⟨Z368,Z3730,Z368,Z368⟩,⟨(R u96 Z1191 96),Z4162,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u71 Z1993 71),Z2792⟩,⟨⟨(R Z601 u5 5),Z3895,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 Z1402 96),(R u44 (R Z2249 u36 36) 44),(R u121 Z2936 121)⟩,⟨⟨(R u96 Z784 96),Z3976,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1550,Z2411,Z3296⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3559,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1048 117),(R Z4080 u107 107),(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R (R u100 Z1850 100) u108 108),Z2658⟩,⟨⟨(R u65 Z412 65),Z3775,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1252 121),(R u100 Z2043 100),(R u117 Z2835 117)⟩,⟨⟨(R u6 Z641 6),(R Z3918 u106 106),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1451,(R Z2323 u125 125),Z3083⟩,⟨⟨(R u65 Z834 65),(R Z3996 u107 107),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1572,Z2469,Z3317⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3598,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1099 70),(R Z4121 u106 106),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1905,(R u117 Z2730 117)⟩,⟨⟨(R Z469 u106 106),Z3828,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1312,(R u121 Z2107 121),Z2860⟩,⟨⟨(R u70 Z679 70),Z3936,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,Z2345,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z889,Z4018,Z889,Z889⟩,(R u96 Z1634 96),(R Z2511 u53 53),Z3352⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3663,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1139 71),Z4139,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1946 70),Z2768⟩,⟨⟨(R Z526 u107 107),Z3866,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1372,Z2183,Z2896⟩,⟨⟨(R u71 Z726 71),(R Z3957 u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1514,Z2382,Z3244⟩,⟨⟨Z939,(R Z4039 u84 84),Z939,Z939⟩,(R u65 Z1679 65),(R Z2566 u58 58),Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3427,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z949 u84 84),(R Z4045 u84 84),(R Z949 u84 84),(R Z949 u84 84)⟩,Z1701,Z2583⟩,⟨⟨(R u71 Z312 71),Z3696,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1150 71),Z4145,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1952,(R u117 Z2780 117)⟩,⟨⟨(R Z575 u108 108),Z3876,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1378,(R u44 Z2226 44),Z2908⟩,⟨⟨Z735,Z3963,Z735,Z735⟩,(R u96 Z1520 96),Z2390,Z3257⟩⟩,⟨⟨⟨Z35,Z3515,Z35,Z35⟩,⟨Z1006,(R Z4066 u106 106),Z1006,Z1006⟩,Z1784,Z2642⟩,⟨⟨(R u1 Z379 1),Z3746,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u57 Z1223 57),Z4167,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z2002 71),Z2805⟩,⟨⟨Z613,Z3903,Z613,Z613⟩,Z1411,Z2299,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z800 1),(R Z3981 u84 84),(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1558 u32 32),Z2424,Z3301⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3570,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1071 6),Z4086,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1863,Z2675⟩,⟨⟨Z428,Z3784,Z428,Z428⟩,(R u121 Z1261 121),Z2061,Z2840⟩,⟨⟨(R u6 Z653 6),Z3923,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1460,Z2329,(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z849,Z4002,Z849,Z849⟩,Z1579,(R Z2483 u108 108),Z3323⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3611,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1110,(R Z4126 u107 107),Z1110,Z1110⟩,(R u6 Z1918 6),(R u117 Z2745 117)⟩,⟨⟨Z484,Z3837,Z484,Z484⟩,(R Z1321 u122 122),Z2124,Z2875⟩,⟨⟨(R u7 Z697 7),Z3942,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1491,Z2358,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z897 u84 84),Z4025,(R Z897 u84 84),(R Z897 u84 84)⟩,(R u96 Z1639 96),(R u121 (R u117 Z2525 117) 121),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3446,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z956,Z4049,Z956,Z956⟩,(R u100 Z1722 100),(R Z2591 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3716,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1156 71),Z4150,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1968 7),(R u117 Z2784 117)⟩,⟨⟨Z580,Z3880,Z580,Z580⟩,Z1385,(R u44 Z2233 44),(R u57 Z2923 57)⟩,⟨⟨Z769,Z3967,Z769,Z769⟩,Z1526,Z2395,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3522,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u117 Z1034 117),Z4070,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u100 Z1837 100),Z2647⟩,⟨⟨(R u65 Z396 65),Z3756,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1232 57),Z2011,Z2813⟩,⟨⟨Z622,Z3907,Z622,Z622⟩,(R u96 Z1420 96),Z2304,(R u121 Z3029 121)⟩,⟨⟨(R u1 Z811 1),Z3985,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1564 96),(R Z2433 u107 107),(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3579,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1077 6),(R (R Z4113 u106 106) u107 107),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u117 Z1884 117),(R u100 Z2681 100)⟩,⟨⟨Z440,Z3791,Z440,Z440⟩,Z1275,(R u57 Z2072 57),(R u117 Z2845 117)⟩,⟨⟨(R u70 Z667 70),Z3927,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,Z2335,(R u57 Z3112 57)⟩,⟨⟨Z860,Z4009,Z860,Z860⟩,(R u96 Z1621 96),(R Z2487 u108 108),Z3328⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3633,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u7 Z1122 7),(R Z4131 u107 107),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1924 6),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z496,Z3854,Z496,Z496⟩,(R Z1345 u59 59),(R u44 Z2132 44),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z704 7),(R Z3946 u84 84),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1505 u32 32),Z2369,Z3211⟩,⟨⟨Z905,Z4030,Z905,Z905⟩,(R u1 Z1650 1),(R u121 (R u117 Z2532 117) 121),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3472,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z4055,Z969,Z969⟩,Z1746,Z2610⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3722,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1176,Z4155,Z1176,Z1176⟩,(R u7 Z1978 7),(R u117 Z2788 117)⟩,⟨⟨Z593,Z3884,Z593,Z593⟩,Z1395,(R u44 Z2242 44),(R u57 Z2927 57)⟩,⟨⟨(R u96 Z777 96),Z3973,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1546,Z2401,Z3293⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3546,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1041,Z4075,Z1041,Z1041⟩,(R (R u100 Z1847 100) u108 108),Z2652⟩,⟨⟨(R u65 Z405 65),Z3765,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1246 121),(R Z2034 u36 36),Z2824⟩,⟨⟨Z633,Z3911,Z633,Z633⟩,Z1434,Z2313,(R Z3050 u107 107)⟩,⟨⟨(R u65 Z828 65),(R Z3993 u106 106),(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1569 96),(R u44 Z2440 44),(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3591,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1093 70),(R Z4117 u106 106),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u117 Z1892 117),(R u100 Z2690 100)⟩,⟨⟨Z453,Z3823,Z453,Z453⟩,(R Z1293 u58 58),(R u57 Z2080 57),Z2850⟩,⟨⟨(R u70 Z674 70),Z3933,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1478 u125 125),Z2341,Z3158⟩,⟨⟨Z876,(R Z4015 u84 84),Z876,Z876⟩,(R u96 Z1629 96),(R u57 Z2497 57),Z3339⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3645,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1129 7),Z4136,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1940 70),Z2765⟩,⟨⟨Z512,Z3861,Z512,Z512⟩,Z1369,(R u44 Z2177 44),Z2889⟩,⟨⟨(R u71 Z720 71),Z3950,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1511 96),(R Z2378 u106 106),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z924,(R Z4034 u84 84),Z924,Z924⟩,(R u65 Z1670 65),(R Z2562 u58 58),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3501,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z975,Z4060,Z975,Z975⟩,(R Z1769 u36 36),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z370 1),Z3733,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u96 Z1198 96),Z4163,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u71 Z1994 71),Z2793⟩,⟨⟨(R Z602 u5 5),Z3897,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1404,Z2276,(R u121 Z2937 121)⟩,⟨⟨Z787,Z3977,Z787,Z787⟩,Z1552,Z2412,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3563,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1051 u69 69),Z4081,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R u100 Z1851 100) u108 108),Z2660⟩,⟨⟨Z417,Z3776,Z417,Z417⟩,(R u121 Z1255 121),Z2045,(R u117 Z2836 117)⟩,⟨⟨(R u6 Z642 6),(R Z3919 u107 107),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1453,(R Z2325 u125 125),Z3087⟩,⟨⟨(R u65 Z837 65),Z3997,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1573,Z2470,Z3318⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3602,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1100 70),(R Z4122 u106 106),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1909 6),(R u117 Z2733 117)⟩,⟨⟨(R Z471 u106 106),Z3829,(R Z471 u106 106),(R Z471 u106 106)⟩,(R Z1317 u122 122),(R u121 Z2109 121),Z2862⟩,⟨⟨Z682,Z3937,Z682,Z682⟩,Z1486,Z2346,(R Z3183 u58 58)⟩,⟨⟨(R Z892 u84 84),(R Z4021 u106 106),(R Z892 u84 84),(R Z892 u84 84)⟩,(R u96 Z1635 96),(R u121 Z2516 121),Z3353⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3670,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1142 71),Z4140,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1947 70),Z2770⟩,⟨⟨Z527,Z3868,Z527,Z527⟩,Z1373,Z2185,Z2898⟩,⟨⟨(R u71 Z727 71),(R Z3958 u106 106),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1516,Z2383,Z3245⟩,⟨⟨Z942,(R Z4040 u84 84),Z942,Z942⟩,(R u65 Z1682 65),(R Z2567 u58 58),Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3441,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z952,(R Z4046 u84 84),Z952,Z952⟩,Z1710,Z2586⟩,⟨⟨(R u71 Z313 71),Z3708,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1152 71),Z4146,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1958,(R u117 Z2781 117)⟩,⟨⟨(R Z576 u108 108),Z3877,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1379,(R u44 Z2227 44),Z2909⟩,⟨⟨Z739,Z3964,Z739,Z739⟩,(R u96 Z1522 96),Z2392,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3517,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1009,(R Z4067 u107 107),Z1009,Z1009⟩,(R Z1798 u107 107),Z2643⟩,⟨⟨(R u1 Z385 1),Z3749,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1225 57),(R u71 Z2003 71),Z2806⟩,⟨⟨Z616,Z3904,Z616,Z616⟩,(R u96 Z1413 96),Z2301,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z802 1),(R Z3982 u84 84),(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1561 96),(R Z2429 u107 107),Z3302⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3572,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1073 6),Z4087,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1875 u5 5) u53 53),(R u100 Z2676 100)⟩,⟨⟨Z431,Z3786,Z431,Z431⟩,Z1263,Z2064,Z2841⟩,⟨⟨Z656,Z3924,Z656,Z656⟩,Z1462,Z2330,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z854,Z4003,Z854,Z854⟩,Z1586,(R Z2484 u108 108),Z3324⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3613,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1116 7),(R Z4128 u107 107),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1920 6),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z490,Z3839,Z490,Z490⟩,Z1322,Z2126,(R Z2880 u64 64)⟩,⟨⟨(R u7 Z700 7),Z3943,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1499,Z2359,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z898,Z4026,Z898,Z898⟩,Z1640,(R u121 Z2528 121),Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3456,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z962,(R Z4052 u106 106),Z962,Z962⟩,Z1725,(R Z2592 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3718,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1158,Z4151,Z1158,Z1158⟩,(R u7 Z1974 7),(R u117 Z2785 117)⟩,⟨⟨Z586,Z3881,Z586,Z586⟩,Z1389,(R u44 Z2235 44),(R u57 Z2924 57)⟩,⟨⟨(R u96 Z771 96),Z3968,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1532,Z2396,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3524,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1035,Z4071,Z1035,Z1035⟩,(R u100 Z1841 100),Z2648⟩,⟨⟨(R u65 Z399 65),Z3757,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1234 57),Z2019,Z2814⟩,⟨⟨Z625,Z3908,Z625,Z625⟩,(R Z1425 u84 84),Z2306,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z821 65),Z3986,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1565 96),(R Z2434 u107 107),(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3581,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1086 70),(R Z4114 u106 106),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u117 Z1886 117),Z2684⟩,⟨⟨Z443,Z3792,Z443,Z443⟩,Z1277,(R u57 Z2074 57),(R u117 Z2846 117)⟩,⟨⟨(R u70 Z668 70),Z3928,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1471,Z2337,(R u57 Z3117 57)⟩,⟨⟨Z863,Z4010,Z863,Z863⟩,(R u96 Z1624 96),Z2488,Z3331⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3635,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u7 Z1124 7),Z4132,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1925 6),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z501,Z3858,Z501,Z501⟩,(R Z1346 u59 59),(R Z2142 u58 58),(R Z2884 u64 64)⟩,⟨⟨(R u7 Z706 7),Z3947,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1508 96),Z2371,Z3231⟩,⟨⟨Z907,Z4031,Z907,Z907⟩,(R u1 Z1653 1),Z2541,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,Z4056,Z972,Z972⟩,Z1760,(R Z2615 u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3725,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1184 u32 32),Z4156,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1979,Z2790⟩,⟨⟨Z596,Z3885,Z596,Z596⟩,(R Z1396 u32 32),(R u44 (R Z2247 u36 36) 44),(R u57 Z2928 57)⟩,⟨⟨Z778,Z3974,Z778,Z778⟩,Z1547,Z2404,(R u96 Z3294 96)⟩⟩,⟨⟨⟨Z88,Z3547,Z88,Z88⟩,⟨(R u117 Z1043 117),Z4076,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u100 Z1848 100),Z2654⟩,⟨⟨(R u65 Z409 65),Z3767,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1249 121),Z2039,(R u117 Z2833 117)⟩,⟨⟨(R u6 Z635 6),Z3912,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1440,Z2317,Z3052⟩,⟨⟨(R u65 Z830 65),(R Z3994 u106 106),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1570 96),(R Z2459 u64 64),(R u96 Z3310 96)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3593,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1095 70),(R Z4119 u106 106),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u117 Z1895 117),(R Z2695 u84 84)⟩,⟨⟨Z459,Z3826,Z459,Z459⟩,(R Z1294 u58 58),(R u57 Z2081 57),Z2857⟩,⟨⟨(R u70 Z676 70),Z3934,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1479 u125 125),Z2342,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z878,Z4016,Z878,Z878⟩,(R u96 Z1630 96),(R u57 Z2502 57),Z3341⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3651,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1130 7),Z4137,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1941 70),Z2766⟩,⟨⟨(R Z522 u107 107),Z3862,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1370,(R u44 Z2179 44),Z2890⟩,⟨⟨(R u71 Z721 71),Z3951,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1512,(R Z2380 u106 106),(R Z3237 u59 59)⟩,⟨⟨Z935,(R (R Z4037 u84 84) u106 106),Z935,Z935⟩,(R u65 Z1673 65),(R Z2563 u58 58),Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3509,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z4061,Z976,Z976⟩,(R u100 Z1773 100),(R Z2620 u59 59)⟩,⟨⟨(R u1 Z373 1),Z3735,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u96 Z1204 96),Z4164,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u71 Z1997 71),Z2794⟩,⟨⟨Z609,Z3900,Z609,Z609⟩,Z1405,Z2280,(R u121 Z2938 121)⟩,⟨⟨Z792,Z3978,Z792,Z792⟩,Z1553,Z2416,Z3298⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3564,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1057,Z4082,Z1057,Z1057⟩,Z1852,Z2662⟩,⟨⟨Z421,Z3778,Z421,Z421⟩,(R u121 Z1257 121),(R u100 Z2048 100),Z2837⟩,⟨⟨(R u6 Z644 6),(R Z3920 u107 107),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1454,(R Z2326 u125 125),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z840,Z3999,Z840,Z840⟩,Z1575,Z2471,Z3319⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3606,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1102 70),(R Z4123 u107 107),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1912 6),(R u117 Z2736 117)⟩,⟨⟨(R Z472 u106 106),Z3830,(R Z472 u106 106),(R Z472 u106 106)⟩,(R Z1318 u122 122),(R (R Z2112 u106 106) u107 107),Z2863⟩,⟨⟨Z686,Z3938,Z686,Z686⟩,Z1487,Z2348,Z3198⟩,⟨⟨(R Z894 u84 84),(R Z4022 u107 107),(R Z894 u84 84),(R Z894 u84 84)⟩,(R u96 Z1636 96),(R u121 (R u117 Z2519 117) 121),Z3372⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3684,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1144 71),Z4141,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1949 70),Z2771⟩,⟨⟨(R u44 Z542 44),Z3873,(R u44 Z542 44),(R u44 Z542 44)⟩,Z1374,Z2188,Z2901⟩,⟨⟨(R u71 Z729 71),(R Z3959 u107 107),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1517,Z2385,Z3247⟩,⟨⟨(R Z945 u84 84),(R Z4041 u84 84),(R Z945 u84 84),(R Z945 u84 84)⟩,Z1687,Z2570,Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470922 ok2470922)
