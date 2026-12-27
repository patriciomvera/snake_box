import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (node (lf 3288703013) (lf 138552693194836) (lf 3288703013) (lf 3288703013)) (lf 129206509478091) (lf 13282196221107966115880)) (node (node (lf 927837191354318982) (lf 1089638) (lf 927837191354318982) (lf 927837191354318982)) (lf 1396149973103861798) (lf 1531274456747122756) (lf 62129856716849)) (node (node (lf 120409073901723) (lf 14227767313) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187757) (lf 999920078253801626) (lf 141304359002353)) (node (node (lf 29140078370853) (lf 12080431156) (lf 29140078370853) (lf 29140078370853)) (lf 7121298999747529801888) (lf 8265145767599913156766) (lf 3277083))) (node (node (node (lf 172037) (lf 3424633) (lf 172037) (lf 172037)) (node (lf 3288719399) (lf 136354072559706) (lf 3288719399) (lf 3288719399)) (lf 7315497029) (lf 68726792429613)) (node (node (lf 29138736029715) (lf 11274616839) (lf 29138736029715) (lf 29138736029715)) (lf 66524279136281) (lf 1540282755513507910) (lf 2039991)) (node (node (lf 10805813397) (lf 16643981329) (lf 10805813397) (lf 10805813397)) (lf 9298023808194401697964) (lf 105181121517887267174711324) (lf 141303956250817)) (node (node (lf 1368103) (lf 131953610063926) (lf 1368103) (lf 1368103)) (lf 55531042054213) (lf 123710025179345) (lf 3473717))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 15704342630) (lf 1450033) (lf 1450033)) (lf 6375989323) (lf 139104127590605)) (node (node (lf 1237015) (lf 14630469639) (lf 1237015) (lf 1237015)) (lf 136901614297257) (lf 48934106505241) (lf 1040491)) (node (node (lf 12819095707) (lf 15301640216) (lf 12819095707) (lf 12819095707)) (lf 69823216672815) (lf 139103053717661) (lf 3547567)) (node (node (lf 1384489) (lf 139650460008506) (lf 1384489) (lf 1384489)) (lf 1630279) (lf 1876069) (lf 3522881))) (node (node (node (lf 918828892453732484) (lf 12482723845) (lf 918828892453732484) (lf 918828892453732484)) (lf 8855301943827497320592) (lf 62128917192783) (lf 69826438291535)) (node (node (lf 48930482233365) (lf 17046683655) (lf 48930482233365) (lf 48930482233365)) (lf 855787295844155546) (lf 136903762043081) (lf 139104060407996)) (node (node (lf 123708011454621) (lf 125355600674856) (lf 123708011454621) (lf 123708011454621)) (lf 7084410014100092207262) (lf 69825498701855) (lf 3293455)) (node (node (lf 96218878664867) (lf 123158724870216) (lf 96218878664867) (lf 96218878664867)) (lf 110514274869385) (lf 8121098343) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 11879686315) (lf 125358687682646) (lf 11879686315) (lf 11879686315)) (lf 120410416439491) (lf 130307900137643)) (node (node (lf 401425) (lf 16107217008) (lf 401425) (lf 401425)) (lf 12819308727) (lf 121510599237829) (lf 132507192107217)) (node (node (lf 981886983952629915) (lf 14630469649) (lf 981886983952629915) (lf 981886983952629915)) (lf 103916399665309) (lf 53332555817045) (lf 141304358969569)) (node (node (lf 99517145063587) (lf 138550545711156) (lf 99517145063587) (lf 99517145063587)) (lf 9445602264933327044768) (lf 1843297) (lf 3359011))) (node (node (node (lf 1220741) (lf 3539321) (lf 1220741) (lf 1220741)) (node (lf 7449600047) (lf 15033221216) (lf 7449600047) (lf 7449600047)) (lf 15906480331) (lf 132507057873101)) (node (node (lf 46732801155093) (lf 12214255623) (lf 46732801155093) (lf 46732801155093)) (lf 31339638497305) (lf 1540282755446259734) (lf 139654621479094)) (node (node (lf 14832345237) (lf 17046683665) (lf 14832345237) (lf 14832345237)) (lf 9298023808193998979228) (lf 123709890977949) (lf 9482770504547611443392)) (node (node (lf 30239724199971) (lf 105565599039546) (lf 30239724199971) (lf 30239724199971)) (lf 125907571876035) (lf 123709890961617) (lf 3408183))) (node (node (node (lf 900799099506311300) (lf 1089543) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91882494582086001678942224) (lf 17046683750) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14027448523) (lf 8855504637150434525356)) (node (node (lf 47832446984211) (lf 15301640199) (lf 47832446984211) (lf 47832446984211)) (lf 136902151184553) (lf 53332287332377) (lf 876603)) (node (node (lf 14966841503) (lf 16643981336) (lf 14966841503) (lf 14966841503)) (lf 140200686117051) (lf 9298167940976811278492) (lf 3227913)) (node (node (lf 89462576903014139050622984) (lf 119859653066816) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 47834057990211) (lf 15839568068) (lf 3195205))) (node (node (node (lf 385055) (lf 13422862408) (lf 385055) (lf 385055)) (lf 1387141674337476628) (lf 101553901283135817486237712) (lf 132507192090831)) (node (node (lf 84628054252200188107210760) (lf 11274616849) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35738222026805) (lf 136904298930377) (lf 1720444884026638398)) (node (node (lf 1008911880453062800) (lf 136350717116456) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 35738356260897) (lf 123710025195735) (lf 3227925)) (node (node (lf 129204227498147) (lf 131954818023496) (lf 129204227498147) (lf 129204227498147)) (lf 119310502109321) (lf 8121016361) (lf 3473751)))) (node (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (node (lf 11879686309) (lf 136353804124246) (lf 11879686309) (lf 11879686309)) (lf 981897982156300482) (lf 1071986469458493610)) (node (node (lf 1450129) (lf 16912523388) (lf 1450129) (lf 1450129)) (lf 31339772813353) (lf 120960776315076) (lf 1153054011731837136)) (node (node (lf 6241394717) (lf 15301640209) (lf 6241394717) (lf 6241394717)) (lf 106115557138605) (lf 51133398294557) (lf 141304358772929)) (node (node (lf 125906229436579) (lf 109963377180726) (lf 125906229436579) (lf 125906229436579)) (lf 1450199766641705027) (lf 12986944728738600517712) (lf 3424553))) (node (node (node (lf 73735) (lf 3391869) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 138553498501216) (lf 16040468655) (lf 16040468655)) (lf 14832738501) (lf 130307900350637)) (node (node (lf 99516339626131) (lf 12885426183) (lf 99516339626131) (lf 99516339626131)) (lf 66524816023593) (lf 53332287348821) (lf 17249018041)) (node (node (lf 4228128799) (lf 12214255640) (lf 4228128799) (lf 4228128799)) (lf 35738356244511) (lf 139103053766861) (lf 3195139)) (node (node (lf 88859811084653856798556166) (lf 119859250413626) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117111747322053) (lf 141302345441489) (lf 3522871))) (node (node (node (lf 630829) (lf 196613) (lf 630829) (lf 630829)) (node (lf 132503030849705) (lf 139653681234026) (lf 132503030849705) (lf 132503030849705)) (lf 14966972619) (lf 1957999)) (node (node (lf 100615985488019) (lf 15704342535) (lf 100615985488019) (lf 100615985488019)) (lf 1531963) (lf 53332287234073) (lf 1711436585126035516)) (node (node (lf 53330676293663) (lf 100066832859176) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117039) (lf 53332690034775) (lf 3195149)) (node (node (lf 6789194545579406164104) (lf 128655746220096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 113812943986883) (lf 129757741613220) (lf 3342667))) (node (node (node (lf 1433745) (lf 14362386518) (lf 1433745) (lf 1433745)) (lf 101716973625493) (lf 123709085556937) (lf 140203773485263)) (node (node (lf 87421711769747) (lf 12214255633) (lf 87421711769747) (lf 87421711769747)) (lf 35738221977645) (lf 1794139) (lf 141304358887647)) (node (node (lf 11208532131) (lf 102266661453876) (lf 11208532131) (lf 11208532131)) (lf 11806208975238511067168) (lf 140202833862871) (lf 3277079)) (node (node (lf 129205167055019) (lf 117661971955796) (lf 129205167055019) (lf 129205167055019)) (lf 936859236700815496) (lf 7584129065) (lf 3277149)))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 15906218149) (lf 125358956118106) (lf 15906218149) (lf 15906218149)) (lf 5436448837) (lf 68727060930667)) (node (node (lf 10134659219) (lf 1105937) (lf 10134659219) (lf 10134659219)) (lf 35737953558553) (lf 120960574849172) (lf 1153054011731607728)) (node (node (lf 10805813403) (lf 15704342545) (lf 10805813403) (lf 10805813403)) (lf 139101174472861) (lf 68725987057741) (lf 141304224686305)) (node (node (lf 125906229502117) (lf 123157516910646) (lf 125906229502117) (lf 125906229502117)) (lf 111063963566275) (lf 12986944727638820388896) (lf 3309873))) (node (node (node (lf 1122439) (lf 3506557) (lf 1122439) (lf 1122439)) (node (lf 12819226791) (lf 131956697071716) (lf 12819226791) (lf 12819226791)) (lf 1695823) (lf 132507057823949)) (node (node (lf 810733704834072708) (lf 14227767303) (lf 810733704834072708) (lf 810733704834072708)) (lf 101717107974313) (lf 53332287348809) (lf 1040509)) (node (node (lf 6375858207) (lf 14227767320) (lf 6375858207) (lf 6375858207)) (lf 69823350956087) (lf 123709890928797) (lf 3416479)) (node (node (lf 100617059360931) (lf 128655343566906) (lf 100617059360931) (lf 100617059360931)) (lf 7822338331541218279556) (lf 9445746397716005191840) (lf 3375425))) (node (node (node (lf 1679505) (lf 12080021509) (lf 1679505) (lf 1679505)) (node (lf 132504104607917) (lf 138555109113976) (lf 132504104607917) (lf 132504104607917)) (lf 16040845519) (lf 62129856897103)) (node (node (lf 963870385950048390) (lf 16643981319) (lf 963870385950048390) (lf 963870385950048390)) (lf 103916399583387) (lf 119311441764553) (lf 139104127525053)) (node (node (lf 53330676293657) (lf 116559507521576) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866551) (lf 53332690001999) (lf 3162383)) (node (node (lf 828759099802173576) (lf 139650862661696) (lf 828759099802173576) (lf 828759099802173576)) (lf 963883583311200390) (lf 7584145509) (lf 3375445))) (node (node (node (lf 1695879) (lf 15033475168) (lf 1695879) (lf 1695879)) (lf 101167217803412) (lf 8265082710607389065360) (lf 1080995317913600174)) (node (node (lf 120407060603027) (lf 12885426193) (lf 120407060603027) (lf 120407060603027)) (lf 68723570810909) (lf 121510733373595) (lf 17114587327)) (node (node (lf 1351717) (lf 117659824472116) (lf 1351717) (lf 1351717)) (lf 106115691323553) (lf 140202699612375) (lf 3490073)) (node (node (lf 1053944578930204834) (lf 14227914836) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 50032947060803) (lf 8121098313) (lf 3342687))))) (node (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 4094042157) (lf 139652204838996) (lf 4094042157) (lf 4094042157)) (lf 120410282221763) (lf 13282196226605524254760)) (node (node (lf 1187857) (lf 15704342533) (lf 1187857) (lf 1187857)) (lf 1396149973103861782) (lf 1531274456747122708) (lf 7583965233)) (node (node (lf 120409073868947) (lf 14228267092) (lf 120409073868947) (lf 120409073868947)) (lf 106115557187741) (lf 120960977551514) (lf 141304359002337)) (node (node (lf 55528894308389) (lf 128654940913716) (lf 55528894308389) (lf 55528894308389)) (lf 9445602264933595545776) (lf 9371954918371161129118) (lf 3178785))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 4228259887) (lf 138553095848026) (lf 4228259887) (lf 4228259887)) (lf 14027432139) (lf 110016382146554406048989228)) (node (node (lf 46732801122323) (lf 11275395112) (lf 46732801122323) (lf 46732801122323)) (lf 35737953542185) (lf 1540282755513507862) (lf 2089175)) (node (node (lf 12684894365) (lf 16644186232) (lf 12684894365) (lf 12684894365)) (lf 9298023808194401697948) (lf 123709890978005) (lf 141303956119745)) (node (node (lf 56627600613411) (lf 136351656640566) (lf 56627600613411) (lf 56627600613411)) (lf 55531042086981) (lf 141302345490649) (lf 3506485))) (node (node (node (lf 40134926082057) (lf 3506559) (lf 40134926082057) (lf 40134926082057)) (node (lf 62126769446959) (lf 16107044966) (lf 62126769446959) (lf 62126769446959)) (lf 6375989319) (lf 139104127590573)) (node (node (lf 47830433718291) (lf 14630838362) (lf 47830433718291) (lf 47830433718291)) (lf 106115288703145) (lf 66526426882073) (lf 1040475)) (node (node (lf 14966579355) (lf 835608) (lf 14966579355) (lf 14966579355)) (lf 106115691405495) (lf 9298167940976811344076) (lf 3383707)) (node (node (lf 26940786663461) (lf 109964048269376) (lf 26940786663461) (lf 26940786663461)) (lf 47833655337027) (lf 7315693605) (lf 3547567))) (node (node (node (lf 253969) (lf 12483338298) (lf 253969) (lf 253969)) (lf 1482805) (lf 53331750395977) (lf 69826438291503)) (node (node (lf 84626873552489231146975240) (lf 17046757502) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 103366643761306) (lf 123709622493385) (lf 1153060608667254972)) (node (node (lf 864779649745649808) (lf 11275124776) (lf 864779649745649808) (lf 864779649745649808)) (lf 9371810785588751483038) (lf 69825364451415) (lf 3326223)) (node (node (lf 102816082665643) (lf 125357748158536) (lf 102816082665643) (lf 102816082665643)) (lf 119310502125705) (lf 7584145481) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 11611234469) (lf 14362132566) (lf 11611234469) (lf 11611234469)) (lf 129206509461699) (lf 131407411765419)) (node (node (lf 663569) (lf 16643981317) (lf 663569) (lf 663569)) (lf 855785096552431766) (lf 121510599237781) (lf 132507192107185)) (node (node (lf 981886983818403986) (lf 14630920282) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021045) (lf 68725987057755) (lf 141304358969537)) (node (node (lf 125905424130211) (lf 139650057355316) (lf 125905424130211) (lf 125905424130211)) (lf 9445602263833815416992) (lf 53332690051153) (lf 3391779))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 11879702699) (lf 128657893703776) (lf 11879702699) (lf 11879702699)) (lf 14027432133) (lf 132507057873069)) (node (node (lf 46732801187861) (lf 12214919222) (lf 46732801187861) (lf 46732801187861)) (lf 66524279119913) (lf 14967054551) (lf 2039929)) (node (node (lf 14832607389) (lf 17046839422) (lf 14832607389) (lf 14832607389)) (lf 1564735) (lf 121510733455565) (lf 9482761497348356702400)) (node (node (lf 56628540137507) (lf 109963645616186) (lf 56628540137507) (lf 56628540137507)) (lf 117111747289283) (lf 141302345474265) (lf 3424567))) (node (node (node (lf 237585) (lf 1187845) (lf 237585) (lf 237585)) (node (lf 106114751783085) (lf 131957099724906) (lf 106114751783085) (lf 106114751783085)) (lf 14966989007) (lf 9298240007368015970476)) (node (node (lf 47832447049751) (lf 15301927012) (lf 47832447049751) (lf 47832447049751)) (lf 864792845495992488) (lf 66526426865737) (lf 745531)) (node (node (lf 8191210140627843104918) (lf 16912449560) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691372719) (lf 9298154428528259072156) (lf 3293449)) (node (node (lf 101716168335497) (lf 123158187999296) (lf 101716168335497) (lf 101716168335497)) (lf 56630687883331) (lf 15839568036) (lf 3293509))) (node (node (node (lf 647199) (lf 14227767301) (lf 647199) (lf 647199)) (lf 1387139475112755220) (lf 123709085573321) (lf 132507192090799)) (node (node (lf 84628054252200188107194376) (lf 11275477032) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35738222026797) (lf 1008925627905638600) (lf 17249067247)) (node (node (lf 1335331) (lf 138549740404776) (lf 1335331) (lf 1335331)) (lf 35738221944865) (lf 123710025195727) (lf 3277077)) (node (node (lf 129205167038635) (lf 136352864600136) (lf 129205167038635) (lf 129205167038635)) (lf 119311039013001) (lf 6912811049) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 12685025453) (lf 138552827412566) (lf 12685025453) (lf 12685025453)) (lf 1053955576194228418) (lf 129758144315562)) (node (node (lf 1712273) (lf 17046683653) (lf 1712273) (lf 1712273)) (lf 31339772813337) (lf 990910679573102740) (lf 1153054011731837104)) (node (node (lf 4093878293) (lf 15302008932) (lf 4093878293) (lf 4093878293)) (lf 106115557138589) (lf 53332555767885) (lf 141304224751857)) (node (node (lf 99517413531813) (lf 116560447045686) (lf 99517413531813) (lf 99517413531813)) (lf 13356277955) (lf 106389051217826615441096736) (lf 3195179))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 139653010145376) (lf 11745452199) (lf 11745452199)) (lf 15906480325) (lf 139104127639757)) (node (node (lf 117108525670547) (lf 12886007872) (lf 117108525670547) (lf 117108525670547)) (lf 66524816023577) (lf 48934106603593) (lf 16711884985)) (node (node (lf 6375612447) (lf 12482723864) (lf 6375612447) (lf 6375612447)) (lf 69823350956091) (lf 139103053766813) (lf 3219847)) (node (node (lf 96218610196643) (lf 123157785346106) (lf 96218610196643) (lf 96218610196643)) (lf 125907840344261) (lf 123709622460577) (lf 3391803))) (node (node (node (lf 9887797121271134814212) (lf 1089560) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 132504104607919) (lf 136355548954736) (lf 132504104607919) (lf 132504104607919)) (lf 16040714443) (lf 62129856929895)) (node (node (lf 118209782145171) (lf 15704580202) (lf 118209782145171) (lf 118209782145171)) (lf 11584834534455803985946) (lf 66526963769369) (lf 141304224653533)) (node (node (lf 35736342732825) (lf 102265856147496) (lf 35736342732825) (lf 35736342732825)) (lf 140200686117023) (lf 53332690034767) (lf 3244301)) (node (node (lf 828759099802173604) (lf 131954281152576) (lf 828759099802173604) (lf 828759099802173604)) (lf 118210990497987) (lf 6912794663) (lf 3178833))) (node (node (node (lf 1695889) (lf 14630469637) (lf 1695889) (lf 1695889)) (lf 103915996881045) (lf 132505178579145) (lf 140203773485231)) (node (node (lf 102815008792731) (lf 12215001142) (lf 102815008792731) (lf 102815008792731)) (lf 35738221977629) (lf 12765570287955624935450) (lf 141304358756543)) (node (node (lf 11476967587) (lf 105565196386356) (lf 11476967587) (lf 11476967587)) (lf 11806208974138999439392) (lf 140202833862863) (lf 3375385)) (node (node (lf 129205167022243) (lf 119860995244116) (lf 129205167022243) (lf 129205167022243)) (lf 972888033719779464) (lf 8121000009) (lf 3342685)))) (node (node (node (node (lf 873787397950718084) (lf 3252619) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15906349229) (lf 14630568026) (lf 15906349229) (lf 15906349229)) (lf 6241787981) (lf 68726792478821)) (node (node (lf 10403094675) (lf 1187975) (lf 10403094675) (lf 10403094675)) (lf 66524816023607) (lf 990910679573102740) (lf 1153054011597390000)) (node (node (lf 10537361557) (lf 15704662122) (lf 10537361557) (lf 10537361557)) (lf 139100905971885) (lf 68725987057693) (lf 141304224686273)) (node (node (lf 6641602578041397330052) (lf 125356540198966) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1613893) (lf 123710025212121) (lf 3375413))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 16040452263) (lf 136354743648356) (lf 16040452263) (lf 16040452263)) (lf 5436465227) (lf 132507057823917)) (node (node (lf 954848892909928580) (lf 14228185172) (lf 954848892909928580) (lf 954848892909928580)) (lf 136901614297269) (lf 66526963769431) (lf 1024107)) (node (node (lf 10805829787) (lf 14362001432) (lf 10805829787) (lf 10805829787)) (lf 69823350956079) (lf 139103322218701) (lf 3449251)) (node (node (lf 783718705347707014) (lf 131953878499386) (lf 783718705347707014) (lf 783718705347707014)) (lf 8412634141899923931268) (lf 9445746397716005126304) (lf 3408193))) (node (node (node (lf 1417373) (lf 12080685108) (lf 1417373) (lf 1417373)) (node (lf 132504104607913) (lf 139654620758136) (lf 132504104607913) (lf 132504104607913)) (lf 8781650092566125297862) (lf 69826572574799)) (node (node (lf 963870386419851398) (lf 16644104312) (lf 963870386419851398) (lf 963870386419851398)) (lf 105015911211163) (lf 136903762043093) (lf 140754468831452)) (node (node (lf 87045020344130017658339344) (lf 117659019165736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200551866543) (lf 69825498701911) (lf 3211535)) (node (node (lf 828759099802157192) (lf 116561655005256) (lf 828759099802157192) (lf 828759099802157192)) (lf 1646665) (lf 8121016421) (lf 3391829))) (node (node (node (lf 1433759) (lf 15301640197) (lf 1433759) (lf 1433759)) (lf 103366241058964) (lf 8855378520966094717072) (lf 1144046262788145326)) (node (node (lf 120409073885339) (lf 12886089792) (lf 120409073885339) (lf 120409073885339)) (lf 95509714830349899919622172) (lf 122610245001371) (lf 140203773386943)) (node (node (lf 29139809902627) (lf 119858847760436) (lf 29139809902627) (lf 29139809902627)) (lf 106115557171361) (lf 122610245099679) (lf 3522841)) (node (node (lf 1053944579064422562) (lf 128657088397396) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12175328519692063703115) (lf 8121098281) (lf 3375457))))) (node (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 4094009381) (lf 119861129461846) (lf 4094009381) (lf 4094009381)) (lf 129206375243971) (lf 1925227)) (node (node (lf 139273) (lf 15704563818) (lf 139273) (lf 139273)) (lf 1396146674501730326) (lf 1531272257522401300) (lf 13577312605488510795824)) (node (node (lf 837756402579759250) (lf 14362001425) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472891) (lf 122060489179290) (lf 141304359002305)) (node (node (lf 55528894341157) (lf 131953475846196) (lf 55528894341157) (lf 55528894341157)) (lf 9445602264933595545760) (lf 9371954918370892693662) (lf 3211553))) (node (node (node (lf 565253) (lf 3473785) (lf 565253) (lf 565253)) (node (lf 4228243495) (lf 139652607492186) (lf 4228243495) (lf 4228243495)) (lf 13758980293) (lf 132507057873125)) (node (node (lf 29139004497941) (lf 12080021511) (lf 29139004497941) (lf 29139004497941)) (lf 35737953542169) (lf 1540279456911376406) (lf 2089143)) (node (node (lf 14832378013) (lf 16912449553) (lf 14832378013) (lf 14832378013)) (lf 9298023808194401632412) (lf 123709890977997) (lf 141303419248833)) (node (node (lf 30239724216359) (lf 138550679928886) (lf 30239724216359) (lf 30239724216359)) (lf 97926681079912863791333380) (lf 141302345490641) (lf 3522869))) (node (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62126769446957) (lf 16643981414) (lf 62126769446957) (lf 62126769446957)) (lf 7449731143) (lf 9298240007368016167116)) (node (node (lf 47830836387863) (lf 15033171975) (lf 47830836387863) (lf 47830836387863)) (lf 136902151184565) (lf 53332287332425) (lf 1040443)) (node (node (lf 12819095703) (lf 15704342552) (lf 12819095703) (lf 12819095703)) (lf 106115691405487) (lf 8265136760400524181660) (lf 3178761)) (node (node (lf 3288670247) (lf 116561118134336) (lf 3288670247) (lf 3288670247)) (lf 47834058006599) (lf 1603340847750348836) (lf 3457347))) (node (node (node (lf 385041) (lf 12885426181) (lf 385041) (lf 385041)) (lf 33538661720085) (lf 62128917192781) (lf 110620845065368920025317422)) (node (node (lf 84628054252200188107210772) (lf 196625) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 104466155389082) (lf 136904298930389) (lf 2089087)) (node (node (lf 1008894837821505680) (lf 128654135607336) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 9371810785588483047582) (lf 69825364418591) (lf 3178773)) (node (node (lf 129204361732267) (lf 13422608456) (lf 129204361732267) (lf 129204361732267)) (lf 119311039013061) (lf 7584145449) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 12684992683) (lf 128657222615126) (lf 12684992683) (lf 12684992683)) (lf 129207314800843) (lf 130857723322570)) (node (node (lf 1187977) (lf 16644087928) (lf 1187977) (lf 1187977)) (lf 1515577) (lf 119311307415701) (lf 132507191877809)) (node (node (lf 1286173) (lf 15033171985) (lf 1286173) (lf 1286173)) (lf 139100906021037) (lf 53332555816989) (lf 141304358904033)) (node (node (lf 99517413499043) (lf 102266795671606) (lf 99517413499043) (lf 99517413499043)) (lf 1597507) (lf 53332690051105) (lf 3162407))) (node (node (node (lf 1613957) (lf 3195259) (lf 1613957) (lf 1613957)) (node (lf 11879702695) (lf 131956428636256) (lf 11879702695) (lf 11879702695)) (lf 14832771277) (lf 139104127639781)) (node (node (lf 83417800140907063963435012) (lf 12482723847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 66524279119897) (lf 999917878962077846) (lf 206716306915384)) (node (node (lf 8117414157133615939732) (lf 11274616856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356244535) (lf 139103053766869) (lf 3162371)) (node (node (lf 56628540203047) (lf 116560715481146) (lf 56628540203047) (lf 56628540203047)) (lf 125907840311491) (lf 141302345474257) (lf 3473719))) (node (node (node (lf 368657) (lf 1089553) (lf 368657) (lf 368657)) (node (lf 132503030849709) (lf 136355146301546) (lf 132503030849709) (lf 132503030849709)) (lf 16040730831) (lf 9298226494919463764140)) (node (node (lf 84022336846697872777953286) (lf 835591) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1116998273120780468) (lf 66526426865689) (lf 13946306041454304903226)) (node (node (lf 1318945) (lf 17046683672) (lf 1318945) (lf 1318945)) (lf 106115691372703) (lf 9298167940976408625308) (lf 3326217)) (node (node (lf 101716705222821) (lf 125357211287616) (lf 101716705222821) (lf 101716705222821)) (lf 56630687948871) (lf 15369535652) (lf 3342661))) (node (node (node (lf 9961593105864873607174) (lf 14228168788) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11363464596172608667668) (lf 132505178595529) (lf 140203907735759)) (node (node (lf 10404224882845128286226) (lf 12080021521) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723839311931) (lf 1117015867454570708) (lf 17249067231)) (node (node (lf 2617548835) (lf 139649252048936) (lf 2617548835) (lf 2617548835)) (lf 11806208975238779568176) (lf 140202833862875) (lf 3162391)) (node (node (lf 102816082649251) (lf 138551887888456) (lf 102816082649251) (lf 102816082649251)) (lf 972891882211819716) (lf 8121098341) (lf 3539287)))) (node (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 15906250925) (lf 139652339056726) (lf 15906250925) (lf 15906250925)) (lf 1053962173398221003) (lf 130857655943338)) (node (node (lf 1543675923) (lf 17046741118) (lf 1543675923) (lf 1543675923)) (lf 66524279136309) (lf 120960776315028) (lf 1085498367919390896)) (node (node (lf 6241361941) (lf 835601) (lf 6241361941) (lf 6241361941)) (lf 139101174472885) (lf 68725987057749) (lf 141304224751841)) (node (node (lf 125905692598437) (lf 117659958689846) (lf 125905692598437) (lf 125905692598437)) (lf 13624713411) (lf 12986944728738600517664) (lf 3244337))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 15301656676) (lf 12819226795) (lf 12819226795)) (lf 15906611405) (lf 139104127639725)) (node (node (lf 117110136283283) (lf 13422362631) (lf 117110136283283) (lf 117110136283283)) (lf 66524279021593) (lf 66526426882133) (lf 141303956054201)) (node (node (lf 2080595991) (lf 12885426200) (lf 2080595991) (lf 2080595991)) (lf 35738356211759) (lf 123709890928845) (lf 3227907)) (node (node (lf 100616656707747) (lf 125356808634426) (lf 100616656707747) (lf 100616656707747)) (lf 125908377215173) (lf 9445746397716005191888) (lf 3277117))) (node (node (node (lf 1286289) (lf 11274616837) (lf 1286289) (lf 1286289)) (node (lf 106114751766697) (lf 138554572243056) (lf 106114751766697) (lf 106114751766697)) (lf 14966972615) (lf 69826572574827)) (node (node (lf 819742003734659206) (lf 16107044871) (lf 819742003734659206) (lf 819742003734659206)) (lf 105016045559979) (lf 66526426767385) (lf 141304224653501)) (node (node (lf 53328528777241) (lf 105564391079976) (lf 53328528777241) (lf 53328528777241)) (lf 105015911309487) (lf 69825498701915) (lf 3260685)) (node (node (lf 792726454291169416) (lf 136352327729216) (lf 792726454291169416) (lf 792726454291169416)) (lf 963880284776317062) (lf 61029808136231) (lf 3211601))) (node (node (node (lf 1302663) (lf 14630821978) (lf 1302663) (lf 1302663)) (lf 103366442524836) (lf 132506252353741) (lf 1144046262788374734)) (node (node (lf 120407194837147) (lf 12482723857) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311925) (lf 122610379350219) (lf 17114718431)) (node (node (lf 11476983971) (lf 109963242962996) (lf 11476983971) (lf 11476983971)) (lf 106115691389089) (lf 140202833862815) (lf 3408153)) (node (node (lf 837765199746654370) (lf 123159530176596) (lf 837765199746654370) (lf 837765199746654370)) (lf 972891882211819656) (lf 8120999977) (lf 3277151)))) (node (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 128657491050586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315529805) (lf 68727060930661)) (node (node (lf 84672462880915) (lf 196615) (lf 84672462880915) (lf 84672462880915)) (lf 31339772715033) (lf 1761367) (lf 2089209)) (node (node (lf 12684861595) (lf 16107044881) (lf 12684861595) (lf 12684861595)) (lf 139100905971869) (lf 68725718556749) (lf 141304224555201)) (node (node (lf 8412490009117514285188) (lf 12214648886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 46734412128323) (lf 141302345490653) (lf 3391797))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 16040583343) (lf 138553766936676) (lf 16040583343) (lf 16040583343)) (lf 5436465223) (lf 139104396091597)) (node (node (lf 954862087049461892) (lf 14362001415) (lf 954862087049461892) (lf 954862087049461892)) (lf 106115288719529) (lf 53332287348761) (lf 1024091)) (node (node (lf 12819112095) (lf 14630469656) (lf 12819112095) (lf 12819112095)) (lf 69823350956063) (lf 139103322218653) (lf 3482023)) (node (node (lf 819750800968704134) (lf 136351925076026) (lf 819750800968704134) (lf 819750800968704134)) (lf 8412670172895966150788) (lf 9445746397715736690848) (lf 3440961))) (node (node (node (lf 1679517) (lf 12214255621) (lf 1679517) (lf 1679517)) (node (lf 7084346957107568115856) (lf 139654889193596) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1712209) (lf 69826572574767)) (node (node (lf 18143619768341) (lf 16912449543) (lf 18143619768341) (lf 18143619768341)) (lf 104466222637226) (lf 123709622509769) (lf 140754468831420)) (node (node (lf 123705863954589) (lf 119858042454056) (lf 123705863954589) (lf 123705863954589)) (lf 140200551866527) (lf 53332690001951) (lf 3244303)) (node (node (lf 58826892337187) (lf 117661166649416) (lf 58826892337187) (lf 58826892337187)) (lf 40136939708425) (lf 6913040457) (lf 3424597))) (node (node (node (lf 1695903) (lf 15301910628) (lf 1695903) (lf 1695903)) (lf 846777897163456660) (lf 8855446076609906966672) (lf 1144045712696787118)) (node (node (lf 102815008776339) (lf 13422362641) (lf 102815008776339) (lf 102815008776339)) (lf 95509714816837451367415836) (lf 122060556427466) (lf 1153061708313116862)) (node (node (lf 29140078338083) (lf 123157382692916) (lf 29140078338083) (lf 29140078338083)) (lf 141300197728441) (lf 140202699612367) (lf 3162395)) (node (node (lf 1417261) (lf 131955623329876) (lf 1417261) (lf 1417261)) (lf 113813212455107) (lf 7583899689) (lf 3408225))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457381) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7315234853) (lf 123159664394326) (lf 7315234853) (lf 7315234853)) (lf 129207314784459) (lf 131407546245323)) (node (node (lf 270353) (lf 16107044869) (lf 270353) (lf 270353)) (lf 11437260579666835849238) (lf 12544200349672429617172) (lf 141303419363565)) (node (node (lf 981871590655615122) (lf 14362484822) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665325) (lf 1810525) (lf 141304358969585)) (node (node (lf 95119098552483) (lf 136351522422836) (lf 95119098552483) (lf 95119098552483)) (lf 9445602264933595480224) (lf 9371950412022486253726) (lf 3277089))) (node (node (node (lf 1122437) (lf 3506553) (lf 1122437) (lf 1122437)) (node (lf 7449468967) (lf 125359358771296) (lf 7449468967) (lf 7449468967)) (lf 14832738507) (lf 139104396091627)) (node (node (lf 46731190542357) (lf 12080701492) (lf 46731190542357) (lf 46731190542357)) (lf 66524816023605) (lf 12617996333166656798742) (lf 1761463)) (node (node (lf 12684861589) (lf 16912621692) (lf 12684861589) (lf 12684861589)) (lf 9298010295745849426076) (lf 139103322218715) (lf 9482770506747171569856)) (node (node (lf 56628540153895) (lf 139650191573046) (lf 56628540153895) (lf 56628540153895)) (lf 117111478853827) (lf 123710025113761) (lf 3359031))) (node (node (node (lf 756683911430455428) (lf 1105925) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62126769446953) (lf 16912449638) (lf 62126769446953) (lf 62126769446953)) (lf 7449862223) (lf 9298240007368016167084)) (node (node (lf 47832447000599) (lf 15033491552) (lf 47832447000599) (lf 47832447000599)) (lf 136901614280873) (lf 66526963769429) (lf 876635)) (node (node (lf 14966579351) (lf 16107044888) (lf 14966579351) (lf 14966579351)) (lf 106115691405471) (lf 9298167940976811344028) (lf 3211529)) (node (node (lf 2751766537) (lf 117660629778496) (lf 2751766537) (lf 2751766537)) (lf 56630687899719) (lf 130307497435301) (lf 3490115))) (node (node (node (lf 647185) (lf 12885991488) (lf 647185) (lf 647185)) (lf 1387141674337476644) (lf 62128917192777) (lf 140203907735787)) (node (node (lf 84628054252196339615170568) (lf 1187864) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1548349) (lf 136903762026697) (lf 8523604031)) (node (node (lf 1008911880453079184) (lf 131952670539816) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1581121) (lf 105785658228184424664121374) (lf 3195157)) (node (node (lf 102815948431523) (lf 128656283091016) (lf 102815948431523) (lf 102815948431523)) (lf 114912455598217) (lf 8121016393) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (node (lf 15906218155) (lf 131955757547606) (lf 15906218155) (lf 15906218155)) (lf 129207314768067) (lf 130857723322538)) (node (node (lf 1319057) (lf 16912449541) (lf 1319057) (lf 1319057)) (lf 35737953558581) (lf 121510330671253) (lf 132507057660081)) (node (node (lf 2214830101) (lf 15033573472) (lf 2214830101) (lf 2214830101)) (lf 139100906021021) (lf 68725718605909) (lf 141304358904001)) (node (node (lf 125905692565667) (lf 105565330604086) (lf 125905692565667) (lf 125905692565667)) (lf 4765294659) (lf 53332555735073) (lf 3211559))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 12819243183) (lf 136354475212896) (lf 12819243183) (lf 12819243183)) (lf 15906513101) (lf 130307900350669)) (node (node (lf 83418980732527781374738436) (lf 12483354682) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737953443865) (lf 1777753) (lf 17249018073)) (node (node (lf 2214846487) (lf 12080021528) (lf 2214846487) (lf 2214846487)) (lf 35738356244527) (lf 121510733455517) (lf 3187075)) (node (node (lf 88858040197222780681601030) (lf 117660227125306) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 125908377182403) (lf 123709890896033) (lf 3506487))) (node (node (node (lf 630801) (lf 1187973) (lf 630801) (lf 630801)) (node (lf 106114751783081) (lf 138554169589866) (lf 106114751783081) (lf 106114751783081)) (lf 13893198023) (lf 9298240007367613317292)) (node (node (lf 84023517438318590189256710) (lf 1106022) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1116998273120780456) (lf 66526963769417) (lf 2072701)) (node (node (lf 53328528793625) (lf 98967321215016) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117047) (lf 1826911) (lf 3178765)) (node (node (lf 101716705222793) (lf 12885737536) (lf 101716705222793) (lf 101716705222793)) (lf 98531217785703672605851654) (lf 129757741613220) (lf 3227975))) (node (node (node (lf 1302673) (lf 14362001413) (lf 1302673) (lf 1302673)) (lf 103916265447573) (lf 132506252353743) (lf 140203907735727)) (node (node (lf 10404368998033204142098) (lf 12080783412) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860085) (lf 1117015867454570696) (lf 17249067199)) (node (node (lf 1306066984232058915) (lf 100067638165556) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 11806208975238779568160) (lf 123710025195679) (lf 3211543)) (node (node (lf 129204361715875) (lf 139651399532616) (lf 129204361715875) (lf 129204361715875)) (lf 7969930299079227113608) (lf 7584129097) (lf 3391835)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 12684992677) (lf 123159932829786) (lf 12684992677) (lf 12684992677)) (lf 1679437) (lf 1941613)) (node (node (lf 1812127763) (lf 1187847) (lf 1812127763) (lf 1812127763)) (lf 35737953558569) (lf 118761551593620) (lf 9445818464107209818288)) (node (node (lf 6241624093) (lf 1187942) (lf 6241624093) (lf 6241624093)) (lf 139101174472877) (lf 53332555767837) (lf 141304224751809)) (node (node (lf 125906229469349) (lf 119858981978166) (lf 125906229469349) (lf 125906229469349)) (lf 13624729795) (lf 12986944728738332016672) (lf 3260721))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 16040452267) (lf 128658162139236) (lf 16040452267) (lf 16040452267)) (lf 8707854109071898132676) (lf 139104396091621)) (node (node (lf 117110136348821) (lf 13422878792) (lf 117110136348821) (lf 117110136348821)) (lf 106115288719541) (lf 48934106603545) (lf 140754200232120)) (node (node (lf 4228112407) (lf 13422362648) (lf 4228112407) (lf 4228112407)) (lf 35738356211743) (lf 139103322218709) (lf 3350935)) (node (node (lf 100617059377319) (lf 12483084346) (lf 100617059377319) (lf 100617059377319)) (lf 125908377247941) (lf 8302034753247350751392) (lf 3350935))) (node (node (node (lf 1417361) (lf 11275378728) (lf 1417361) (lf 1417361)) (node (lf 132503030833321) (lf 139654083887216) (lf 132503030833321) (lf 132503030833321)) (lf 16040714439) (lf 69826572574823)) (node (node (lf 963857191810515078) (lf 16107233392) (lf 963857191810515078) (lf 963857191810515078)) (lf 105016045559963) (lf 123709622509781) (lf 141304224522429)) (node (node (lf 53330676293661) (lf 109962437656616) (lf 53330676293661) (lf 53330676293661)) (lf 105015911309471) (lf 53332690034719) (lf 3326221)) (node (node (lf 828755251310133384) (lf 138551351017536) (lf 828755251310133384) (lf 828755251310133384)) (lf 963883583378350214) (lf 1612349146650951718) (lf 3342673))) (node (node (node (lf 1433735) (lf 15033171973) (lf 1433735) (lf 1433735)) (lf 103366442524820) (lf 132506252353737) (lf 1144046262788374702)) (node (node (lf 102814874558611) (lf 12483436602) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311917) (lf 122610379350171) (lf 17114718399)) (node (node (lf 93469629776035) (lf 116560312827956) (lf 93469629776035) (lf 93469629776035)) (lf 141300197744825) (lf 122610245099727) (lf 3424537)) (node (node (lf 1053937981860438178) (lf 125358553464916) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 972891882211803272) (lf 6778593321) (lf 3318163)))) (node (node (node (node (lf 73733) (lf 3408249) (lf 73733) (lf 73733)) (node (lf 1433647) (lf 131956025983066) (lf 1433647) (lf 1433647)) (lf 6241755205) (lf 68726792429645)) (node (node (lf 1220629) (lf 1105944) (lf 1220629) (lf 1220629)) (lf 66524279136297) (lf 52232641372183) (lf 2040023)) (node (node (lf 14832345243) (lf 16107315312) (lf 14832345243) (lf 14832345243)) (lf 7084401006900703232156) (lf 105181121531399715726917660) (lf 141303956250849)) (node (node (lf 8412526040113556504708) (lf 128655075131446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042021443) (lf 123710025212065) (lf 3424565))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715651750) (lf 139653278580836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6376005711) (lf 139104396091565)) (node (node (lf 954862087519248516) (lf 14362402902) (lf 954862087519248516) (lf 954862087519248516)) (lf 136902151184567) (lf 66526426882121) (lf 1024059)) (node (node (lf 14966595743) (lf 15033171992) (lf 14966595743) (lf 14966595743)) (lf 69823216705591) (lf 139103053717709) (lf 3514795)) (node (node (lf 819750800901554310) (lf 138550948364346) (lf 819750800901554310) (lf 819750800901554310)) (lf 8412670172896167501956) (lf 9445746396616225063072) (lf 3473729))) (node (node (node (lf 1679533) (lf 12214902838) (lf 1679533) (lf 1679533)) (lf 8855234388183685070992) (lf 53331750412361) (lf 69826438324327)) (node (node (lf 48930482233367) (lf 16912539772) (lf 48930482233367) (lf 48930482233367)) (lf 104466222637210) (lf 136904298930391) (lf 140754468700348)) (node (node (lf 123708011454623) (lf 123156577386536) (lf 123708011454623) (lf 123708011454623)) (lf 140200551833775) (lf 69825498701903) (lf 3260687)) (node (node (lf 10994736881380318609451) (lf 119860189937736) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5436416069) (lf 6913040425) (lf 3490133))) (node (node (node (lf 1695919) (lf 835589) (lf 1695919) (lf 1695919)) (lf 1499191) (lf 1744981) (lf 1974385)) (node (node (lf 120407194820755) (lf 13422960712) (lf 120407194820755) (lf 120407194820755)) (lf 106115557187765) (lf 122060556427418) (lf 141304359002361)) (node (node (lf 55528894275619) (lf 125356405981236) (lf 55528894275619) (lf 55528894275619)) (lf 141300197728433) (lf 140202699612319) (lf 3195163)) (node (node (lf 3288703019) (lf 136353669906516) (lf 3288703019) (lf 3288703019)) (lf 120410416455883) (lf 8120770601) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b7254cc42715bd1be62e685cb086618ec03046eb83e6185216bc6f914561aec51886c114662ad454d8aa1156a1be451586c7142e13fc37c8a2b0d7628c455086eb0d8228cc16b8a990df92a8637c8a2b0d8e285c56480fb0d8228cc4878ab50d7628c443c8aa1061a018456c86db0d3a18f43208abd145d2b2637c8a2b0d7628c43608a3310f2243c3638a17156a231c564835b15320b7c36d830f061a0184378c4290a051bae37c8a2b0d8228cc463890f0d8e285c3758ac9145219bc51686bb14622ad437886df061e21e418680610db6190456a46eb956a1be451586c114661aec51886c7142e243c43c8add15420c3c03086eb09fa2b7e21486da95bb1be451586bb14620c34550cab50df228ac35d8aa114612b6e0f182e095b31be451586bb14621b0454c8a32956b1be451586bb14621b1c50b8531121e21e42998061061a1b045198ad905ba083c55a4ad98df228ac35d8a310d8e285c298890f10f214cc030830d0d8228cc34e86ef0dba190c31f8a6495af20cc40f4ad58bb2289a567c0cb01922a22404c81910112ade0bc85ce955b2aac24046f98df227d45568a330d462b545034aab8736172237ccacf14621be455581eb121e21e455b84270a82018255bcacf14622ab45198aab0df218240f881f303d6243c46388790dc21b6c55b82d905aa0c14187801b00c21004212808109321bb404c816902952ab65678a310df22aac0f881f303d6243c46388790d862ab450b840f081a101c00d808100c2040c2998ad295ab11fc24e8acf14622aac37c860903d6243c43c8ad505ce0c14187830b139601844be84270d3a1a9436d8a2f14be28a44cc8701054e2a0440f87390f3a09a4054893e95ab2b3c5188aab0df218243708acf14622aac37c860903d6243c43c842700c2047c56a4acf8df22aac0f881f303d6243c46388790d721af45198a17081e1034203801b01020184567810306ba04ac16f4ad58dba1bbc16f4ad385be2b460a484fe959f1be455581f103e6243c46388790d721af45198a17081e2b2400d8acd820613fa565c34705bd2afe55f8a2c900f2a2c514473d8e7a201a562c0c705052a8e0d382808eb72b143f146f9955607c40f5890f118e21e437c875b14661ae43618a31142e040407d8081152e0184306853108b213f23adc6f9155607c40f5890f118e21e45518a310d7a285c08080fb15921d6c03084fd155f10d43064aa3955e2b2c37086df0c5a189c5514acb8df22abc4878879023e2a5c56586eb0db92b2e4878879023e2a5c3064abf944e176451446f98df2141450b86c314661af45188abf0c5a189c561c69d14c92afe55786f90a0a285c3618a330d7a2ad451846f9955e2aac0f881eb157e285c3618a330df20b7a55fc90f118e21e42818ac914661ae45188abf0a660182557caab03e2243c46382d9158628cc5578a310d7a285c2828ac98afe15f40404aaf958628cc487887915722aba563c7390f3a09a2557caaf0cce1832562c7430fb12a9e0038185154d2b0e55582d903d6243c43c86b90d8628c450b830f00c22afe2988502956714c40304aab95560b8c463890f156628cc55f875b0c2a183c5558879157228c435e8a17081a0204560c35b05c92afe5598a3315560d741724ab9861e2a5a55bc90f10f2103c2028a170d7a28c4187830d00c12ace555890f10f21ae45188ab305c62ab635c8a31061e2ab2559c613152e0c3c1714aab921e231c43c8ab3023a2aac0808ab10eb628cc35c8aad14622a5c3094ab18c1e185410d842900c12aae559811d121e21e450b8ab10d7a2aaa559c90f10f22acc08180f7142e1b0c35e8a3314622a5c55aca990db92ace48788c710f22adc08080fb05ba2acc3078615152e103451880810d722ad255bcab9020e047c50b86bd14622adc51786e10c4e18b455eca9d14592ae650b86bd14621b0c5198ab7145e21e448780f3152e183c3338a7e956f21e4463890f05ba0504559860f0c2a10a455b801b157203ec20680610102086455dc23902ed2ae650b81070d861af408f8a3314621bfc36f4ab7921e231c207840b142e02043618ab586b628ca559c141121e231c43c823d010219c42298a330c261ae43618a31142e03ec54b4ab1942e1b0c519860f0cce2abe5168a290bc21a745174aad921e21e435c86c31462285c186840700c11d6e339867101011d463ad873380a61ccc3a84aab952e28c2396c72d000d2aa62078612954f014c396882b0e9d2a9641e87a6953f2a7c3ac4aa38dfe2992550c6c1153628ca54fc82b0fa52a762f68a2695371b7c54cc7010dfe28b453e8a2e952f18d43198060952b1034549c57d09f92a4617f82de951f0f44546c40907312a2e2ed8a26951306ac0d68a87800e01b4398882f0eb52a163ad806c95070e543064a818d5a178414d89d294ff28b453ec5e1145129ee14d86ac94f317844ce4a77832e173253ac9810bc22612535ca6b14d129c6153898e94d729ac5388197131e0ac44a84a7393f217844fe4a7194d60a7c14d819712a929be2578a5f09220ed4536ca6d140e133c4ee4a6d897612fc4f04a6b851a09d4534ca67131e0a9c4b74a67852a0a6c4b94a6594c628ec52285d914a5298e5318a350bc228e2531c5db0bda290a530ca090976289a52fca5f14c227c425d89f494c3131c25a8a0694bf27fc50884b1145d) (ReplayFast.packedGroup 6 0x2ba2605c2ad11cd30261f7856912163006361892a97ff133415986ac97fb1ab426688e697770fbc02c80550a9a15a42a543ef87de2ffa5adc7eb10061eba2cdcb5b0fb50e861e383a109421d6c24043ef9206241c2a78507012602342cd8bfd1802248c47d84b518121ab440e881f0e861ce43f187db094212041e0839b07de2eec47f4c098566239a602c69b0c6e2e6a600cc011206241c5fe89230a9e141c4738c05120e12d4048808d0d5a0a3415682b511de23ac0ed8917032e301e2ed8912980b12d4048808f103a207c3a187390fc61f6c5f6848311e602a447782b707120e2c1a1831511ee1afc4934bff9802240c4838bfd124612d42a7850700e601bc487858517fe23ec4738b910d5a20743a187e318072fb435288f297230244047828d05422e425ffc4b517fd3006481890717fa248c25a854f0a0e01cc037805900aa167448785850a9a1c1447d8bff91ce1cee15981590d5a165439d882097fb01cc037869d125616142c3852717f71ae44934bf997da2f2a5fbc0c702b2128c5fac7e30e861fec2ca4bf38d3a248a5f8c0a911cd2fbe402881c95d32ba42414bed818e128a5f5c7d9018e1d0c3f184a297c7031c05484a317c609a25f4c3a109012f9e2b685ba97cb15442c84be3900a1e6a5f0c91b17bf1b044954bdd85ce1b825edcbc9123d2f660a7859697af149c36f4bd589420f041f84bd382b22d0a5e8c4130a092f3e38086dc979b1c0436d47c18e261a6a3a0c7410f812f2e35088f29793176448b4bc7870e0c1447b4bc5851a1ab25e1c0c717830cb41414bbf81d22ef63d3883d0ee52eee1e3891697731b2447b43dd894a0f740734bb782a602940724731905e1cc25dac1570ea31d440364bb3840a08041b94bb1818e0a125d7c151066e0dc25d6c2c703b52eae0548484975305642cb4ba785d20dba5d2c2a705d2099a3a7c74f00a52e665cc892297470d241c34ba19726248a5cfc4af11ce2e7605484829737244c5ccc5db122d2e5e15686ac8e5f2e4c47f472d8e5e1cb25cac3c709412e465c888f29727179c48b4b91869e0e225c7c0a904d12e361f888fe86470e5421283bc86430c8c02d832096031c6c5c58ae70c7a2c025c5c6df0dba150459c4b3b88ea2cea573c31915cd2e26217842b0b912e165c28b878a76190436d4b8596061b6c36e853d15cd2e0e54c8410970310d4030853d0c992dfe21883b896fb10c41de4b6b96d62df44ab85f113c52df62fe85ef12c12dee50485d914152de65bc896712ae178c4b14b7996f217f42f58a4296f327a42f289e496d72dac51c4b7396de19043218b7296ef21a42f5888096eb2dbc31f863d16e72acc0308b7186321b7a5b7c6db0dba0c5c5594b6d942a136c5014b6b93d217dc4b34b6996d227942fb896296d317742ef8956956714cc5594b678cda11b434c4b65862a09da595c125086a2caa5b1c25b07052d8615386ac96bf1a6c5aec2310d212d6e39c87fd0b292d2e56f881e962b085c0304b138a621b82577c7430fc6128243bc6170d0921be55e84a090cb208c3f34805907a1f8a3cec84b003a2d2c445879d018e2174402828d055a0acc42c88650d4a224c58a86c50d721b0c3608861111e21cc441830b01f6040c13b8a9716b602ea402c79d018e21745a5888b10ee2c4c01180210d8a1ae436186c110c2223c439888315de0094011830b0d5a207c39c87db100a2bf4435852d0dc2185c31685c510f51e765a5888b10de1e7415086a710b91e7643788771696222c012802300421a8c43f88930bb61b1435c86c30d8221ec430888f10e6220c356862d103e1ce43ce87db04d6121442c886b06162d6e29686e096b3008c0108aec96af065c5aac6250b952d4e247827a96a3093c1c04b4f85fe09d23fcc2c304b60e023b1c7f90e6f01b439b876296972d2c06386a110b91a0634085969687119c2cb4b058fb620cc3fe487790ee031c2618b4310b921de257884b003a21bc5a5888b099a134c351886b10ee224c58286c50d721b0c3608861111e21cc441852d020603ec24a80b9152e2d3618586e096971a7c4374b4982060b925a3c63900c12d1618a86de8f23208c3c84b438d42222a5a0c55f0dd12cfe1da85c8967b18f434d4b3b8c721a6a59cc63d16552cde1ac82de966b2b643fd4b338472020239dc73b0ffd2cc63dd8b2f90661e72596c83310092cae31f80609653209c3bcc8030ef12c9e32f85d6964b14d4591c3b109212c863d3883d0f712c7e39d8820963b05241b2823505c51df6415877c9637208441187bc963305241b24b178a0e0b9c36f477f905e1dfa58acb15069e0d0c44986c510c12c5658a888f0d722c4a58acb1110c21b14589c6a511252c4618282de961f0c2c16f4b0d84e6173a585c1970b952c261db8060960f15dc2068504960b1ae4361888f10e6149c2b484fe87570eac2484b038c860182580c53f0db52bfe419883095fb0094010848495f72bac1334af9881e141257bc52309fd1e963a087a495eb0b24579c25b03b12ba657487da95e318dc34d4aef90b22bb61358aeb8f3a2ba639c881f0d592b9e18b80608e7f1cfc3ef4ae584d62b8e3ef8ae190061e8a56fc8330fb52b76161819703a52b6641e883a95af1c1436d4ad5876a0fda564c62d0db92af63f38823107d1f3e40d87ce956b2b5c3ce4aa1862a0e2a54dc705062a)) (q (ReplayFast.packedGroup 6 0x317e2aa857098bb15642cb843d0941316e02e805f063d3166258848098af09e413a81270175315601685cc98a710bc23c4c4f852e312e1968280988b062c2e54b6996d228d44f185eb12c12cce01e8b32985709443378698985300a40168496983b1b1c51b484b9096245a5efc8db01012f1e34e86a314212e7e08e8502971b1b244db4aa1949a1b1c510475990561d6241dc39508251f9e014812716711f76014802d09310376614891f122e307406e8c29071a1224627852d1206149c48784b1122e1274049808d113601cc2838c4b11fe0f1c34e892b1542156c62240dd8d3a141c1c68c4f0912149c487852d120630a45ef891f096201c4039892b0cf6156c5cf86d70da62f1c41f883b171a208c41e839b0fba1f9c3fd80dd090d2f1e48b8c29123e195c2448c4f0a4e243c1c6855b185613e43064b9f922e30a448f892b0cae12246278527121e0e342ad85070a5a240c62988fb18822f1c477883f10461f745cf4c53871a245c62784890a5a240c4958c290a4e243c2ad891f0cae141c62986e906722f2a629c4b118a50376251859501ba239a5efc91b0d3a2f7a629c83f1076208c41e87dd0fce1fec251859511ce314606e848298531a7462787131851313e4938c4d8d3a30ba625c3f707ea0ea41ec48219042245a5c6c093011a20fc41d8823107a1f9c3fd84a108ce0f045c64c3189ce2b52610c8230fb92a8648f892b0ab63052425c5dd122520862f1891e8eef208c3bb438d871a248c3edc69f120d1e9e3848c2e871b241c1c68c2118610e364838c211256306c48f848900e201bc293852d121e240c26386a7122e23cc55086ad103e208440e8833104620f43ed883f0f4e312c47d836506721b0448d862718521b5c14184890a0e0e34328860d09f20b7c36288f6871b225c041884f1136212c37486c50ac2157c241828111ee025416f82dd1512040c0f9838d0035312e38d8c2895430244047828d05360a5447d88ef0e362a823d8c7c30f61308660d891f1842312c60d891f07de024c047870d0b7a1cbe26e872e9897015402c854d1893245c5cdc5db0bce244c47f84d9184d12262448b9a988720243f44bdb81260244328865f0d2e189c48d448989122b8634e892a89132b842a4891f0dca2f6c2448c298126024434d807100e6189c33e8c2888cf12e42334bdb89121c4c48f8ae10a932f24489448987de024c244808f00aa01642a485bd15c22f6c5cdcb9b12452f6e489871f17b52e6e5708b9a984f179c56a88fe95c3242c57086bd124d2b865708c431892309a56ac093011a2b5240bc819102d31263e0891f09120fbc049808f011a015402c8917189a16f42a28c4b07ee3122626c9170f82247c02a80590da61c542e4854518970ed4624c5e311fd311e1ca85c895c301c40398ae1188e248c34e867a988f311c48b4b4b96961202623cae1187d311661a84a095c312241f78093011e015402c8637122e1f044918c4515c21512622c7190b791f0631b809301221f02570c5e70b920ed447f47df8fbe2b841344c439852247a600c0c705322fb419c8b5b050512264858c0109122fca620c091011e0b145504bd5954a1f622d5c2a505d209a2244c4890b56015402c8bd50a96301648b8c05187f178448f4c3385062b3c140475d8eba01b25eac4891723138c3974af1972223ea244c90b00aa01642a285490912248c60084e711fe1bfc578891f09ce23fc2f1891695e3024c04889170bba2bc23f1c637179d1226361892b11ce122448784af0122023c2838c33123e1f8c39784d9120e15445ea8b97104623bc3ff859502b223ec3828315071617ec16188ea8fc712bc3f14c338d86308449547e38fc6241c26c872e8fc7207441e87e30aa2300a610c701180b024c0488c0497ab024c04687e717a9301e2fc891e966b2cd42ca480190062002395c6ef0e5520c635689228e73005c0818bd08e571a74395805900aa248c39c87010e1a249c2a48c210cce0b7c48b84f90c1a1894603472b8dae015c02a872b06521c3c38587388e571cac3a1c7090e1a1ce661b89228e571a7435288f30dae243c17f88fb124e0b9c491872b0536141c049809118661a8c48384bb0d5a207c39c88310da2185c34a43ef8e860fbc5f94c3d8d7e23da61dc6170b9530e63858091011e0d3c15f838887df0fbc61bcc1b123d0fbe3a1854f0a0e0fbc2ce87070e1e243c49188fb0ae2239a1f7c74307de024c04886990cce30844934c35900a1fea619c66718431aec48d43ef98420fbc039806f0a5a14dc2c04c31924e30be35c892a98431a8c3a1c92b0e862fea604c90f09a6239a5f0c5fb11d52eee57f87fc8e870fbc039806f0a5a14dc2c1473b816a09ea2b8c4d30e750fbe02c805507de1d0c2b885790a891d0e5dd89030a9e016402a892b1812243c2a284f71842247c3a18be0978f024404786e906561b145e347438c4e024c048808d1852194434d89170dae1c4c38d892311f6131c615883b0e86207435685db0bd20a34153891311d623bc616c19703b530ae37486c506560b7c47b4c298126024434c86d30d29308661083ee984f306c4914c258bda244a611c6c11235308660d869f1245307e33d860c983b17644894c1b8bc2245a60cc179182f02a41354c15898a119e23385909827208c3d54c118bd223aa578caf11225303e2668c0d8152) (ReplayFast.packedGroup 6 0x24fa46fc49702521242461c3ef0a56230a46dc6bd0d7e26c246bc2090c1d234e25d84d31275233e41784bb110922fe00a88be919728bc50884bd1291231e30688a70c9d226e0b9889a918713d429788a700c122fe05a88bb84f209dc10b819c916f103c20384f507761242459c2a30306099a457c32d052e0db2455c40f0731229e306820f0c29228e0ac82af06e5226e105819a91330cb414b81a705022c841b648918e3a2e121d0c4b30741006e444801a910b21c444d487590da2262423c867108d20f642f883c90672244419482f90f220ba416c88d105920ae44a882a9037221440d481990d22062409c85b1025200e42988028fef22043fb47ef90fa1fba3f5c8570fd51f1e43187c68f8b21d43e2484f86862c423e1c84f0f851ede42687b68073009c01c402f909200ba3d9c01d0f65227e0158c92810308ac6364047804e011a024c0270091011604280310089004e009808080230044040400f801e020200dc8d70035226e45f801a913322ec00d48479166006a41ec8ab003520ce46f801a905f231c00d482d91b6006a415c8e30035206e469801a903322dc00d4813914e006a401c89f00351fde467801a8fdf232c00d47eb9146006a3e3c8af00351f16461801a8f87226c00d47b79132006a03bc077003501d603a801a807f00fc00d403d807a006a01cc039003500be017801a8f67211c00d407980f2006a01dc03b0035014e3db80528e9b1edc3a6406d8fee01b23a5c7f70e951d5640987548e6b204c39a479790261e5a003c81b000d1da640d87688e93206c3a446cd905e1b323c9c82f0f251d9e41787668f1b20ac3c6476d90561db20b7c83302dd1e2e41987ee8f1320cc3d94757907a1d5a3bdc7c30ef51d7e401875e8ec3200c3f5439190320e42366c82d0d990e463e283908ebf1f1c1c8416f8f1605ba3abc78902dd01b63b0806c8eab1d7c03640538eae014a3a9c75300a51cd63aa8052800f1cd40034acf80662b3a544c03515112dd638d8b7494df1aac5374b61854a2eda5acc29516b10f3e25d8b60819f00cc0674249811209220adc08702b502be01080ae819b00cc06641b1806a06c20d7c035035d0e9601b83ce804b00941d24469811611a2022c01f008902b601080ac9927082c6494cb18e2e325264bc2c5169d31b60488c6c990f0b0c6434c418e2e3102629c09318a52dfe0168b7e96fb00b45be43d9807e0f621eac03f07a90f5e01f83d688f3024c23c447d812611f223dc09308f502e601480b8817b00a405e40bb805202ea12fc09104bd0976048825c82c7023c0b14167811e059a023c039008d05a60478168809300e40244165811e059206ac03b01a9035e01d80d681b700ec06d40d9807603620dec03d03790ee601683b8817f00a405f4261812209820dfc03d037d06ee01e81ba877b00b41de43bb805a0eea1dfc02d077d067e015819e833b00ac0ce419b8056066a641c08f190520ee212883a864700b41914c858312064c0fb4c7f89862fb2636c20904c1276e0ac82a506dd208e02f83288f57276c1a48a03120621b43d5882306ee31b2595c6c313e5208e64b87ab9962276c1a48a03120621b416487ab04b61c845958c7e8f57276c1a48a030f5627d439186b90d8628044f9830517ad1eae4fe89db0686264c1a48a03065627e432b869f13e2156c374883f10461eac1648c8498db31b450086c316ea27ca662c6270db9325e12d8c97120621b46368a0116570c14595838a997f10343064c6d93b60d246364cbb88b2112c34c444d8d26113434d4c9793b60d245018cbf13b60d2465d4c858bb227dc64389770d3e27c449c8c7185262b124edcc7113b627e4481886d0bc6179c2ee89fd13fe27dc12d82c90e420e0c181830100c2191c5c4869a98eb2c7c3564c71920621b44fc8c71190a0c1418183011402018466189ff14e6176c12d847318ea27da646c6bb13f5321663889f9120621b464b89ff14e6176c12d89f7070e32146464c978592325c1c14cc38d3a31b264bc25b120629cc4ff82c90d6e13a464b4cc193f61aec5004cbd8c12140a3cfc8230f3d31c665e8a0318e232fe4ff8a730e3631fa65ecc7113fe1c3c5394cbb94061c5c63f4ca18ab6328265cc9db0bce27e265bc3a9073132d61d985d0996718bc30684250b9132c653989fe995f050c16f4b2b8dba2cac36f4cad8c5218ac0304cab83d60b723acc75900d9175610781f68453175414042278452089c14042f9814a0be41344c8999121742654c50b13e5329e2d9869a994b1a4c2178698994704fc1c44ca1818e0a4c1428b5b094d327e0b083868e631cc40034c8d991a0e1a3e5c7f70f95088e1118221050132760f882dc99370b9c64cc09f04d11f2641787c8992f32341c24c95860a1b72649c173033d32460ba82dc991f031c49c4abd957a2fb2646cc8305bd2a7e54f806c991707cc16e4c8982f2099a643c197169d321623b816118e9320e09d811902c932060af8101029531fe35c8a0098fb17644fe4c7b93e2130c49c4c798e4a11dc34c4c778ab6128a63ac6470d3531ce1d985c8968f0b9416e811d1561127e24f82848c8f18ec5a346458c8a017c3234c718e2e1c2c637ca0118db1ae45014c6b80ba016c3244c698a5a1b7c633c4ff09fa086c08e8a9900c1319606384c10949318e2a0853f00c1318629d853d00c1))) (q (q (ReplayFast.packedGroup 6 0x9ac134817905ea17344ec8a3f0592060c4b64e0b896e1e6c3d188050ef2129407383c1078e01041f989ee9c13125c2488d9918c6381e16f820d05c938162ec8a489a13027c054849714050bb61768d088bab0b7c17182350ba9380e1418df1066e1d6245bcdd50a46366427f88b70a0504fe09f81629c030d6416e4dff85ae1b2c4d94dfd832e18c4317827504f2049c0304dfb8d7e37e616b89b29bef243c008800f105d2a9e0bf8aa69beb00dc3998df3888604e45424df18506089414243c3878612926f7c0a104d12c2624a849702562c226f6c3b11b6137ae0088013007537a6014802d0935379e26a84c11421379631b86da9bc709641c34de18e321b7a6efc4cd01522e5c55a82689bbb12d42514ddb896a128c5f786ac9bb31dec3f64b8f854a2e3a6ebc21b063d375629184949b9f14f436f4dcd8e4613a41f78c55112214f45b84d059a0a14f46e74b038c822c0a1f7c3ef1b99374e014802d10da14dc24d43ef811e024c1f785be9ba314dc24a4dcf9a0a31a418b8c609b9b023c04985bc9b9714dc36f4dc9806e00cc25245ff8bfe27a26e3c4e30a463602451c8a31af131464328c2118a2128a6e2c39b18b1370e2838bdc9b830abc0ac83709b7f0e5421283ba9ad7366424c48a39ad6228a6ddc5e3149135ae1688b849a67063c2e545fd8bfa295a451c6c51ad629746998a3312da1c4c52b88a30be228fa451c96d0e2e27643898a57048e0ba44518dbb140625b438b89d905d236ac4a64dbb92da1c5c4ec871314ae091c1748dbb11472cbc3dd88a29b7725b438b89d90e26295c15182e904d2027c6dd852d1a0d36f63648a509b7712641da85fd13dd34ce3628d329b7334bc52d4db78786128208ac157022a16526dac3b51b6136ce04f84989b6313642484daf812a033a6d6c52d092936ae1548b8e99db022c6764da98d42267269ec87f1a7935961528d649b3f367c27e4da78c4a17226d2c89b0c25368e23285909b430ba44ed4d9f8286140a3c3c15b0eaa1e1a6cec597083616526cdc5e91485366608d809b017136566ca86ac9b2f17ec5074d95904e20046884d938c5a1b826c8c5fb13f9363e31685ce9b1b17844fc4d6b85a22e146b54d8b816604b26c4c41d0ea132a6176815906dd23be477800f0026004440941358a2a32a2077c4d31279025e09a809701dd361e00887ea9b0b00444164b5989a62e5a42ecb5910b9117e22f8596803f008400f879d01cd360e1da85d09b030ed42484d7f875e124264ccc99092935f6054894c9af7028c2414445888a12821cec759073a2a126bcc6c5131535de36f86dd0c862aca1cec74f073a1cc26bac6c5146535ae6b58d738d8a29726b8cd471a7d1d763ac8a850eba001c3a78d47073935be0ba81f49ad7341c36286c914a225b444a892b149235ac6b6c5df147d35ae564862d0db6172c10b8ab29ad305e46b3c62d0b9535961748d549ac7276419689a69ac31f7c2414d5f855a24b26aec4c70d5a207c56f87590eba2a143a78d47073a001c6adc0a315d10e761ce84809ab3131c3564d578a662dc26aac0a913b6354e59882689aa307a43074d4f85d205441b74d4d815609a26a5c13f070d00f6009800f00791da631885ce815f02bc3b4875c98cf1b7c63386da9a1b341429885331a1931a654b86dc973f14b436f86db04361f746348b9f0c5a1904030811d024e140c24c8d4988a220ea5cfc52d0dbe1b6c10d87dd18d22e7c09380611532140c04d8cc8973f086c29687dd092a12642738433077601841ca8b9e9a8f145c28987329a8b286c6a1c5d9143d3506571848695cb02a45728d3f89922e7269ec915119a1d4269dc5e91469228e451894c9a73141c2c84d37944234d62f48a1a9a67296c698c96d1a5f17a45244d2d92d629642f48a469a57190c36e4d298b9a172410c819a9a4f18dc3484d25971211e20c0c18104cd348e3168d2318c61b6a691c6430dba085c10685cf0c1e184c1d784531705348615586ac95df2bbc40e4d1f8c5a1b6c36e85c9086204ac2a24d1d8c5a172c36d86dd042e318a68dc45f0ea10cfe19f8aa28ecb1d940574d1997da268268bc3b50c5a172268ac3af0731344e4b685df1491344604580870b2d343e68285410a7e343654b8ae70db9242e4858013001e00443e24d0b8bea258a684c2471131341e36286cb1449341636d86df06322a5a681c4c91275340625b84b1127d33fe28983a3090133f64b48a3b0bbe291267dc5f512b933e64a985f5136933de67b82b1054e253a67bc955055625ca459c2e9116533d636286c3136133ce6798cf5142e158c5034cf58aaa156c5024cf3946628542a88a2499e30794308444b889611541fa4cef83e62d1a676c46508c21d42675c3e50d2933a635d881a99cf02dc189827699cb031c2534ce399c6254415a893099c70a8414f892c99c304fc0b24cdf8c8e018466ec3b70b9d336e11b823b02ed33660f98cad0c1d335e656860c99ab1afc35d89b899a71154228839899a3051c06d4ccf88aa0f62666c6bd0d762872665c333067e263a664c143020931560158c54998f01ec33d4c9388b219ec03d858498db00ac0148278976f01e403a8584970b1afc35c89c096232d6c14244d189a22c4426784d5127d2c464f084d3126d1346517894909a227aa465c8d31195238e49e80c7132d234e4698a070986) (ReplayFast.packedGroup 6 0x225438485b891030034005800905ce0bd441987150dbd1f3e006800b001238dc44a87cf1102223464d8833060a1c5c7218bd71c192fae25b8b9d0ac62faa721c7cf0012002c0068c9b106622044468e37112a217c43c800b001200347218e4b8d3e2212721c3050e2e1b7c283800b001200340158c971026214c006800b0012392c72188749c9b039c5de82849c97156c64c4e498e421ada440c7cf005200ac440885b05fe09ea722c6ad17de1292440c881193738dc64d488190be0a543e78e37112a0034005800910660c14401888111121c6c722886d099a02a436f8e478a0e2ba2722c00d00160024721ce0d1c8300b40148e3f8a5a126271ec2fb1c3b1cd43da4b638e362d8a5bbc02d004e38745bb4e3b896a1ab271cc4db1851374e0e88e1e90c70034005800910ea13946e947cf9c6e218c44a43a58f9e0e9271bc00b0012003434e8d099a1220b271ac0cb094538ce440801a9a13003400580090fee00b401585db1a1138c606c814a9c5f17844164d4f8662353a716c2ad1bbd2d0628384828cb7196c5a04e2b896a120a20dc41908361202088ce2b06de044408784829c57045c08984829c53194437444678aa2119a440c5e11101387e70f87ea9c4f0bc41334e2583e2183a711c00d0016002428385150fba21d2710c3390501387e0d388809c3b11dc1fb4e1b8292050c1704e199c26006a457c247115d384e2ec87f697c712dc5f14e11896e3002431c6c510c530565ca8c351829383636187c49c0712c42cdc1590b362e726e6c5d9003534760ac8bbb85ea16645dd86d09a13173443e4c9b8d72225264cc4b117da1d6c69f462188a2140a17bc62105ee1b4258ac4d7092920e6318862f00c120de02e805b0c991fd61e583cd150d1f4618d831d00c10296052894c8e931b7436d85cb02562c522e1c5eb13dd02960528d0914921a844d3869f142a1ac4359828d0b862764063839b0e921f4450184b70152038c24283698fb21f84552877b05060da407247d1947e24ac44a87951a0e270470887a1861a0c3c631806108661b6a3cacb9f0a5a1b7c36d830d061e10cc0304749818e0e6c49588950e92280c68e83b514a227bc1e384c11256225425287e5165e1b1c5128d77193636b23a4c0c71256225425b80a901c6121417382e90fb21b7436f89c1154a2c0c08f828306560b7a2e1c69f142a1a844d380c7014a342452486b1051a24ac44a82c90b8625b44f781a7050a1ea456f8d13147e2dcc6e683b5144a28cc50183f98a1234fa052cd0907361a844d38a490d3e28541468a5d014a28fc1fc86170b96253406387490592170c4b689ef034e0ed41428a030f5212dc054875f95be12123a4c94d02f20e6c4d3828d13b20bd4071826714061e6c1da880513de0f1c632473d8bca25b2396c4b71755187607d850287f32974684839b0d42269c524869f142a1acc14683f913de170c4ec82f5078e253406384c101c6280c30e87e50949187617a8aff165e1cf464c45c394920b24254c5eb12d90fe60528a3f1a120e6c35089a714921a7c50a828d076a280c1fc89d9059225344b680c7096e02a40d3828517aa12121fcc69f142a34240528a3f076a280c52e839b051a0bd4071894c8723189434840e3896e02a43ef8484814b2974684839b0d42269c524869f142a1ac4359828d1252238468982c913b2253417a80c70e5a061405282690f362a9440282851c0a295c2ee85d313de038c1c880410e8a380c21c83f902a628cc220c47707e90e4668981c107b60114071415387260f62071c6a1134e0a3434f8a151a12344c16489d9129a031c17a82690f362a9414183371be21e7c41a87a30ef21ac4359892911c2224c0a980e3029a056451983910c2e187430f8a570e661e5421c8a848723344c16489d905ea1ac43598e050e7a295c0bfc4770b7d02960c2817f05ea027c05480a50142280c24a83911072170c39e4391818e24a447088930ec2110439e8835106e304c1428df10506174c19b839107f228cc6ea83fb8d7a28921fcc4bd0ab233921c8c761018e0fec3aa8a890fea0e4425484a507f212f42b3473d8a0e1b421fdc0530ea61f4400383cb0ebe1aec1fd44418ec2186c30f80530ea61f4400383cb09521d7c22083fb8d7a0fea396ca15018e29744ec82f5038229241cd828d1252238444982670f421e6c3d18b2f0e7a2a9440287790f7617141428df10506185c30e86210c3e17742e981ab066e295c4f78749008a054c399874f150a10e43ca80a10e5a0e4422084a88f2b285414680e301ce056425b8a33140611dc1d3869b07b2073c1fa4153814a054c071474985ea1d1c3a487330f2a054c12483729adb177c4b64d099c1a2924684896d1c2635b431b8e178bca295a709c96d149217246b64e119716382e2ec8a569a13292435089a70d3e285435886b3051a0b2468489d89c13047c1714d0984c624ac44a894d018e342470889c11c261dd43d482830656382450184b71c1603941b482689c27253468482631256225456f8b2f04d20b9c36e86df0a0e384c5018e15896e2e72709c49718c6366410782e29c230cb41748283158f2b1c3d44e0d8d662534684869f142a1a844d380c704c629241468a5d1c1a1e6c7058aa514060a14141849711be069c1958d9912da0b2470789d9065a2702707c2df05ca08341944e0d851a)) (q (ReplayFast.packedGroup 6 0x2dba01ec0090079335e0048cde995b00246914c9b8012336263ac00919dd01de0048076976f00245db4c6d8012335a461c009118501d600480748077002401d4079801201e201fc009007d318e0048c628c8f00243234c61801231825a3c009168d315e0048cac98ab002462b4b8b80122e2a5c0c00917012ce60048b38960300245804b7380122dca448c00911212b9e0048ae696eb00245ba4ab380122aca37cc0090df101860048060956300245584a9780122a5a55cc009157100360548159001a03ac6b8874700892f9e049808f17cd30a63fb87ef0bba2062607c42508212c56159815901c52b0663a87bc90930474082427d841607d2015cb1500561c5c424402b962a006c0158009181e2c5418a80770f862d1436e8ac1042a10d412f80610c9204a40cb827c981f0c5436f8009062a30a41c587c3181e31a458a80750dba2c0c21a8649043209f40b28537017530a658a802b0035303e58a801b062a303c015838a981f0c5409286de80570b14161802b10592e9e31f86dc968304841c34b15962a0b1441682c30fd61c6c18a8b410db92e76092816496ef047c0834b418c6e2c6e2fa87ee962b1f0c38d83150dba002459c827702521b7a560c627003618b470987ee954f09dc13d82c7033921c60048870912b156c2c8488d8e061b6a444c2f50da121f61d1839f154d21e60b185ba8887129422184a282670314251813301c921c638e8d0490db0d3c434c2bd0515217e06380e4803b1a242dd400d85e20614136400b878e15442504009801a0024005801d0fee315443e86a110bd219e22e83f090bf176c41645638ac6128a42dc15901c9215e1ec83f08f9f13a435b46b38aa2128a249c5150901089627e822188b21832015c5fb0fd5009e1128026805305b4133402784420db200ec00d0012002c6848027003a216c014802b0d6609e21eec30b04f5009e006800b0012009c684885f0f9e0f7443340278926009a429c4b717d9124e00e885b051a31b2013c01d10b61f3c4338029001a002c004802b004e304c3d887bd1052124c446827904f60b1c17387eb10060dbc1b6824702b222245bb8878804f00340058009004e1ef458f8857105a124e42987cf10ce0034005800917fe124a42bc85f0502007442b885a804f217c140801d10b61f3c4338029005609ec173802690af00a4006800b001200ac13c82c71c3d007600e885283030bc40c0484d86b60b72100c2f104ce08041b64027804e0db2424c01b1c5e1fda3eec2f104d11cc60f882e4892730a443a43c3847a0d921b4c1f115810be6147833701960a0a0e2c2f31a99009e12081a1004e00ac0e281d510ad038e3568b1b06dd00b6147832d174d007642f87cf10ce0a3c006800b0012038c41682f910f20da4283886d10661f7443a802d10e2130c42f82f910f20da42838009001a002c3e78867051e038c416886d10661f7443a802d10e2031c17a884d109200745cb881f103a2cbc55288051bde099c1418df1050a05b46f484a517da138c6f9886907861cc2016c02d0052135c249486d8012003400587cf10ce217c14780e3105a0be443c83690a0e21b417386df0e3238ca436c84d109200a4006800b003a00246ef88751bd22c5425784e310e22e5c43480c7103e20745978aa5100a37bc13382831be20a1425283c317da05b43988df286d30024005800d0f9e219c42f828f01c620b41b48c0f10d922062f0801a8fbb0bd46ef436985f221e4006800b001200b401483690f8a148c24c436985f221e4006800b00120da435e883286d314dc3ee42f9801a002c00480e3105a217c13187cf059a219c14780270056134c0ac8b97103a20a4552874105f20a041b881a10482374a17cc0090016003417c883301c620b442f87cf10ce0ce444a83690ae22d0443a8e410f8a15444404b41801a002c00480e3105a0da42698b97103e2b7c69f43698012002c006885f0f9e219c19c88950a0e1f74436836911031a8c44245b98aa231fa17cc00d00160024071882d09a6217c3e78867172e20a43a088271002207c5978aff02b2162414782f505f2099c4ed8bb3066a0cdc2dc815909a62134424801d0ae21b442cc843f1b11038e42f87cf10ce038c1eec33907b9218e17a80a90a2a13246b045b99c4621e222fc55908bd038e3e788670012002c00685b910660bd4071887902b2217c1478d5506de21d43de8e3918262b1443845b9801a002c0048e4b0f9e219c071887910be00340058009097a0da443a8e410f8a154460083dd8d3a22521b4c85f018e12f43e7886702b20a3c426801d015203943ba877315be2cbc5528805173a09a41418df109461294289851705e237d2071c85f0f9e219c147800d0016002434f8871018e0f7438a8863015212dc1b48be30fbe09a4071854f0a0e1e8c40c877909d203940a685b886d31a7c43883dd10c612dc054885f018e1f3c433828f11020da45a040e3896e038a1eec85f0d3e21c406387cf10ce0a3c006800b001220cc17a8c9b095e1394274886d10d2038e05480e304d21e6c3d188050ef20f7264dc7cf10ce0024005800d10660bd442f869f10e20a3c0148c9b0a0e1f7c43a8dd50d7a1f123efc0a9096e1f7c5ce4c9b8f9e219c17a885f0d3e21c4063828f005a00a424d886d015212dc5f182690a9e1e6c3d18aa50ef20a0c0728339029a) (q (ReplayFast.packedGroup 6 0x30c438589029807020c6044bf397e601662448913104223fc1da86a5125601643688c2297e72fcc353890697f717342e481970e5623ac2fd891e97e71a84041849d104223fc049808d00e613b47284bc98912244c041890f00aa145430b8aab18b12e8617a8b93851e099a410cb93124620843958bc90e0e24ac5fd8489122620843e08ba0976b05445da4bc98126024434d4bad8e361a6a5d1c2a705ea2bea5cdc89b05b91b4624489130c2e18b43684863802a02e2395c4891226185c31b86d180aa249a2b3c0170209152602a8927103e2b7c041890f18b20e6c244891300b218dc61b4059891217244894055989a248c61b805900aa1ae4495870f10c630f202cc72b1206020c48780590a9220d458f8c4d1ab2248a2a4c0590106243c02a872b1206145435c86d112562fcc1738083121e14542448913098e2ba404f827b032e159a02cc055051a23ec24489130122023402c8923056230b202cc8fb109623ac15788e680ab01c4037807311de015402c88fb011f0a94473405980b201cc038806f11de1524479829311cd0166039807100de23bc605892280ab015449186bf11ee023c02c470b8992239a047c07300e201bc477872b1206020c48785150d9e1f8461087a5106a222435c88fb1256023c38588eb17460b9c6d588e68a9330e4617405980e601c403788ef0e56240c041890f0a2a34fc4734055987a01cc038806f11de020c487872b1206145402c80550d9e1534038806f00e61ae435d86bd1ab224ac48d890b103e2bfc44486d111f60b9c1a48ba305be0b742a4840f0dda13f25ccc0a9052609a2047c84b0e160b24047472b8e563134491484b8912244c048808d17591cae041890f00e201bc0398b9911de239c2698b97055a207c597872b0d72212c495472b922e020c244891300e601c40378b9911de239c3958499076a1aac24a8b9b09dd2e662448913122e309c041848912261aac5e483b509de1ae45cc4bc98912244c53b8bc88e57020c487872b106a2c7c5ac472b8a0e1ae444486bf0da224ac47d88f705ce1cac5d14bad832e2eb25f3c19717b70b0c13a4bc991d6245c24489130bd217ac4918c3111fd2e66351892a972312ec3594af182e6067217ece1d05f9225e0f9860e811f0244047805700aa39541c5486385fe2e8a425c6bf11ee01cc038806f11de027c6cc826905ce0bd416f834911f5122648b8e6109122b823e1c70516891e9e10182488ec70a944314709896231da2dbc657123e1c4c5ed458783b206fc048808d03b605c40ec454980de01542a4801503e604122a4c07100ae1f0c08181f489132e645e4891f01ba1b0448d86b9124e1c4c1f7c6270db5020e041890307de1c2447f848912461c7c61885488913020c481870911fe138c244808f012616dc3b1807300de394c62485868ec7024c04189030e1223fc271808d07ee0fbc386891f0106240c38488ff076a3092384c3ef0ec624ac3868709180e248a397c01502090fbe041890307de13945c889228913020c48185230911137e1218d0c81071d8c495872f11ce137c25b80830f4e248c5ff8af10d591e9e3b1892b0e5e212c493807100de01cc06e8be71cb9020e3978093011e1e9c2a785bb01ba1cbc3b1892b0f4e153c049808f0b76122435288f309be239c25b881d100a13c4552858912460a8404147a7903a20143b1892b09be239c25b8c028ec7212c5fd47438d420d92223c29901520bd45638e6a888b111c222456791d617a448b4083912e020c2b3472f9096249c35c87431255159e0638bed1be22b1422181390ec6159a26fc84b124e241c39789230f4e137a397c38d120e212c4938093011e01c403780730d7a242c2b4872f0b6d39a605d827a9097212c38a8e69124539ae19c8ac4980b103c27e484b90963014491484b87de13a447f884b11fe1f044104e698e3230da729c093011e16dc2b48e53120d399e5528ac49ccb1c0c36f4e638a5a1222730c5db1245397e08182e29cbb1af44854c2d985a23aa72dc2f504d11f563ea84689cb3040c2814e57837e07522a4c549123d2e8e048808f1745137e26f83ee9cab0e241a483268cbb0d0432e86e89ca7245c24e8093011a01cc2f388ff1ca30fd40a983f69c9f18bc1d6860d08ae0e62725c3431c96046c5484e4b856e09da721c25b0d25390618582dc8acf1b9c2b34be989962fa2311c6bb15fe2b7c28a84811af602ac31186d09c73005c05d4e3783e6184a70fc27904ea049c70f4e3384ea38be183830900c1388e13c82750b96173409384331c3f086c0304abb8c0e086455d8b469c270b7c172812b041a0182706c2c7008d37f6275804707e137d626d84909be710d409580609bdf37a429e8c61167237ae18686dc9bd31b7c36d830f1671377e54b831d0dbd374e24c85c704f5362623b84e30b6935de4798011001e004c41e480f8e36096c34d4623840e21f42108053101e188a6b8c0b5016e041a310c62109fd2c1625880ab1a462c142414d5591ce0044009800f100535361478280912b119428988949a47055c28b85949a1f049c05c4d0d848a1d423cac38f0941002600487948f4300243d047d180121f42684c0091bd52c0e0048b029073002441c4c69801231a2682c0091a1d33be0048dfc8e9300243a44b0980122c22633c00918cd337e0048d7699b300246864b6f8012) (ReplayFast.packedGroup 6 0x341c2f6869d14412f2e4dd86cb143d2f2602a85310a661f446344bad80aa377c36d4b33825209da570c0550e2e336256ac0550c6e31cc3a4497585921a744c589750d6d2b1e02a83b51b0217242e688df086a086403049758e2e24ae35c8988924f0b24724440b8032102c0fb492380aa101c030852901ea13fa48fc18b19b5246e07d82e2922f17644bf491384b631e2487c2a112dd241e02a86930d22096423a8c6115ce1b8a481c145013923fe7288055039e011a47dc055081e101c07d810300c22aec03b439380aa11dc2748e490b6a0b2402383f707ea0e4c5be48f78f8225fa479c4270825239e2588be4915f0a3c5e0487d9376216e4da85d9136d060e4da818312a5211e28284fd023e0412418c05b0a99208614c832d19511fd62ee85d913d11f6e4c289810bc625d23e0c9850bb226023c3c055001e3422287cc7d13f104d609a89f50a1e285a3afc75f146a28e42f189e28ebf1cfc52185dd13d11cfe2ec85ef13c9108e224842308f90c8e191850509fa047c395c4310a99166e264859a8e1702a4152885a8da3049c1944623947a188c5234677958e2b1233ac5dd13d9188e2ec8a548b6f01540088013001e20ca2c3c5df12d515266b2894a8a8f08ec01e45438ec624ea01ec055007912262ef895c88bf17c44b1402184ca00821fec2991cd50e3602a811b00c10a5e33a807f0ced09f62a1805d0a8d008601086228047008c43e4181806e1fd2072c4b718a103761fe8e4e814b0a4c5f14093810e1e1a048c4b908bd023e1518180811b135c6e840838d3a0292039c2331add01c60b9827c80df0154008800f00261fda02cc0550022003c009884680af0154599403d802200f202ac0dd00e601c4037829711de023c02a89230d42024a02ac09300aa0164481405580ae020c48784c700aa249c24489131836247c39585c907361ab440f8adf165e03942838c590719015e04180dd00e601c4037829711de1aac2c3809300aa249c1b384891226024404680570b961c2c2db86170e561b445d28549123e23dc13382e70dbe1ca470081f702ea07545f0470b80e601c4037829711de1224489882111fe17341da89030736020c48787a30e7e239c2648baa8b6f1224489882111fe17341da8bfd1205161e244891302f2172c04986d112361b04352892a8127024c2c3890281cb01cc038806f052e23bc244891302f2171c5ee826681270374039807100de0a5c47788f3051e03944918093095e1ab440f8b2f00aa249c41088ff0912244c1da8e630b9a05e46d9826a8b0f037414b80e511ce01cc038806f11de23cc1478923012612bc356881f165e122448980a9182e05e42e6839b0ebd024e07284891226208447f8ad5012602341fb839b01ba01cc038806f052e23bc479828f1246020c4878903098e20c435640e591ce122448988f30b6e05e42e6839b0b0e01cc038806f052e23bc41088ff1862240c06e828f0106243c05481590e16138448380c7090a03943bd87e08e17122448988f30b6e05e42e6882111fe01cc049808d07ea1a7c0a945b78b0e020c48780dd0912244c039807100de0a5c477882111fe30c4481828f11ce02a40ac8c170f461de407280c70fb5161e041890f0912244c410870b11fd015602a86170f82240c47380dd00e601c4037829711de020c3b1890e81bb01cc038806f052e23bc2db892301ba239c1498bca81bb01cc038806f052e23bc2448913104223fc2db89231862240c041890f11ce132405480dd124e015428a86170b9617240bc839b1a82305a06ec5b7124623ec2c380dd0e2e212c47b869d052e020c451484b860a1b7a2c3c5b712461a842db892311f60b242c345b78b6e240c3e0872b186d16de47d884b124e16dc61b484b8106243c26380550a2a185c425881f15be2cbc45788e700e601c4037829711de122448980a9182e121c0bc88eb873617422c3c091011a01c42c348af80e601c40378297181623ba425c083121e131c039807100de0a5c4778c0b0d5920c640f8bf10ebd1f0641088ff09122cfc48945498a0e15241c645b7812602443958bac89270ed424c42978b6e020c487869f120e0a5c47d8c41124e2f243ec88050f8220c214bc84b11d6124c350829711e520c634f8907180622ba249c5b7092623ec34f89071882249c5e487d9100a300c41888af97f2239a418c5b70d3e241c041890f0f83156c57045b79246122448989170b6e2c2c60845b78e5630fa249cc030b6e20fc58f8831122e300c42588eb0b6e20fc610848912261794249891f07361cac2e444938912244c41088ff1862240c041890f0bca247c3e08493124d16de2db8923115e241c601848912261ab440e8aa50d4624ac360891b0da22c2c47588af120e2fcc47986a31256245c19c8aa2915f16dc4918c03115e301c4934bb98a2a3162457cbf311e616dc4918083121e300c24489131812240c356881f10522b7c3a08bfb073631642428507013e22bc2e5827b0da20c2c5dc891a915f122448981970b8e23ac37082e7061623dc36288af12562f3448f4bfb89122fec4894c098b6e248c2448913104223fc1da8bfa980f1ab440f8adf1793015430b882111fe122448985c917920ed448145b797e623cc34f89070106243c34e8c4d1256249c48b855b067216dc3744c03904223fc24489130106243c60189230e17))))) (q (q (q (ReplayFast.packedGroup 6 0x132e4f384cb13f522ce4df898913ae22cc4b54eed939a0bd44bf4d139a2628fa775ca531dd329142f189ea9dcf27b42f38a469dcb08e4771c1ed02ed3b861ad835d00213b7e51f85ed14ad3b764fb89f91db7177c4ac4ed39d523b4a76ccb851daf1b144df4ed5847a08d43074ed39d7e2972768c14902821402767c11b020929b653689eb142212e45174ecd947a17b452a4ecb82ee1a940de4ec9945226dc4e789811b42250a763c9fd130a2eac4a34ec595ce1b82761ce331d830adc13a4ebf8d721b045274ebd90521d0436082d713a2260c4ed89449be70b1c6f94eb193da3ac452a4ebb858e09d22c3ca3d0b0e291a75cca5d1426156c5184d0b9a16282275bca290ab6282a702ce05147d3ad652b8a0f0ab628b2759c6c114813ac62f18a469d5f290c1e389e89d5b27bc6ddcdbb14ad3aae5198a0309622852754c6b90d762942753c6bb14993a96508855b145d29865308a3a9d471b8436d83050e51342e2ad8a269a07342c5044d019a06340449c84bd13e9340e5038d0313e13a8618780609d3f03ec09382e29007200c35288138d7239d2401c05b1d3e200c4094e9f8026003c6aa84cd09a621d429a882e9027004c00786bf0f8d200e009800f1aee04a409588130d5a2074552811f00ba335c19586b91cea1a8c4428ac510052a26544828090270a3414a827710253a760f581f103e601742038e9d1d36183431784350a060404081801300de37366e687ee9d3b101c0f585771d3a2abc7184e9d880e07ac0f98b070aee115c0818e3100f210c41cc4e9b80c2101c6204e998c1e18a461c891b9836246a6e7c23906c9224638e8dcf112139d60088e749d2f2acc18b85330a4e213c1a181011d2b05941c34ba786362e9a749c6211076140a748c4990922027c2578e8f95d609a2746c52d18c61b6c3168b03023a049c745c6210a0620ec24c4e898aa212ec2504e1d8e023872743c14305ca304410681f695af2b5c36f831916053a1624b88df017116762d1859d09213a0e207860c9d030bd41b74e7f82b228ca73bce731ced39f61a182de9cf708bc34b4e798242059273bc14908b208f473ac00f002620aa739c459029208f40084e718d321a4410a825c9cdf103c5fe4e6d8026003c00888849cd717ec4b1426183b2075c10882609ccb01841db8490924715bc4914e638cd6094434a41859932031c60b80a50a2a145c289870b030a38f272ac4350e2e39541c3812500c2398610782dc9cab10d410a80611ca7047c16f4e4f85920e0c1c28255024a0182719c31306220182718c4ff09fa03ec203806096630db4598826699570c346554e2f8a6e3992711ce23126a0a6c4984e2385660a844c7413f8b7e04fc2da4e1f8d921b1c4d84e1d971637a4709c6dd0db614fc3e84e0d83161732700c71718e937f61238dc09be7062413a4def8dbe1b6c6f4c63d0fa107be0f780109bbf14dc4464db3941e36ae2f08a0a9b0f0b8c0a081069b0b0c0c18080609adf1b846a0c30f061a018269fc6df0db60c3c5814cdd96063372663c07d198d34ee1868c3e9a1b1c0463c4d0b8bda283a684c2cf04e931f638c8c7c9a0b041c0308141061a079c16e4cef99de34ec4b04cef8bb6342a55dca3d0bea25aa02ac0551575337e02a8df299b301547064cd780aa384a657c0551c3d32b602a8e32993701546fe4c7d80aa37ba63cc0551bd131de02a8e2290e30154438400980aa00223d0c0550f411f4602a87d096070154581483980aa20e2634c05518d131d602a8d0498db0154677474980aa1d22584c0551611319e02a8c6698c7015466f4b9f80aa2e7a630c05519b12dbe02a8b6e98af015466b4c5180aa32b2626c0551935312602a8c7498830154636401180aa0042007c055001d004e02a8012987f0154631464780aa191a61ec05518c12d1e02a8b469873015462b47e780aa1f9a5c5c05517152e0602a8b809673015459c4b0180aa2c025b9c05516e5224602a889095cf01545734b7580aa2dd2559c05515651be602a86f8808f0154023404980aa0122030c05500c12ac602a8ab0952f015454b4ab980aa2ae25bbc2e305ba05045bb4c3780aa14bc29580609867085c0cf4c3180aa1f4436e8c2f843209ea616c055002636125efc0550afa15fc5ef4c2780aa065c58585cd0866387a612c5e11491308e52b833913a5306e02a8e2e8d0f015454b860e803b1a1c00e40d580aa004c6c3409981320352608c149195d14d602a85350a720182605c4b9172930262958502980f0ce43744c0390661ae44154bf38ab630025eecbdd07f629725eec6b90d86288a5e5ca550d72295a42dc055175a2fcc31686d9152e18d408f812910b60b8c0f98aa70c4e18b4532485b97ba2eb45e48bf30c4e2f2c316885a97e701545d686dd06361f44185842717e62ff6309860d046e07d25f9c05517e62f7436e830b175a2f2467a89c10fa2109c18d8c6102560c5400a810b0c26183411b867117c205a435186a50dea38c25f9c05517ba1b741858bad179233d44e087d1084e2fca5fdc5d913692fc62f4895297c30154008800f00261f1a5eec055175a2f243658bdd0fa21b642138be117e228825fcc5e114352fce37b860c97e318343658d0714360b4433385e117952f961968be3853630ca5f0cbad17921a746834bdd8d962eb45e482d10dba189c5e58ac91432) (ReplayFast.packedGroup 6 0x6ec1455065986e38c2831c4d311c9418660d9052886f18a42038473076214ac21b505f810e02241b8505d801e035282dc473086d3a868298cab1d4141663e886e0a0af1f4c23450559f362404263890ca0a70b7c16e80fb209d4146655904c9bf31b146fc4e4b9c660d0c72582dd209f07ac030504d956638c2825c407086d2bc61058af0a0931c6437150478276411608c81629b13148c6c45043880601da820c2b1056624b281fc0b509312ff65fe81991566364a5fec2170c5a06443e8840717f940f655986e0a0771b144b850398ade13fa636c19718da173a5f8cbf1136d40de8188c371ad5407e05b901e9cfb361473e503597961ae452389a513ae195c603503386023982818cc3709fd40be07d8328a05b00440fb502b93da0f1c5095001842e3d3c8008d929e973d2c36d5029861a2aca7aac35706aa004277ecefd0d823d52813c2e5047e04040085025969a06645595023881e0e6430684571f95408671b81f302ee1034307823b0cf5407e61b8498a03b13fc27e80fb0806018280dc103159a381c16f8505186e3d0c09584270a992a3e5478078a0330c046488fda985b003c61650178cd6389264eced519393d0e2928f42a02b1034334860c8eaf13bc24841a39c0e30da0bdc17b03461d5a809c409002520c602f8830a0230b7c171823503ed403e10b8328a01b004c0808504a01719bc37e4ccb9996358a6f1cde300c140262f2895ea00f306c73450058b5e0e1a801c46f1e6d3fae797820b1fd52a0e3338a82a0033d5c27c8e06895b00fc01d84ac9fff09646c2821c9ffb08343094ffb9dfe29527fccd8505c12dbe38b8b6e95b70c3456d4ff783ce0b927f9cff314a93fd62b5856f00253fce4f685ef14793f4e7e98a2a9fe30bfc16282dd04560e0a7f7c9e70bee25927b4c8491ed13fb64c98bb11271197e32f89b48997132c4f34feb98360b727ddc30103c63eea7f4c1b7047d132e5208a0d09962e527f3cd9f044a3e2c0094fe59932251a127c24f1fc10b6628182d90c253f8e2bf810306d23c927f0c1b3047d1a5e337870f0d2d3f7e27e84ff084a03ec0304fdd933e0ce44e84fdb83ce05da7ecca490b87170c4b6473d8e7a295a611cc2313413f5e4e7833913393f560f982e49fa714544fd4fd1820215bc2804fcf8d762902771cee300213f3671b80791f9718347c5867a9f433e844d142ed85da29727e4cf6d1d2620ec7e3c07d1d9d307e7c58225183d0bb64e08a4914ae25b44ec82ed134d3f164e7832d13393e666f389f89f1b3e645094de79f1a291a627c1a7189d24de49b8de7098627727e1c03d0f0e0a2a5edce3317b5358e6b189c09f8326fc4d9851513593a967528a5a9f7f1b147dec6b9137d089620682249f77092c10e4221881a08827dcc9b30ab626ba7dbc98b054e27627dacbe10d8a39d27d9c2b904e93ec63fb865700353ebe64984fc9f5b10342b584fc9f5713fc281857d10753ea65058bed12853cee2f2892c98f731ec50889ff096e252263dcf3b18f53e9e35f89ae9f4b003c07c8fa383ca01827d0c9910bce26727cfc56d0e1a3e5c7cec6670df92d060938b409f3734444864f99940e14544f84f9790763dcc2be86fc9f2b274c19689a09f233e444c94f93835a03240c04f91865a27127c7c2cf11753e3628a8a288a1f143c4fb4f8b8c1a08dc3094f89852a0ab44984f879f06195c7c2c6c513753e0e36289b69b9b003c03780111b993e06007806f0022176c3f74bab940226245d5894a83cb19cc0f2860e9eff03fc03a4f7d947a3dee2ed8a469ef3064c13a4f77933617644d04f758bb2274a7b9c45310753dc6106827a9edf26a419c898c83df07bc3074f6b81ea03fc7b580609edb13f47b285029ed7354403a4f699d9e09ea7b3ca13148e2e544f64f6582863b3a49bc93b097e24da7b1ca2f129213244ff4f619b7e0eec21884fc866726fc19989d68d2f094c34b4f5f801e04127aecc83070d3d6e2918b7c8cbf0cb44e646558cbe195c32a8a408cbf290c32f8a4a9eb30b1413b4f378ad6116a16dc3950c263b5454182db0a0a052479b4f5783d6184a7aaca0d0ab628aa7a9c3651e6705247994f51942626244d28c7112953d3e76a81eb0c1e184c206867a9e9b0b6c2824f4b95660c346314f4989ea183422c867a9e8f1afc4de4b738e2e2dca7a2ca331406262c4ec859b12993d0e29480609e8327ec3608a029e7f04a4095827a84f30ae413c437586ea0ddc2de4f3d8d8a280a79dc4cd096a24ea79cc70516e53cde22c80129e6b1afc4da4e7b847a39ea799c07d028220ec2824f31823e05040824f2f983609ea796ce0514ad3cae0a084fe9e532b34793cf0109f93c9600784511cb13c8e4de86bf14b13c864f785e714913c7e52b8f1d92da17945244f1b8bca26ea78cc9bd1e2f1b1452d4f15884a0e541dc4f13948e2964788c5e114a93c3e719827a9e1b35cc4df48518bc6294a00fc01f10a13c2e4e189cf0bc6274a784c9ab136e3c1e2f189ba9e0b228c4e04f0385d238b2780c83b072a01e20c1c18312e13bfe35f89ba9dfb201416b86c113ce29046058a0c9df7003c00d4e199c321fba538ca7113460a3c4ea4a7194ce29c277cca3f13de17bc52b4dbd9b7a3bde3628ef58d8226e26decdbd13813b3e04d8ece9de733544df86c9149d3bc67538a589ddf28fc4f785dd1491)) (q (ReplayFast.packedGroup 6 0x2764519824514ad466e7058a48a32f1a748ac87dfa3221a8438983ef0c4e1b7455991370a4e465c34f8213042e0b9c2838b751c22228c34d919b051a35e436287dea3371adc1f581daa3331c4c8c351978a6214cc5598b390dba46561099192a27744ec51451938d36113423c51918d3a36f2708c9ad136626bc4d489c1126626342ad8e10a31f1b244fd518d8bb225028c5c99313ea27c44e28977127246266d08b2118e1461e88b86370e913fbe7f78a36a30b1b244e84c8f991e27c28c1c6bf1381460650189d9131629748a78a32a2ff178c4d5517d971e24fa8bdc1971f6531de0c88c76a2f317944ac451f9756107c28f467781520a4c33b51779c2a25328bac721124e096c1f2869aa2b71b1452450458b7641142804da58c4a17242e58f151b49359627f85051e863c5431d85c88f47456c14c892e848b0ba4258815901520a946b28b8f1ac20cc4197879b0f462cbc40288010f7631741b98a85048a351a8b9c99d1786250a8b8c6c5142945be34e8b84a2db3c542e4516b8bc6279a4e1c5e3138545a678a91679f1645960388612a2c7380c4994ca99f22264c4e28939053227d44f889c5132624e4654916196422f0a8afc71f09d223fc35b515d8bbe259a5e1c29917852dee5bd8a0e91ff1c7c23b85bd0b6a04947a1816300fa01ec47f8ca78d361a64315867c9867096c0ec81db02e230cc0cf838b0432329a2d9c25b03b2076c0b881bf047608e434c85b30711456e14782931269245e48b8984a2b31a7476c51578bb228fa33ac6751479455604d811b017544c68988a3ea2a725343b1898aa29f1d8c4a64549a29e26b2199ca5d13ae0ccc2a4515194263ae44eb8e0312953b6676c8b8514b9453e35f8a00a29b26dc8a5c6bf148d3ef67de89c0a2932ccc8a4854c966710d45995149825604941c5514798721534599c42d0d350c4e1898b3285230a445725145802e443c28251438a622acc3e882190db9450663191170fa144fe2f8896ca097412c82c4b4596de1c5c1628315168a2acc89ec21904e944ee513895f8bbe257a89cc6c5147d44de3898ba7156637ba6f4cde90dbd0aa614882a9126144d600787eea26717744d551318bba27ba897c239037d44b652a865714b944ae51c8657147d4396872894aa25310d432747df940628543ef894ca24f19543298a50a24b148c891c4e509213bee0088efaa243036c04e511f8bc627ba868c00f21a144765fd89baa23705640754edb9db627da88cc52d18cd445e32085310db543d687a86fc98c31c146305115955e231a889cab30da606642e751118d92292a887c45308252c3624c901f16062c34370510d96061b842e78217063d442e5158159128944260cb8278a20f274414d899e881301f400b8409020a1412882c2b3125d440e6c984ff042e047403051018a4e1c0c63350ff80b20cb46bb50fd83263eca87dc32d1e1543e622b8453073201e287bc9b70bce26aa87ac52321b132fe3388cbea1e73d0c49184fc9f4b06543b441ef83de3e9403b50f18a5e30dc41c87690416183a877c40d114d43b61a990eb8d7e2f82874c40d118d0c96558820d06492abe2038aaea1cf0d441a985b6870309541c050e59402284c70a8988a1c719bc1a886fca1bf18dc86f50e186ba406c03a50df8e023d2a86ec63b0c8e03ec8184f5f89fe16ec09dc13b02323d7a86dc3ff00c1109e213850485df23bc1778be0a1b313fc24c81411d9d3f8e76a860f00e2173a30ecbdf0cde0d6c30e81a31fc5427e206909ea183189c86050d79872405286aca01096a284a869c6bb1425434600880130fdd068e27b81a29fa73f4c52750cf939a289c504899b21922502866c9d71462269450990c91295432e8658a0c97a33d7c0098bd0a19727445158945133e43260ac885ea18f05842dd48038022200a862c35b189201da58dc6bf1356207440289b71366302c4d740d5801e2c6c06a50c389fe3b3c24c50c1a1822acc5e64fe7881e3f9a860c05b0cce1a1c1068bcea03f016c80f50bf954a0a1a85ec3530afe1bf27d3cfa7142542ee1ae8ee10026003c43a50b9a0fe27b285bca970a6642d655c86de8e9b1d343e650b389a613344fa50b192e20ab449950af83d6397a856cab30da609541c150ab820601e2854c33b19d9429e2ad8c06997b03ec65e891aa14b1c745eb50a387fe100c1ec4bc997922eb2850c19300c1427e45390648fe728a425d8a0a8a3f014c3f9851ea13b0a54141509b9266426635f894aa12f149423885b4a12b176450750938c5241ea848c19d02e641ca842d0851cea20ac0f88e5e9a9705246a5508f846a0b7a745c1e305b91f9e2968b8b07de1b6c59c87e7023a3a2a846c63f062e1b8a6fbc0131bed33c661c866b19e13a0e6c28345070d20b604580870b3118766248e83105a18ac61c840f186e1872845cd8520a5422612b82c306221c941c1506d8c5641b2843c3071ef1421680a9085002139be00c8e6ea10b19ac0f75083881e229a840c6bf136d41fe35f89aaa0fb3d0c718507b880e38da83cc40720ef04a4030507590ea14544174903a036240c00750739236101c3095071881e405480b900ca0df03ec282491b92360182836c30704ae07ac0c9821ca0d71f4436f5069985a040470390309d073124741882ca0cf38dc64584071b092f6602987330fae2a142348bd88377) (ReplayFast.packedGroup 6 0x172a14ec9a712da253477a81a7053a031c5884b45a2721a745a28fbd0d3a2d146b9513992e21a746bc4f919f22091489c89710d4226bc4d689b3096226a455e854f131a456c4dd869d1382195c19c86e9107e21945f68932a2b726344d789ad136612c44d48abd0a9e44dc7e08bf7126544e635082450d3a35e48ad9139234a36f289cc24522e21a7489c85d90d8a295a8adc69d22b62af25adcbed16b62f0a8b8c69d1ae644dc6bc515b8a9e340435f8a1314ba275c198c9a51802252a122c331066626f4122856d1e2d23ae339870f04a618943494245866626f4475824490a33ce442850a5954a201417c8d4d09423cf60d58180848b0ccc4de86bf1e2e296479e8a5313fe28444de8a2f1242222c4ea88d904893cf636490c114993c1e16486b6971f13a48b74b5f947e18b4528437b896627b20e6c4e90e3e1adc23b8b5f0d36172c0088211039a066a199c331066615b41bd915b136d0dee19883330ada2e3c4e08f070e463efc2938b7316de42944da8ae70bba10bc1bd89aa9e0f27041318fbf0a4e1c5436d86df04360c7c0918f3d13563c1c8cc85dd13693cf638a91b1137636f43168bfa971f0cc4199856d0a9e46bc8ce8b8e86f713a42df837b0d6d2e3e38a85270dbe0b9c79e91b522e21b144f7918b171d46d638a84e90d8a45ba165c6b70d420b2a8d9c6271b7946c6274817ea35f0cc419991ad8ada35ca8d5c4e908ee249c8d4c0471ca130ce1648c33124d45be04186b6971f27645c7894c96bf1c7c23b8b5e997709443494ca38e420b2412d8cbb0b0a05246514c538d32314c349433386663e464db869d22b50cce199869d1f2246a44dd89c122de3efa8d4c69d1ae646765708dbca2df2dcc5fd4f9196ea3e448b789be9f232dd434e8d738d7e35ca77ac94d17da269a708c00f00263bd2199c3330d3a1a84708433386663e4434e82630d8a46728cfc00f0026004440c51138c5a1d2258bc0a5162e32627c8c69d1e793bd6008887486670cc4889854f066626fc4d4869d126626cc4d689af13821c4c701850707de3bd2199c3311f22444c34e83328fbf26442ee899a86671f7c1998a30a3171e6c40284b29f23098c3508f912315458e6768596a2271b3c35f89af135a26a47e089b30a9e458a428cb7514c90cc642891130a4e2af44de83311476467c526862d111a3c5a8cfc6c913790cc68898abd137a17041988a64a24f14a441c4fe38c4a1c3433386fd0d2218347f184771e29444e55e8a59157a3d1a428cabd137a23ac4284b3d88e62cf2856c0ab0a2e120a475c6bf14b223ac33f8f171fff3ce45324f038156120a475c6bf14b22dd45294851957a26f435f8abd148a26f413188eb13d629644288abd137a3c5c8608f02830b12c40c240e38976038a085c01502152c367ff8b0c9cab052472a46d98db232c2682c67f224d31467468c50970f1c645d38c3d1bdd224638e8891170e2b9a544c28301960324544400d854a00325eccd1117b106161498184997b004c7c04c338e4a30ca60accbd00c1240e08189028217341408544c5898a3052743ccdf215937360098dcc962b12ec58a4e5580f63a1a36cc6d91ca923ee30488fa87271c841c94c3180be30c202ac1f300a92c1628b8b04912b12c444a4fffa22645027f8c3451fe13fae02f8ffe9f93017c7f54f2b891e3f2268fc1491e551c2e264870a91cf142447349078e4a241a5f9c4bd17e533c66288d1e972b016c67844b389662e52862c67321893c967928acc801712e40054ccb85a2332a3d1c3670f45423638d908ca1c71c3c87151978a5a1242538c26314e139de15b8b64926f1aac49b440b80fe102a37dc6fb1ced303e1ca8c0e99bf086c66f43318d921b1452690c114b5038e198815101c5463e043808906e523ae4758abd1116236449089ff145e28444c389d514a609161228948a30315748acc1510b2935d62f089ba97473c4452348eb957a2e8c47586271aea26dc4de89ad136626bc4d48971079e0a9c40f8adf165e176c4da85cb0b9205e41cd82671b863162331c33b0cc61ba26bacabd174623ac86086271e2e228c79e918122b235d28c0c9cf230246162ed89cca2b345644c085db12fe46062e585c9032a0ecc5599102a2b30a9c6ac881f165e2e940bc85cb0d8a371652485db147d23ae5d18abd1b8a26dc4de89ad136626bc4d489b912e20f3c40f8adf0d82270438085db136a18dc63186db0a0e2acc62c821711d537165d1918f1b8a1b245154dc5a30a371436489829b8b3c0c55e8a5f054e1ab440f8b2f174a05e46e286c914193716356881f15be1b246de8a410bb628dc31b8bcd0ba2141c6e24f03957a30363648a4c97473efc606402180422e8a654c6252029303655e9181181a32a435f8a591312275c781894a995328043528ca8981b297c4de89ad21623f044998c0d12e12af68ac91970d3e2af28cbc7152323149c63351698c5a17248b485ca957b45648c8919f15c2465c6808f850d421b144db89b3135e26a4499898d0cae156c55e8c06a34f0ba45c9519f8d3a46448cb91591492295c8cf9157234b18b45fe85caa33f1a748cb915923222b848cf4cb5a23e295a36ac6d5196a1f42384c97d125e25bc06387089a33340450789471d6a34627d4cfa91339468e2148648a34317644e6519f940627048ceca1511262384494894d1316))) (q (q (ReplayFast.packedGroup 6 0x17944b68855114224b42ad833c80a71a7402981c7107e04ce4c5855b0dd20ce4350896e80a70e840e3883f106a1ffc26f80530d3a04ca151c2f50b960a8c2e441338bc603ac19d813287bf269c35c89a48677146417a85150d72222452b86171d52369c2e582a3873605e45dc8ae3172504ce30c8c0b0eb612c479e851517720f7c2c840eba332295c75a91bb0dd1014e34e81c7107e1ffc3de84df07420a8c0d78159054a02a40e084b10b821aac02987d90fc220143bd8dc918ba04cc0758085008a1d143a58759101a180c12183710676162a0d7c159054a02a425880c710be1c2c3b98aa5100a127c25240538382170430c8e150a261cb425890ad15fa056415280a91a22014c0758443035e310c3ca40538eea1dcc59788050f2a00943e687dd00a506be02284430e8a1d1c00283cb0f1a1ccc2eb82f1004e06ba24fc5d3093d146652e8eb9180d0a8e4a6855b0dd20ce428c41c789be0e843558245184221940e38973139624d470a851513ae330c4ec855b10a61a844c741c790ca137c34e81c713161a8438441c78d56091416b84df0962071c2f185e50d3a21943bb8c2107421704151851901520a940ac8e150e5a03ac28984430f2a18662ad858a8a331a8449842a390ca12c46e4828f0a3224a4151894c8a332194609855b1c42174c2504443808a1d3401242a382b212c44328c130eee1e8c0638853094a110c074855d0ba601141438745066a1d620e3c3a10d3a071c4c2898b233224aa0e3c69d09be0e8428c86590742137c30c84b105461e7c3bb86832332071c4a3468389620a8c3cf87771296071e054815901d6071c60b46198c32196651691991461186625888651842170435586592332251c7638eb50c32385232cc4b110ca308475c90e51756186660587950a26180c01287cb1019146628c82f50f3e45f22c5c6a1134d146e07d82e48a331d8c35c894c89bf0e84355824513f227d44e28977110e162c3de8835107e1a0c32c86571406330c30c8a0105ea222428d85191172240443589390d420a940ac89db13260dcc19b84de8d071a0c4e2461999861862341c9f50d0a1a0a2c5c3a113f2221c2c586570d071a74501458b8d5609141d089f9110e27142c58d0113ea280c34288450e82210c400855b12ee22e44358939067b0a940ac85970d060dcc1b882f105e60cf485446858ab646da2c5c9c513ea221c4bb88b9120221ac6618a010c3233942ac855d1a0224e415281590b161a0c5dd851b0a32137a2c5c2f506e61eec3df8aff102e22242c586849a172bfc4444ce5938a340449c82a50d42264c4328c1312723fb42e98ce48c33280430b861913f60da465f90bb233a3842661c6ff18c7318c5ecd1171a81221e4fe9199198628021d0c3a111ee0e8434e8f93110e28fc51a89cd144e342c8959095107e301c5ec5095941212c4488887b146a304c43284a1079a0f2c8dc8bd98d42266a443c3a1110e3dd20aac51702aa1652443c3a1110e4252442c40720f6396444248879f261a744438bd89bb305442cb4bd9945229242ad89430e16031c6d448878bb2221a385c4b10e16376425148878742290c8ae83a10d3a3e4c5168eb5160a12c452191b50f7a1ffc41f87f507421a7475a8a4314ae198c46a8887145a0f6c8dd86e90cc2251c0ac89db1b3a0bc45ec51bb8d42308a8dac1c1096224744438865181646d44a351b986720a3c54451b7980e1a844c949618bca25828dacc210eee1e7c00650298db640a436e51afa2a2188a8d6c35d233944d635d8a36a18b44d48ce90d106d343140818368a33b04047ea918aa26b0d6c770835d002644d28c5c07b0afe456c870517186b60d7402c515b881e4032862c67303e243142078614a1770d6c85d51518d723cb288eca4b1482176451b4f759eea273a84ad09514153e4e1d0850e8fa720c489443a18d5609141d087130da331e429885331a822ce436e43a18d3a3e4c1d0869d0d5609148ad8a5d14023afc20691510a0e140c07d90d687431a747c986ab048a1a743e985850286051c0a486a10a9e19fc88e8a1314ba28c45238a0113ae223c46e8925147a269475f83a11faa141c6cf840f176e304470386d101391f4e34e87d31f27262435c898a8fa71a74355824522b6284c52e8a31148e28044eb8a3d1d723afc3e98f3d8d4226923e9c4b1124a2374447867f06720e842838acd180a20cc0b587d3107e1ba43288c4d00b638c23e9c28f1826219417c8d4d05063e4c25043a1851e0ce425883a11e7a1ffc41f85912302198c37486610eb21f4c234841b0fb22a94852800315113cf66108c1310ca35ec17c8d4d094206b479e5151a2a228c28adc69d223b1ae45018a33229e2762837c40d20de435a7c8c6b90b6d2d1620781f300e92af655e856d168a25c44e0911d1f223efa899c98d10a624ca88ecabd0ad626dc4da911d1e2e44ca7c8c71522813c5e38f84e908ee1adc6b9ccd91ca12d165a28abd0ada35cc2938715175a36f26bcd095141135ce8d68abc981b3dd44e64b45957a15b46bc4245968a26f41228f16845b065c63b822c848b2d1412289871ae629646068f90a2732acc27f4c0d937a4694606422d83b6075c11681be9f232d1412289871ae629645d38a649bd3056414c8bc3177a217a5d3c701174e2acc6f48bcc9ae73d1c5a2c245168a3e42588c60f00e2) (ReplayFast.packedGroup 6 0x4182151d1370266186409991370de102c600382a3226e02c434e8ed286471cfc191845f14690c8e191873f9472457452143238bb2258451a42a38d56091400380b105460c8c39f87430e961dde52a87638d76292a3a5c5d91f9e291a3a1d13514791cfe18586ff0dba1b7c6358ab32286083c72f8e68864702c41918ed28cb328fc89f8a5686470c8c15186ab048a001c1858df30e861cfc32c919a8e7f00542998ab3031a39a232cc2a30646001c3558245061637cc350913b0ab602c476e84b10e86006400a8b4d18d639a40c681731236468c7208433085e0cac76883650e1201fc41f83d910ca196464d83ec864702c41918ed28e13156c32a465989421cfc75743238d560914003830b01620c8c0818e5f2022175410586530db90c8e3558245000e0c2c05882a306463b7432c80fb1cd22bc40ce8e4104320cac5a686dd0a0e44ec25886b11176027c384855b1e3a3ad23a1ca3512c228e2384c4830fb22b6468986558caa1ba232cd01105c6017c02d8af1200d0c8e355824506163aec0c98ab3093e40445a684330852040427e8659176d02c63558245000e0c8c28c869d016114660f987631d3219a4008810105c6424c60d40b1800e0c8c89b82a30d56091435087630f461d2c081878d0e1201f43bb80b10a321ac43a190af05be09748a38d1e8a331d8c3c6807d02061ddc058809f1a0232b402f84071d36396428286510a0e153c28c8edc8f471aac122800706461d8c3509137058e41b43a581030f1a01f43418d010eee3aec656809f024e18a42038e9b05b2141432885070a9e31bc28cc4830fb22b6440285190d723bd23c6c10306ca003c79282df19be4052341c07d0eee09cc72f8c110d051dde081809d19a2240a3a5c6ab048a001c19187630d4244dc3a58c028ec719ac0f88e988e97103c0038323226e1aac122874b00fa367c80685070a9e304460d8aaf0862194445583c11a02128443287ff107e14646fd85950d721d364ec8159129914664eb851913491d2e009836521ae017483043238d3a0c8a3a3c36900223b848ce47438206306c1378407013a3344282470995e2067410b8e5e8c070c2c30190af195601dc03a874286470a8c3558245000e0c8c8d786f183e600541858e411be60b8c07d8a971cd23d3c84843238d56091400386a10c321bc4384827b22aa0b8c16f81eb03e20d94191807d00ea347c33d80b10e172abc030470998360c1c20383231c32040c342850504423f2a378c6ab048a1bc40ce8af10432085c7a782dc8de31aac12282c703260c8c70c81030d0a41cc34182210b0a3f2c608840718351a1632791290de11a0e0818e312036141416a840720ee09da191c40f0646193c8948433180a367c32cccd30b090c8e2078c1f20463e2c7a483228c330c2c5e486190ca71ac413a46198c32067410c8f4f195518660c9860395662d343198c1485471a74151458f90361aec419458b8c7231ca2a1c05d00b6192a26fc05b03321be224fcc1b00c203ec808436b9cb220aa151c36b0d56091400382a31da50e868bc89fc86d71aac122800705461a841b58ca91b4e189480b85cb032206641d090611836018416d8365182201d405889028743101c1d684311cb2300a1b5c0070d5609141e482a30d420f7c22190610656127c14682d706d627144fe8959127237f473387b886d712c41b583a1139e29244a1855b17ed0e861d089d90d72275a1d0c3a114ae25344b680c7034e37f45908286893f306c8308cad04ee06648aa891b00c207c409480b106ca2d1428144438c5e101c7c58fcb183e3d2406e850502063f321e4c2c7184d0e86258855b17ee0e3e35c894a86d7379c28a89d7225a3ae428c883f10ca214c4a543318c5e246a151d1410616330c09982a306621b4c2998ab3204a39a40818e5f161e078c7a985d086630c2c5a68b030c82190c07d891b161e17540f68ad106c90a8e099830b057631dc13a9025160603ec2ea41338c5a40942e540078d5609141d0800713e2281c4e389790266330c2a18a128267001c50a813304871ae45094133800e28541d086ab048a4664029862d02663d2c36b8ab303d63d5c7a781c789f20b82099c62d1b263f9c4428d4080a71b0450640078742137c02989810d3a273c35582451492001c0d4865123321954316860d0c1e101c0f58132800f2924514800703531ae45234007949246645218da90ab62c142588915119a21fc8538339051e20fc4208843108a30843cf8c1310ca205c400874105f2353414184a1112a08040648753054606a41218007038e0e3c62c42a3922a21fc3a984a1119a34f467683c918ba164400381c706d600a20e3c50706da0dc4173858f10ee1b82029c6ab048a0b5c35582450742014c0e384430d3a137c25882a30d72454a151c6ab048a0e8402981c714ba3ae43508330838f19448cc8cc30546295c32a862d038d0a8e66191990ca2170432986571a0a2d7c0e3c1c722da1832029c3a10d56091402982a30887275c35c869d13b10cf635d89d08547466466189d313b21b044e889c3038f18b46618d670b920ecc80081339a8240f2029c0530d560b5c12240eb9c0e07da029c69d038e20fc09984df038e20fc41a83a100a603ac28c85151112185c15140eb81d60cee8a78a5c81d71ae479e405380a6071c41f84df074203ac25887ff0f7a)) (q (ReplayFast.packedGroup 6 0x111c47747dd8e3e369c3128f1520e22dfc1dc84752089167e00381011ac90dee8cf806f0bd6417202ac0070d560154199c3331579015600380550ad615bc1bd87230fba167c2928f430496221c6e6424b84963a0a3eec00706f61c8c42587dd000e0dec391884b1da60dec02a84431b0a053478a84fb10f60b8a1bdc00706f6149c3ee800706f6149c7a180550a5213d4769865583d620e4309437b80aa153c1bd86a113a63ab4287884116f6257c32a49d38d420dec00380550a9e21fc28788411d5a40d45bd895f907e2194429847a90ff1c540e3437b800e20ac76986a1000e20ac02a856f0a9e110c0a68f1509f621fc19583650f9a0b9c60d837b140628544d3898b0cee25321bdd035107e219435c8a1314020dec523482b8e2a2f6436f4055800e20ac02a8ed2910f2de41648255032a21de02481da90d721542e486198852018202ac007105601543ee447b92860efe8c6894680ab001c02a872308860efc60283b90a02103423d85bb02c2221a280cc05159a3f3430c8500877f110c2948f43107207ac7a78f5709f23fe202ac007105621dc350895f1da601542928f4303d60efc1e183651e9e21ac47d88c6877f414c66b8cdf09f2184a02acacd09fa3eb471883bf0022015464e82172041257e003882b0d4221dc4af8ed293870664803495f800e257c1b28ed512c318c483e495f8886001c80d905320c2257c3fb8fd501f620e480785ca92bf103c6028f4319be3d5a495cfd718460ce48d043bf9c32103c6028525077e231c45590f907ad23ce60689ce9177337c2e548958bc6295a443c85500c1221614e85ca90ff0b9443dc6090b9121de003882b020213fc2928f4319ae3b4c435cf4f03d6337c17148558b9a08642e44843820240e2420cf77133920d6417810120363f5403a482f80f601f48ad482b8e2a149c5eb902910960c3c6a0842f153216ec7e881628bef467c82e85f721a102fe081800f013a02fc3e647519106234448c8750903321ec46489110ea1205e21a864a8fef1fdc00d85e3103120364c489a512961fd61498c168fbb3fcc35c8ef88db31c5c36c884a86c70d8c7e147d99cd21f5e07d87cda11e0b8a12ec69b0d2208c412e47cb8bba28fa3dfc53316711e8e3eb84688f1b0fd41f9842b08f91d2e7c386c51ede1ba2116c2c70459098601e82608e87141447984fe8e7f1fd4384c6c1146d0036264800c8d070a3c14140bf824e02fa32ac6550d823f721d6c53315662c0c16dc1950b95001e34f8006853b086c1944291842e3272121c5df0fdd071e85b9028829b307c30c850281cb071c7ab40078d3a039450a8007029a2dd4121414d81ca05345bd41a9875a17220a6c0e5142a001c5b9824281cb1a740a68007058a1aac12282ff04ee03943908ff1192e0a440d4829d22aa0b8a14ecc8515e106a616282ff04ee325c8aa82e3053a2bc20a6c69d000e03945ba8ed3000e03945ba814d03510a765ba872104b60b2465191491c6213fc02d8301020205941c5414d8522001c3558245029a1eac76d414d81ca0a4400386ab048a0534513895f16ea1c8412d82c9194645245668c05105e38c40f981870c563faa0a6c0e50d420a440038b750d560914168814d05b61a0c14e855b1ad90a7616d84b10d720a72341c51512fe266c51f855b1932250216dcb750e42096c1648ca3229230148378e3109fe18ac18081010d7242120a6c989147a223c75c814c835306a452440e58d3a03920c2c6bb148d053649289a5030a252a072c2db1da60a4400386ab048a1c5c5b783051096355c559821501ca44ec1648e8707160d1c0b240e58522143c00386ab048a1c5c4258b6f1566085474b82db05223cb425887171096141c2ad814d0db20cac38480e5107e21947d440e58592156c25887090d0620fc43280e51e7634620a6c4b10e2e212c283830507060e2c195814d0d07156c59a870885b71a74148800715c245441488622830b214c3f287ed165e1dec0c24291800e1aac1228b730522325c17f82c50322066439f86a10e421a747f882db2022127c08186391712172434883ad00f219f216dc199032232a46d3862505b61d0c35c882b0d0642123a1c8330d0616da39fc69d000e2dcc35582450522325c0cc82c505fe09dc76982ff0886414c030838d068e0d14094830307bf204c2db4303881a140a148c69d000e0c0c5b986ab048a0a4476943a194561aec51842918d422dcc6548da70c4a405c2e583a11b4a226c2c583a91b0a397c3a183df0522384439f887487bf37dc39f882e852318942e5817907be145435c898b12da0a444a647438b6e20cc39fc34720cd0e86390825b22ea349434d43038d3a001c5b98ed30d3a1aac1228007060627e43d583a08607001c5b986a1060628a44c08a49133a3e6475b8c991285186607d883886070c0c35c898b0d56091400386a10d72269c6fd8b73088636148298347068a39d420686190a9e13f4378c50501f6153230cc51519322532181c00716e644b452a85e512d6001c5b98eb914ba1aac1228619107218bc18180fb20a60b8c19586090dd2140c41f85071842439230cc5cb032a110c6c2806120a6327407d83470b6e1034110850488bf1d1c8c58e6c800f1a7400340b1a1a62832003c0b1142a001c02942a3832e3aea003c0b1142a001c35582450546090a16dc3ad05b6) (q (ReplayFast.packedGroup 6 0x7427480bf029a057428f84710766167e02383f68a3f306c730864a82bb172c2e4819103320ecc24f414d88864182052ced51e9e0d947a1856f1c610156021801d000e0f248a884e907920b1c35b87150c45010e05286a100860cac00e80070b1213c402a814d0a3e05747768f7505ea1f02052c007017e0294769451f940628544ec89a71316253417a8676814b13c4003858900860cac35080bf029a147c76a863110723d0c07d84ff0a9e1f3417386b90149147e00380430d420d942b789611e9e3d0c421414d942628044478a5d124a275c4d289891296053463884b705e60bc43d48adf0a3e439228dc38f1e59143e0098011001e33a2280c5e500350e3e35c85868087010c003801d00aa3cb475f80430d42001c00e80550a1e21047968b7b0a02153c81a883f10ca214c1c74501800e007402a901b0d42010c4208b7b02ba0b9c6458e19180a141c35c89d7129643945ea83fc82bb2dec420850f08f624ac33b88f6829b275c19c887a813311ac1e890131e6d015627487150a4e1b7c1878d4108e204fa021c007003a13a405f814d008e0b2c02a807f1ca216b42d28acd008501560a68007017e007404c86a1037a0574223856b2036015204cc007017e1a8404c414d800e02fc00e85011da607c428d814d169201da0a6c40f0752408c893814c8a37247c6244501803a001c35080bf01320574223856b203614042a3818b0a86146c2e68c9107663f6c0304547988a140228dc5430539140654783a900f1057605f856f0202057204cc3d5088e15ac04c43d58ade20d2021c3d503da0b74172804301f622121eacd29075201da05fc5271055026620685010a5219547a14055813216cc05f83a90766171c02a8078817f2e6c2e64099813217342e48543201d02661d483b300f2010c2e580559fb6192a021c89b0a36403a00ec0070d560ccc00380550a8e007464b82ff058a09dc0218343013201248aa82e30b3e2bc204cc2ff192e06440cc91551e8640442818f151b4d010e8aa8a90803b151c02a800701320d1c1a18345017e001c38f80490b3e010c2b5837908a617dc226863b0c8e3d0c0b0801c8087010c708437988de15ac34c825906f23d0c2dd40439aaa39b48cf806f11de35dc82e80c7096e02a41498043034e393204cc055000e151c1ea80bf04a6001c38f8099167608dc6c282dc87ab015400383d50a8e1a3c05fc0bf16d11a3e003871f0d4201242cf8da50cfa15ac22985f7167611346c28c9f0c8d17de12c8f4309f90f5602a8547000e026405f8c7d0e3e1a84347901b1386036464085f708de1a6434882591e86193480e83ff07a9270e34788350bee11bc4e186908d1f15ac2b785f6817f01246194099800e1c7c35080490b3e026423a8d85017e16ce5cd85ca817f11d46c2863b0c8e1a3c7a1816101f62d0409640998d321a4412c86390c8e3d0c6c2816101f604b42dd9039017a02642b580be8b3f1c7c16485b3124d151e2cf854716d11f7e16f82dd01f6040c5788e688fbb07c45a346758432401a1eac3d52005168633a8a468a8f01540038c7d0e3e01243ee856b0ade0f7c1288547058e1adc0ec85a104761a622a3c055000e31f438f86a10fba153c2b5856f07be0944024859f0a8e0cac1e18dcf046a32ec65281d50432018407d82e305ce1f7c052454798fa1c7c2a3419f8432067a2a3c2510a8e32ec6528ad11c1e0b940f888368fbb001c02a80490d4231f43ee807b04a22b8c16381d903b6373c0d98193203601dc7a1901c95c701543ee825100f6001c38f80490d42167c63e8ae30786373c65d8ca503aa08647a18e310c992b8e02a87dd000e1c7c0248c7d04a2151c65d8ca510f22b4607d8061053a3a2a43cccd709fd151e03d807f046e151c17282dd03aa03ec80747dd800e015438f86a118fa167c3ee82c70d6e21e41b2901b18aa064c0c48f43203a30a243cc07d020213fc7a185a904ae329a3eec00700aa1c7c3508c7d10f20d94223846f0fba14a47a18257089a083c55ec29d05b921e602a800700fa21e433e810118fa1c7c42185291e86095c349820f053a0b8a4e1c62b20f921e6003805510f20cac080807d0e3e1a842cf8c7d09fe43cc12b81eb194e0b8c2d482e70d6e1f7c4afc08313151f7e3ef86b910f7284c50089890cee252a3efc7df133921e608086a118fa057680d80d902960574707459f800e015438f86a10b3e15ac2b7887906f621ec4af83c3045e08d459d86930c76246a4afc95f01f645543238fc900c211d45ae8b3a92bf0b7c1728c1b04562cea43dc56f0e3e0b2c2d0887b0786221e117869890f731f443d80fb0df2403c5cd487b9c1e0b9429481ed0a063c54694487980aa001c63e86a10b3e15bc2b58049045a111c3ec8ed2814b280c50a89a7131602944a647d98c4a405a2cfc6a100aa001c38f859f0fb201fc23783650fba14a47a18647089a082410982dc8fbb16ec82384fe8fb3001c02a859f0fba1a8463e887b110e0dec3ec85250a523d0c39c89c28fb31c7c56688790fb206440cc895e93a72b340f681e312bf407403b487998360c2423a8878910f31f438f84470596359407d86470df21724807889b1e2a0b7427e85a91cf521ee003871f009208b42238251167621ec29480fb09fd21ee128864700c232ec0ca854703a9111e02c85b71cda384473a8d771aaa) (ReplayFast.packedGroup 6 0x141c0db901b0d4a29a4356881f18522bfc1d78eb10fb61fdc444818f1875043e379852d186e215461440af9e1629b453483d71f421ab401a881f103a20a45978aa50e820e8475887db20be3f3c17a8e810d06143c0d6826913b6043c0a88095087202ba379c6a30de61a745e48bd68de707f40db84ff09fa03ec3798bd688c71bf443584628de736fc7948fdf0c8e34ca2d3c5db13c5118e3368c0a888f35ac27f43d79f421ab440e8aa51a9a1f6a0fecb89175506de2b6857d0b4e14ac23c8c370a5e0f5c34e857f036e30b44f58a450cde093434a864716d106de1eb856d0afa15fc62c83d70d3a15b42be85a70a5611e461b81fd0a5e141c495857914da153c5b7821f0cde09342238c530d2a1bcc323820f047e118c67781b715c5111e2b6857d0cde0d6c22345a78b4e0f5c495869d1e460f5c2b6857f0afa1d5c62ccc4316691d5e1eb869d0b4e24ac2bc856d14da1bd43ab8f2b1d260ebc1db857f0afa2cd42b6857d08f215e42a78c590c8e171c07c807718d6047413d4c6b9dce2c6c356828d19ee06cc12881d298b319bc376869098ab176c8684be18bb628da37ac6f517c131262ed8a4097c328d44f1c5e713c51bd62ed85f313c9169e34e86f50b4e2f844f54c438cde1c3c1298c52986727ac2ee8a4497c329145b4c5dd14751bd65b485a78dea1bb41eb856d0afa349434886390c8e03ec5f085a696d30f5c2be856d0dda1bd4629857f16d2094459a4c299dce308e7e785db2269302e3378cbc9807176c0374be18afa03ec09385030f9a21bc2094bd98bce27b25ebc69d0ead2f5612b81db04321a525b9c01103da3b8416e451f8bb628f21ebc51f0a5a3bcc28f84f7186e15f41eb8ee11fed0f5e2bc857d07ae2b0c28f84f51a2a15fc3fb891f001d147e34e85790ada147c5b98bc99e5613bc24a4bbba1ee2eac2f0914a976f17845204bab94862e6e2f389e8971317842fc89e48a3f2b0c2bf857d16be2dcc6a483af076e3a4c72c80fb00c21fdc0c7801103da3b8480c85cb05ba147c14e4b738af21a742b6875696df15fc2be8b35966a01ba5afcac316bb1bb47464b5398d6375a5a4c2e9054e3a425a2c7a10dbd2cd62f3919e81ff03fc3a14ae39c461ab2568c5f913c517be2f78a3a957b284c4eb8bc31349270e381911888c7209c40090b919aa3e6c44788dd1462284c4eb85950b2246040ab84631a3522ce5978cd5116628f24b0c6bf19f124ae38087e691ff02d447f491f86b6068a30dca4d1476186c52c491b8d762962223cc370a5613dc0f1824d08f2111c170490382ae0dba47fcf2f060e082c17148f782b22502443c0170206438406d8acd0916027206cc35d02020362442d19709223a140d1901a8f1b054c3c6487ba2d62902437c57d0afe004a420c57d0ce2427a415c00f002600e2411c00f0026006a410d0ff17c11f7e7b684948faf458441047c1937e275c51889a5129626248c48a128e732f8435f85b68db3337c10c8b528d1f056406385b28ceb0b1c843464b802217de67485b68b670a0c5908e808b5b289c4a0899b136a37a450440098012465a2d3cfab093116965a080b88a3726bc89989ac8813141427e811f08111406080835d0885111e66f8694888701ec075442793ae0ce44d240eb81d60b921efc97f07ab28244cd8c7112810e4e50a898b134e31c44a64375940645dc50a433383d618ac3074169820605a4566424b80ba208a11ac1e705c505a6213873882971f3448140d981b205a40a541cf8d82279a0e6cacd09fa3ca401f803908460fc2072c5311a822acc2998a9703d603920aec55b10de429a0a6c4ff01f62c0c2e486e10766350204cc69d013102fe2ee806e814b113c1f640998d3e007202ad02705ba0b94109902e803b001c355801d0665010e3918098803b001c00e84e9008601547248477058a46ac2b5839306ea029202ac00700861c8c00e805501330b143e74055800e010c391801d09d201541a38345013237342b5846b06ea1ada04cc345068e1c8c2748f0716e61f3c04c856b07bd02661a2834706ea11ac0098011001e4174280806e80ab001c0218723003a015404c856b0ade373405f813d8e4613a478391a8817f11c42d38d8504961f5c03040998086001c391801d09d21b6402a80bf0c8a0a5c80d90971b0a21e416e810101f6227c03090191f76386404c8dcc817f001c00e80430e4613a47838047211614942388fad1ca1015600380430e4600742748f07008e0154052856b0ade394423885a71b0a0e1c16e822b041240b2052c4e90e463c1c84b8d8510f20b7407d889b00c240cc2e540558886422a021c007003a13a4021871f08ee1adc35080a500aa3c5c2b588fe814b02942b7813d0b79015602a8007003a13a4021871f0d421adc63e8477017e457c2b5856f1ca20b2c0e784470d321a6c11b8837157902fe38f915f0ad615bc0e6863b0c8e3d0c07d91b102460b7a02ac007003a010c38f86a108ee01548af856f014b0f0c443836480ab001c00e84e900861c7c35086b718fa11dc1ea915f0ad6394416581cf088e19ac34c404380aa0c8c00380430d42053405280bf1da50296003887f02ba029411a8c1b0c9e016c8578674846b14942038fd107860d9411a861482bb110c05286311e86246c0f886091fa20d920a6c055008605343ef830b0a35053602a8043000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab45d841cb80fa10344234177859a074a087c2ef021e02bc34e8a95180a13f427f8407084616b480f903f092236c424c8061095e027c5368a81218601d40c681e907b21a943b48ecb02ee2f6c1f881cb195e41642048a6f15ef176c8a64a81821e1a740809061185a0d245404a6d80f60da408245ad888e0bbe0878c2905de13d45618c370a5e43c441c87690ce64592177cc29021e0bbc80f84991eda101c0308a6d15850bbe61485ad0afe15f434e8af717be16dc4778d5505de2eea57bc579185212647b68b9b0846043c203840f015e2b0c5b780b315ee01825b7c0771c1a2dba487cf89121e24ba614c5ad0afe15f4087869d06d21d1c5ef886f17b3003c5eb45ad821e1a742968e3f0b5a3db42038bd9203e2a5c82c4bd98b4e299488681271b2529be51789bd13aa268c5088de9129116b637681c6821f02bc087822b8d3a371c532410f8d3a02bc0e6810f04562b0c80f886b10aa30dc27e44098b5a27320e6c3b514c9043e057810f076a2b0a087c1cd0456043c22341cd958629bc1158ac317b202bc1da84fd09fe1264204838d085207340c885ce839b40740e64c0b86b63a2a426c9d31099221e05784d9002a221a5ecc0af04562b0c1da8bd910aa30da5ecc4ff159a03ec05c4b5d86ba0404703485f82b20a6442f422b8d3a08ac5268ac316ba246a5ebc88100dd2c362b889d6845708ac5618a6f986e102605783b510a908ae0578ac3076a1264204901f045621ac7b6422b958610242bf80af076a407c0b2857d14de0d2417f8c8705ba08ac03785e920b908ae11586ed070d29be56184090af229bc58680af076a126404f8bd6950337dc7368d5500b21fdc03782a102b22a04594885e97af1a947118b5f8d5a2d7c413877921952d7e7118ae3104e1de435d90cc961b02bc1da8b0c88132d7c2048ef297770ab47484409958602bc1da84991b32140c5dd857916be027c53787cd05ce1a9420489851f123a42204c409103e17843568a75052a2672204cb2f08123e241344bbb8afe15f4057886f001e2c6c2094bab85be049c707437995c6209c3bc881f165e29a40e981d902f201041bc826b12f224bc06380e6829f053c6764b7398362dca5cdc397199d107e20f84190b210f564cd865f07a92dbe02383f0963701741d880b88813260c35d8988817302e424c4379933224c488d898e846328a44a18a0b133a43244e740af8d3a10240578379218229641188f4696230d4433986fc95ef20e40f24231881208c4057869d20ca0da44208757150746b46164409846202bc204852315ee2a5460284fd080e07f43338bc916362e6c31281ef162111e62f08a46881308c405781fd0cce2dbc5dd8479081218946548da709be32cc2e5860f150640c40f7807088f301f45e4852f186e14ac61c8d5108f21a54104821304222aa439d807488132eec0fe8b6f015e199c1188b9b0a5e30dc61c8bab1aa201fc206840900f2184405a80711ee12eae0fe80af04622dbc5cd852f187230dc5d58cbc9793301427e84ff080e03d461c8f6a977702bc0fe866716de1bd43128ca91a4a172c307869500e2094444d4bab83ca02ba5cdcc051ec2430a5b7c0af04622d263338b1b86664192536c1990ed11d5e2968635061a1b82118c2310ada15f434e875717be29b46218a5294db1a747748757846215b42bf857d18b207f22d3c70518e908c634e80af0afa15b41bc866704622f7c52289eb0bd617744b48a3b04a218946928694846302bc1bc87570462169c2f385e90c4a2c2c4ab423186f224ac52380af046242024e1c5a722991fde3528d768eaf02bc2b68379125615e42a782310eae2f642f3907e8eaf273c5058a291302291c58d83ce8b1f1844104869488c7273c4c08b49136d0de634e81fd1dd508c62bf857d06d22cd20dbc7f713c902be0db80af0a4613f457b869d0eae1c4411889eb148a178c52990e30b1e0de43368f730dee17ac7af8499088e25a423a9089071908c605787570e2206dc29184fd15ee08c4871846306f219b47b9813b1ebe430c23a868d01ea0d4c03083870622111a1bcc7110a4613f487a86fd06f220ea231c7110692040407d8f9f08c508c605781b70eae270c1188bba8cf317845cd42318e22148c27e8af70692040c37e8f9708a619e424c89d304620b7417f85a48eaf06dc05789c30d3a3bc40db80af13861d5c77386bf21ed278e52087db8bc2292a3abc1b7015e1f6c4f1875713c9278e0db80af0fb6179c3fbc5f914851f6e57b81010a4613f438687db08ea11bc209901306b6402a3edc70d15ee148c82385ba8eaf17844f446f3833218ec2e8458f8d3a1c3c87183490dfa19b4834450f93462f0c4a440af815e1a7477880af036e1a7488c87011dd502be35180ae87af095c0c981da821f14b477940af8de614b4779869d036e1bcc61b852b015e0f5c29683492036043a1ebc3490e1e096437e866d08f240cc34d410f94ca21541d787f7031e4062057c6f30a5630dc34e810f091e02bc1d0cc1b1f923cbc13b835903260b3a057c6f3021e1a74536852d0a5630dc0db80af07420cac1ac8a6918521ab486e83af103a34cc5528f5119d2040c0b491450a0a112434a82090426397a1d0c1b7203630a486e83af1a66163a057c6f30a5a1a7423f83a106560d6c1ae8359015d0e86379852d1e161a740878a6d186e) (ReplayFast.packedGroup 6 0x1a520b2c8cb013e122c1fb80471ef20a34115410596e6004c2fb40b981b2015405784fd09fe059405c8f2b092a0fa4795883b00fa02bc1d883b5021e1a743528105059e09dc45f8848820b20ec03f807d020a03e478081891ed1041603081050326095c00a8e5681731a7406c80af00aa059435188cb021e24ac1da83b11e523f7c3528c1b031a09ec13a809f01710596057805509fe043c4958491093236c4257809f02ca19bc3368ef30d3a04043fb8d5500b230b46fb8e6d10be2ca453d4165821e24ac77980d9203e015427e886b00aa1a9406c8499013e124425780af1b62407c27e869d021e24ac0b2846d07fe113c1f880611836011c7bc80b9851a3bc405c86ac82cb13fc080869d02ca0d6c0f0416589fe04040578db1207e13f4087869d03c221340b28c1b008e11cc85183f083c343446018c2c82cb274c42682511fc2410c60d40d980aa043c49580d902ca05a477941b98e1e3dcc41d846d16ce1a4412c864c82d3043c38780af076236141a48f9709fa141461b82591eb905960dc80af01b20e9c02a810f125605947b9866f0cda14140b481010c95059605780d9076a1a74087892b00aa1a940b286a3119607e419581e11de107e6352869d059a02bc1d883eb186e0e9c1da810f1256406c70384f9047e0de4236845b07c22f540fc423f859a01dc11f81f882cb015435280af01b20ed434e810f125613fc35188cb1b32059419581e1145e261c52c8a1113aa25244d18a710d1d0786571881d154a0f7c5368f5082cb3f7c79481e7021e02bc16e821b042633ac24a40ff81fe2f4206cc1b900aa043c0b280d90e1e0d24223852f186e09641808b5d1d29059608780af21ba2cfa06cc1e100aa043c49581650a5e1a9435180a507c619b406c837887c71a74057810f00aa059435280a50a56078449583eb07c50296087892b015e221c05243e3859a30dc297837903f23a14236825717aa1a541f1829d041e116c27c82e2814b05a408180a50a090fae080835d19ad0de6009864a814b11b405241e1821e24ac0f08ef283db2b8c40e8aa5213633543b441e1821e059461b824d0a5e141c02a90e30cde1a74057892b06b61a9435188551816337c807869508ba232c166888507d6076c6778a2f130e296430d89d51a3a25220b2c44700ab02bc087857d0afe0154007866f03c235240b280b506f230dc0f6824d0b5a1c3c34941ed8d3a02bc08780550afa15fc00781e10cde35240b28379123e07b21bcc3b11d2639643ef80f900c209344238cea83db141c2a7892b03d90d7e53085db0fe5093e4b08aba83c301542bc8165207e02d427b809d0d4a33420b2c10f0afa15fc02a800f0cde05942978c37049a1f04087857d0afe01540078165123e141c2a7892b0d3a07b20b2c57d00aa15fc00781650373043c4958ef282cb005c087892b015e040c72c835b05be104c23984290d2e092a02ac57f0afa02bc34e8165076a06e4057816507620e9c02a857f0afa153c087892b0d3a01dc5b98f2b03c2141c61b818d1e1e07b20f0c57d0afe02bc1d883a700ee2dcc7958d49076a043c495869d1d261a9466488490fbe3da441b827707ca062434b82ce82cb01542bf857d021e02bc80f816510de004401f882b07e211cc03086f30afa15fc037869d18aa2f7a0b2c055203e043c05781650c8e2cfa0b2c055203e15fc0b2869d0a9e043c49581e10a0e30dc126891f03da1c3c1a88311070d07b60f6823199aa29620f6d09b19aa2c3451841e180aa407c2bf8165021e12640f0870f04a60d441c4826f070d078624c85790d3a232c087892b013e1a947788ae31c4602e64138779219e176c11840558afe15f4057869d01720ed402a81b9997a2f7a02ac0af01720e9c1da869d021e24ac2bc866f00ee015461b84f7049a07840dc81ed06be0d4412781f886bf232c166823f11661ea440f8ae3137a284428789d4847f09340d9818703a507b61ad8ff683730d7c0dc823e80ab043c33780b91a9202bc1d883b512560154387825306a21a6434983e50c9a40cc3ef4055817202bc1d38077021e24ac779869d021e19bc05783b50afa24ac1ad81ed00aa06cc177c58719de3a9a0fcccef19f902e62bf857d0af2153c08780af0d3a07e45ef886f1bee004447788cf007e20ac1f8845d08e635542098b97104e20042c885070a0602e408d849883f315f408780af03f22b1c2e6858b10aa12bc61b84991b32343c28184130032066c12882ef0e1e0d442d242ef986e1264087892b1de6043c1288d99013e1a74495857906b62cdc17082cd04660de477841f9821e19bc0fc852f186e093417787c18e1e0d443498cdf19c20e1a177c10f03f21a742bc8c3712562a04791824d0cde1a9467788cb059a0bbc0d0889f19aa0cac3e04a81923e07e2177cae3103a2a941ea82ef14db176c7e7489f83a6227c11f41f9821e15f42bc892b015e1a7405c8b1b0932016c04f8d0f0236140c209801914da07e4540870f04a60d445a04a819e4619bc204835f19de118e1288fe88813118c24884af0bb61022536c35b05bd08ae5af8ef0821f043c11580ae92ff062416748478436086439d43d587aa25fa0e6c0610eae0412087c69d015e073408748418afe15f4008867311851da655e89be8b5b337c6174423908246b4007410f821e30dc42a8ac285df284c4a58989134a)) (q (ReplayFast.packedGroup 6 0x74e0e982098eee06165db85e10309074e7ff80d882cb1b244dd40a58e0a0d4418280a50dbd036602a809901b215e42a7805502ca09140e98a07138e08247c685711275082602a89f1135e271c5d3897905d238b449d41dd97fe426a0e9c1d302ca3bca0e9c57900aa059412280d914be19bc10f854f0e022e9c0ee86a514d21ab440e81d3100a220c48c89d1148226e44c1899f1bba0cb406490a483a701542a780d90cde15e452f8165048a1c044138801171a08240e986c90365082636489b283bb27d44e289f912ee0f3c41388010bb627dc0e9cd270c6e117469c86da82cb03640e98ef101b2074c2bc8165016105a62ed8a0882cb03640e9816902ca07740fccc231ef907b64fc81e18bb627da0eec57f0afa162c26f8b73093d059602a80d903a633040fc80550a9e036433f857914be074c660816907b6087c40f881d104e2b7c4028801094237746e4905505ae059428a8bb90b22165420f843d08d204bc54f41658af203640e980550a9e297c660881f15be2bf440e880509423724413880120aa0b5c6ee8aa5043e293c4c489d7148e2c141e683cb0d4a269406480cb159e05920beca290bce27820b4c0d902d22e9c778816900aa03645d3857914be153c0be8a5f0d4a2b8a0bec81d100a0774265416982fa3bcc0be80d90cde15f43808c5304a2461c0b4417d81b2074c778857903da01540be81e103f338ec3528a6883c3036402a81d30a9e15e452f881d100a078426541ed9416179c4ee41e18af2153c0eec6bb1ecd074e1ad80a51a1905f665c89fe82df207440284a11f4d05a60b486c91fdd05a64de89b50be626aa06cc0550132036207fc24712d5036607f8a4d0d7629942bc8055048a036452c40ff94ca03fc52586c913761aec06c8a5482cb05a40c08a8503ba05920b4c3cd15be2c1417c80c903022a140b7817d02cb351c399811d8836164207fc0ff021f17845c68a4081ff29942f08fcf148e03663768c62817327a42f98a38815f1b7c5a986da814b2acc27b8ada80ab02bc08780550ada1c346c44055821e0154333811d0a5e30dc61c80a50e1e05a2052c11d186e043c02a86670a5e30e46a89083017224ac05280d901fe01d4192860f00e21cea07fc0d9015e043c02a8667023a30dc2978c3903c202e4495873881b30294057810f00aa199c08e8c370a5e30e40f08d51210602e421b892b235a108c0b2882b007e123c24583f2814b047461b810f00aa199c2978c391aa202e4052869d015e24ac07f8f230d4a2cfc30781bf00e2082416681d301b10786236840d0b1d04ee1a490ea823b015454a80b9014a043c3338bc9125616dc8758055014a03fe5a4810e817302bc0878055086e02e4297813a81ab0d7c35640b9814a043c02a86670d4a438c1b4807b015e10dc34e8c0509fe3b3c06a90c3092a02e407c811d00ee09dc4bf827a81ab01541b4807b014a13fc76780af01fe03540dcc4d9092903fe02a810f06d224ac34e8f2281ab02bc06a869d021e24ac05280550d4a438c1b480fe8367176c4da40ff876a232c571881d154a2bdc1ea40d580aa0da403d90c3014b1a7402a854f0af215f42bf80a501aa2f7c437800f002239b446780fe82d3096434940ff81aa1a946bb8d5505421ab440e880518fd0356087870f015e10dc333825306a203fc34c852f168212641f28494814b15fc2be85790a9e1a7405780a517be21bc0078df70022016466788cf1aaa0044415806f0566056435688271002165c22e83f1076a3152052c055021e035402a8369014a15e434e80af021e10dc333892b11961bb435280ff016e407c24a839b076a0f9434886991856185c12082cf04ee34b41738caf02f205a44de89d5148a268c44c896882d32b8c40f86bf165a17144da40b9987201841268cea814b015408780a50172035661b84f51729029605780a5074e0ed434e857f0afa3e045ef40b9821e015433380af086e1a7437680ff0d4a24ac06a8321014a0e9c1da857f02ce0b3405c807702d230ac12881b307ce07620b4c24f19f903fe61c8061049a1a4a06ac0af014a0ed42bf857d0d3a043c02a892b0c3a0da460190c4814b15fc2be869d021e015433380a501fe14bc61b884121e213d461c9083172a18445ef803d105601c410481d501a903fe08780a50af21a7402a86a51196369c07f8498827730e47d140ff813e102453740d992c234b205cc0f91b1502962bf857d0af2153c34e80af021e0154495861d06d21d1c211886f0fee37dc02c882b119e00fc53386ad07e2209c22e88011752355202ac10f125602bc02a80d9014a438c38780b9076a0e9c1d881691c6606e427e85050a5e30dc12c8b6701fe04ec79883868173015408780a50e1e438c06c869d015e24ac80f80b9186e14ac12c831116ce07845e8835307060b0c42a82ee83c30c441a48b5d020b2e741c340b980aa043c052870f015e0364351901f09fa13fc64180b921b204147198de2820b11cc21490a30d360fc412d8046817302bc087870f21c60d2417f81010ff21bf41c39013008e19b43468856814b1a9406c80b9186e14ac052848f02ca1a74087892b0209059634e83a0814b1a9434e810f12560294082c6a3119607b411840a5815e036405c852b186e015434e810f1256306c3528b5d1816029435181050cda306c605810508da059479785ad0422) (ReplayFast.packedGroup 6 0xe052816500060d240fc81850ec61c3c37e866d047e308c10885c8847f015441d850509fa03ec39541f9869201440528a470bc2295438786fd0cda16dc08088790e86100c2824003800602c60b28ef0815b059477940038d4a000a002c2b919dd000e0b28ef302ca02c40b28003134a1aec4cf400380aa297c0b28185049a000c19e89d6800707e43bb829b1c76207c40e882715be201440081ff00060b5c28a8bb915d20e6c04f882d0d7629042f489650042260c0cb85d10c723cba001c29b1c76207455280a5148e094c2f485e712d627b411f832b000606b414380c71295000e14d8e3b103a20140ff89251462209c3bc90cd053638ec40f8adf10521d04088881d100a05340f78afd154a2cbc542876717c62b140018005015a08043ae423fa03608fa129c051014a16dc280810106ba0b9416f84ff02e604ac37c42518bb6266a127c0fb21b5093602a8a0100aa323211fc2110a8d087e57f8adf19fe0bdc39a876b05062b1406480ac830b06140b2c8510d4a05920d7c1970daa3eca0b4c20b03ed059602a8165048a05a410f8a5282d305944d189d502d205b614c894882d305944d1867f00aa091452289d5142228bc52f8169130e05b43f6877b0bca25a4532819707ba027c42f894882db261c33f8055148a275451785e514ca25a40cb83dd013e25248aa80c710be2c3c25287730656174c85f416980aa29144ea8a1113fe28bc0d7894882cb05a40b28a4b148208fc5f0416582d205b45c681650d9206cc11fc701230d05b60b6821f8e021b420b4c169176d07be1e681ee82d305a4052823f00a217842fc85fb13ca258c126821f00dd09361d68acd09fe151c07d8b02847f19fc532421f82020d7443c853109fd07fe01b8033094a22f20f7c5590941078632f899a821f17e42fd895681ab0d7477088228173035405c8a5281ab043c2f789ea80a3015404c805101aa2f1a0eec4c7100d03664d684c71365035602880d501b21a8c7d341818bd2259a06cc0d5014a03640c081dd14c9060606a81e1176e03540b4c5e11719043e2f68ad081ab01441b480d50d4602c206ac0a501b205a2028c055093a043c028824506d23bc2028c49d00aa043c52f80a509e207bc0ff8549047e438c352914d00a237ec35f80d482df189455540d5a1c61a944c689a914f6207c56f8bb907361aec6d389b880a3127410f8925111e237451889bf134a275c14d832d1c76207c40e882915be1e2455288050e822f0c6258283029a04440d580c9030205bc2ac87590eaa01443c0874f012f025c06a423f821e07bc11f42098542252a0ffc1ef021e453428f85db1e6907be02a810f00fe02941b4835b03de07fc10482110b9220ec21886f08423191c31c80fb10f1082603f84ff09fa03ec41d886a83ff0da40fc41ef821e0da410441e58df20654030414d8aba38d2087c0a501b202940a68a6503ba043c0f0d1111375077603d807f0ce618b465981e51cde07bc89c410f80aa12740a6810f04890536052816d148a294c53285e30bca27ac0a6896882db02940b4ca6502d219e42f085e9029a259a0b4ca430bf217ec4f2814d12c50366337870101b208bc34987bf18cd05361d6814c81b319bc38086fc81ab0bac1b681ff05a501463aa876b1ab2207c5978adf00a2144c574839d015a05b45d240a580aa02642bf857d014a0044437800f1bee15e473680550a9e2f7c06a85b720ea1fdc03780551c2212c4008800f007a036402c85e100361c3c2ed90d102d21ab42f4829520ba23bc12d8adc82d312c441388010b22117467486670721036603784b10022003c01f803914f6207c40e882715be20144008bb9096616441cd8867233d0356052857d0afe01bc5ef8df701aa09fc3fb40d580aa15f42bf8e110af239b4258801110de003c3db87b30a9e35dc2f0801b174e23bc14a86ad103a201425083cd0796035402c8f3918a9035602a8e11096235dc5d388ef052a1ab440e8aa515120d9c41090df18a9029602a80990d4a02941b4857900aa091406c80d51416178450788eb02d103560ee80a506d215e402a824501b231841a8836714be19cc10f854f03c208fc387825311d6329434986990462117414680d5103a209c4028801094237746e485910a2a0842123c9bb045717844db41e1814a0da42bc8055048a036451485e10bb628b44758a2683bb02941b4857900aa09145398055014a0da406c89f90af2091447581e081b301542bc80a506d2297c12280d9047e01542a78579014a0da412286a50a923e9c0ee89a90d7e275a0eec67f043e091c8a6816f006e0f341e581dd103e20744138adf154a200457e9055045505be0b78bff2131091e4d988ad11ea26dc4df8fc1131a29ec40f882702de2b7c40083cd078e2ee48c085910e6e107c3d1423fa29a17847fd422b97ca074e35f89a481b3029486080a506d215e402a824514be299431691a51ace079453a81791566364c35282e714d22bea052c055013203642bc805503a609140528ef083a715e406c822b141a074c5ba90d2845715e402a8a5f01b20d4410f854f03a62dd4337870f04a61a9465286930d3211746608231051a1ab4413822b100228ac7e9859084630e0c1c48d851c66086c091832684570d9c40e8827100a20046ee8dc909421aec108ca47146226941e685910b2e2fb406585170125))) (q (q (ReplayFast.packedGroup 6 0x13046aa450f848a43448cf83f307ea0ed423b8875098e37da280c0130022003c01c803d0d5a0a3427a805905620a9c03787eb11de176c0eb819721a113d614680130022003c01c803d00de17842f4824515e61faa276c013001e004473a86c50f8e0d9435c86c310663a843e244df8c6e2f32265c4e30a6e3602262cdc70f8912a65c1860c894b016c0f58686893f1c6c662448b80de11e62f08c2c82cb05940ed43ff87fe284a237cb39016e0232234c29b1ab1117e05b8dd288bb10c413d8f3f091e151222dc9a7142a280c4a689d9138212dc5ad41638b6a16f4092816288af1a7c27484770e3e3c5c3e7807f058a3364738845707e9113e66f812b08620e547fe806086d73f9c1b5444780061a944cb44379212000c49444238d7a269c0018996883f139435b441b88662b9a204c4e51ba9100e88589d087ff252c4eb89a517e629721f5c50917ed0fa617182dd02820f0a1f3cd6319963dba1f2c8e314090f8e4cb833913910f862b5846b0b690f7e4ec898b1cb629721d0c2e91aa600b21c9cd4105bd01463a588450e8221f4028891708f61d2c4228741107e1e7c02885ab18190d864ec8a331316269c4e08d63115e2c841b043918d821b0c50e43899ef201821bcc0c7097a1aca1b4cb5b134d0d864ec8da112990d7e17882a517661a845c989a686a72eb437083150e510d466ff8a16826b04d45118a310a12280219ec6dd0db60c3461e433398e212f45de885e864f337c7094321938226bc4c689b312e232844994311828e0baa17bc061160631ca177ca1b1a862862175c58100061612169c4350a890a1e5238a3d0bb62962129c4e7158d08b611684a8849f162450a8cf30989093638a86dd0db614ec3e84209858e257a0fac277195a02dc10c806083a7162424e8a2519e6142c5fb41bf93160e4c4a68c130f7a276a09dc127160504c6246811b1b322a5c825412f8d82292a08cc131025e0a0a058c2a10d5901560a88681175d000e02a8099000615b408c80b10276074c0fa81be83a704ec0018703037f29647a3813b02320da4541413b8232000c2b6813b016301fc338824d016104ee08c820903a6000c2b681f5037e2c4412782530cce044485e813a84a7000c2b681f5049e2c4412291ad1dfd093e52a90e7022106fe08c820903a61a9412780030ada06fc0fa80551dfe199c37e8fe304a643cc1b0822f0d3211dc4e142538c56235c349424f800615b408c820900aa07d40df81d314aa291c7f1851e837f07d4001856d037e199c199907c83a7046410481d2842b06642e541d383ea074c33f81f5037d082608c80030e1a1c0c104824d1ff6178410a811904124204126c40d0ce2000c2b686eb20fa141484190aa848b004c77d421580061c0c23c420980061c0c3868119037e3fec001870d0e06074c0dfc3690e8e46b40098bd8823304645268209123504660df86cf02323bca108c5e912c907e64998b9912e1072e2948f43038f065437c411983f208440e381cb047e278c001856d08de19b43488699042a3d0c2dd84fd09fe046486d423f8026003c008881a843f255415a89348423000c38689e303f31aec0dfc1bf03ea3bcc0e381bf03ea000c2b68ba3039616dc237866d0d321a4410a8f4309fa093c27f41cb800615b41ae810110f2149427f41c783f233540fc8ea70396000c2b6835b0dfa19bc0e381f983f23bcc104c0030ada44020fcc1cb000615b41ad86fd03ea2964523866f1e2107d6001856d2321074e2f0914c8397000c3818ef100061c340df81c79f9e1aec3ed41bf80061c0c3868ba28007015404c8002830b3cfc734417182021d0a0a6c63b0d2903264fe85ed13ed02961cd8486812f42cc49c84c7127d01467e28ec880071a8c001402f8bda26d2001c055005e0914017800300a2029404b8671016310348778615039600540fa40978d4a0144001802f0162025c06490ed000600bc05880970192029435f8111048d032605290e702223c448a640978006032402a80b1005e297c7d38055229a13c42a480970d7e45344d989a9131a29ec40f8adf17720e6c6d38d74812f28c44eb89bf134a082404b40c98d4a0154058802f00a213c4064814d06a632f20a6c4f100aa000c01780b10192029453281118e1e3e72064ca5f1f4e453454591850a9206cc04b829b04a1025e356881f103a20a456f8789154a20143a08afd03a607fc0f7814d065a312c82f8111050606b40d58a8501921dfc04b875c81ab05e48d340b18d4a000c05290c1005e015452f80b11e7218b48d28d6722d21724534839b07661ab440f8adf14e612042839102805f000c02880a500aa00bc0b880d5150500be0018051014a01540c286a5005e117c06ac671081a2a4c282883101f61c2a017c003014a06fc37b802f081a3d3430a402f837e0d7402a818500a2000c52f85b71aee003c00980111bee01bc83a802f0bc20352017c35d0b6e015485d834922e229ec40f8adf17720e6c14d832b10521d04088881d154a2ba4007801100261edc01787b30cfe008410f8da7218906fe00181bf0ce232fc54a8cdf155e414a0dfc185014a406c001883500aa0144009801100de06fc41a85b7168e07ac7188803155e15320dfc66711010616052800302e3071c82686ef195502c600190c114c9000e00180b0815b13b41f64003800602b20b2c171037d) (ReplayFast.packedGroup 6 0x125216cc03f002e005407286ff0e2e02641228acd1cb240fc3018d48853f00fc00a830b161e026c7e48aa6817712f45fb403f81ca1c4c37f8715007e02ec03786a10132098634f82611af209846798d0106a20a7c4d38a03144a0fac4a6429f853e0afe3618996853f2fcc1df426192862924505899d17e628a20c2c6c30cae287a05dc0bb169a18b418582a3007e026407287130dfe02041c8873c810329243618a1a807f02ec5a680e5061600fc5818641016e07d41ee86b50b8e126a01fc18501762d34072871306160984040829f007e018432480b703e62a9a01fc433085e465c01f859e853f03945a68713053e19242199197007e2daa14fca97016e1252119c0b7152d020607287130e2e020418586b509ce09d40fa804902e62bc431981f704660762130c0e500de061405d8b4d0e261bfc38a830b1c820b8c0a0826104ee07d46b88633085210cc27e8df5232e153c25784e71d5a3bf43fd873f1286290c5148bd313c9098617186b504ab124424a84330719061605d8b4d01ca1c4c3218675064502ee072830b0da609145bb80bb187e082c32940bb830a05cc10580bb02521ac413b40bb81760184553823f88621722072c30b0dbe08fc07282458a5a026211fc30b0dba1b7c21a8039002a075463480610baa026c61841d580b604a455340e586161b7436f843500722ddc1078c3f00c206140948173154d00ae03c807700ea00aa02cc30b00b101be389871711e501666c38e40807f0c2c1638df31ef209dc0fa80b5016e18cc2ea810700f605040fb8e4080730c2c36e86df15922c0c321811f1e7e0644808400f801e01ba008c29f067d003e007905d005617a4616400f805630b401c8e750006242c0088013001e1af43638833047e2f5c38086670006189c25440399f2200e46fb806f057e09140098011001e1b1463e87c6807300e4328858900361b940098011001e3e447da86c30d821f1411f803f04fe0d942528b4709da413474e82ea807f1b0411f800f0022004c36187c500721b947da8f910ca2162441e86a7094a0bac82640399f22006c01c802b185a01641fa803f107e2c7c53d802b185a006c02c86e500260044007883d01ca0d8c03786a70bb639b486883cf11de0736185917a81cb00ac61683f5178900fe37280130022003c7da86e90d861b0419587c5047e3a8402e86330a62101c16c803e80731b940098011001e153c2ad85551cda1f1435383650d7220cc36286c10f8e414411f401b805630b427a801b1cea004c008800f0d8a1f1c01c83051f2100e6009800f0022006c73a80390d8a1f1c3e280e503aa08fc0158c2d003639d41fa86ad103a2b6440f8b2f0026004400782610d721ba4419854f209a09543ab81cc84c3006c73a80130022003c19586b910663a843198b12839b073443a41d580361b0473a40e5803639d4009800f002200e43e280130022003c35c883316ea3ec201fc0e5007b2a5c370403986f6006e00d8df7005630b41fa80110026003c01f80390f0e00f4001886d121635dc130824504b607640ea806f051a0b0c0bc85e70bb623bc6aa919f21a2067c43a83b507e6140426c881d1cda20142dc419f8a122b9200dc0130022003c0cf801b04c300ac245419f84b6098473a803d0e2200ac61680110026003c01f803903b207541618b3508ee0fc434d85c7033d0afe015847884c31b940158c2d0026004400782610d7220cc438806f0cfa244c4404261a33e01bc01585e7185907360098011001e00e401e81d903aa0a34161817911de305c6aa402b8022003c009802b00360734256905c839b073447782bf0056004c008800f00720b1c13041cd8d4235dc6aa869d1cea0afc02c83390d3e39b40e68df707ea004c008800f018e31c435c87af10661d842b186c10d8a1f1411f887f0f8d12b62f2806e857f1a7425681cd1bee1c8c34f8e6d0022003c009802b00360fd401f80391cea1adc6aa828d05920afc162905d1aee23bc063806f0bd6069c8cf828507e61ea43d7839b15be1d8439685d90ac621d426290d0895b1a7473a81cd1bee139404c8514839b1a7434f858905d639d40098011001e1ae436186c10d8a20cc3e2823f0f8e026405fc52d0eae38c2015c69f0022004c007803f007202fc8cf844105d600ac273869d07e639d41d884ad0f8a13840e68f2689c314b47c841cd801e13fc24a811b039a3e42256c69d06f71b0c73a402b8d4235dc73680110026003c01f8039017e467c220802b00b237dc1fa88751aaa2fcc73a80031216142412140bf8d3a39d405f80130022003c1bd88330e26151a1bdc69d1025090e2a88bf6817f004c008800f048602fc3f7424387b60044009800f0132242c12188330e2618dc36386db047e2dfc6d3424381323972015c69d007a004c008800f00722bd412188ef1cea00ac7c8424386f639d4121809912160044009800f10ea1a846bb803f007211046fb85831aaa14245f58e6d09c212b2121d05d0022004c007806f0bd6467c12982428a8f1f9c28ac6c31215110627484408a1f14dc1f743f5895e0044009800f007e00e403783f5185a176c2f385e10a1d0fd603784af0022004c007803f00720fd400d85d90bc643448cf83f3076a21d46aa84b70d3e39b21fac69f0a2a467c25780110026003c01f803907ea11dc6fb8e6d097a355228ac69f1cda)) (q (ReplayFast.packedGroup 6 0x344a12ec0451b79001e34e87130db61b74003805f166614ec298853f085a097401f85791a0e27022bcc03f0e261b6c2988cf484bb1c4c34e829f04ba32c412d8cf51a250976095825d008a0c7a003c69d0e261b6c36e812b00c21f446a082130d36001c29385a90af1001e389869d2326001c2a284e70af31adc67a895e800f1c4c3f38006853f18dc389829e8aeb0c2c1ee82e30136046c02c44e1886a337c27045739abe253a2b6c5372091053e2ca814f0b21158e38e86e285a71b7c16986dc8abb0524175454d8e2a093428a831d160515262a4831b063a2c0c2a345498e0614522a3cc3d1119117622e86e08a2b1b7436f86431879085632182148a0315cc2804385a2aa09da12fc45905d508be1c2838b045e097a286c50d013235042088d9308a6011444d860e8a1b184c8b3889b1a8201146c945018aea003a27ac9c109ea25b48b7825313de098c451871f0bf913d64e084f50b92172c1db83af032a062c0308075016612542a086bf14b913d612989ef0c4a36ea279c5c90b96459c44d845b981e114c30743938c4a3c7a0e9c4bd03a50d86334866b001d0d7e4918d9e86671c5436d426180fa098217cc5db14b509f651f824f94b606be2ed8a48830b183c229861282830d5439840ed8132093c2848a2481033ab4015c02b1316020450186a1134e139c8b7871713b21c4c52b869f142a03b4519894d018e0d840a091971b5a0ec404f8d9906660cac1c941419466056450a80c7097a0a3c4708893144a33cc1bc8bf70fca1fb4432850d165e1ec43a087ff1be20be41af9162810311fc04c847f0d3e00ac4c580ed010228cc5128cf30a121a841ba402b858e00fc4e0802b0d6e139c04c8d0680571a7c38a87130282280c35084e704a600ac36b8b230fa1050638a869f08fe05040038cf282831a7c23f87170e26295c01f8a4908b606bc8ab40ed8e2a2e3a040c69f1d55011634f809904fa011437f8081007e141c6798f45165633cc28a40a185c60b740a08364808b026413e803f0a0e0614350869f008a02842a389988143011404c850704fa00fc04081850a021a7c35080a10a92141c04c827d007e028407689790b3624ea076c09904fa00fc076892f17e61a744c5443b8d8e260a076c09904fa34042838c99127a1b0c1ba916f09d613d431386670dba1a442398d408143271c4b9898f193224d2022c0990a0e09f401f8081030a1a7c35081c105a225dc4e289f3132627c414789f5120222e46808939191e2fb40ac8c010fca1fb4432916f0f161dec3d887ff09d6217c0748b6105f237c42c983db014201143a2877d0eb203b421d84f28a2b1b0c28a454992de166c49845018d3e152428086a1133114062a48501030a020404c827d007e141c3508931131e25bc70189948a931a7c28081850102026413e803f0a0e34042a38549013209f401f893d128e141c2a3854d0d8e2514151918c8a9315244bc859b138d15364c089431932282a2a4cb1717ee25ca2a3c97d140e24fc70a875b10a514564bd89c9142e166c49e4501830a02044e286a1132624e44fa85070d3e27c46808bf6830b1a740c244f58d8e2512276c6c71495061604c81848103026413e803f0a0e1eac1828cb10e2e10d47278343069202044bd8a17132e061434f8a05193224f2040cdff013209f438b8cb1086a0c1472783490102061634f8cf281031eac27684c90132141c13e803f0e2e32c421a83051c9e0cac1a4834305921514092838b04b6020427a883f030a262c34f837489eb30841fc86c3131513b604c827d0e2e32c421a83051c9e0d24361894c89c30b7c819811f00c10fde27283f7092a35fc262c0b300e912b62488495076236646c282de89530c1416e44a5980a2b3403a449b949227644d3896d189e2702245c1f305c511f639290c687db0e9c1f64479928e130c507442f926e28444a484c113d50fde29a8e6487eb172c2e48199076e01821f8c0b70a72125204bc0971ec5067610c819c87d70d1c00743bf929a269c50a8a030542031c6ed4389943201de2f68a1e80eb01d403b40798586339c719838880ef01e403b800e81eb03d428141d99b0a0d1c1c341658d4201240b281d886eb28541ba875b1de90eee4db9173139d0e3652c837b8d72296a1b1c9cd0bb6273a19fc6c50d96276400189c885b30cf4581853d061e1b7a15dc2c50e461ada151c62d053f1b6c2e484310e91039612b869a80df1b7c29e8c68805700ac03780b7053e017c23e80e51ef246a2072c06f016e0a7c02f847d1ae500ae03780b501ca00ac6f98322853f30fc03086e1021310cc24840e5874e0f442488c3f01ca3de402383f281cb0e9c66c83f280df00fc13b827b1b5a125424b8cd9187e15041d3818d00561e3403e8109224100fe18580e50e2a1c5c37f8713007e005400b82a3053e01bc05a869f04ee2a9c15d8cd90d6a017c24b88ff077603f43c6826180fe0d92037c2a301ca01bc16c87130dfe1c541304185830a1ba2130c6a104c10a8e16c803f002e005407287130dfe1c5c38a830b05460cfc023869f06c61f3416f83511b2618b435086af06ca172403e878d16fd0d8e16c833f01ca1c5418582a3008e00fc38980f701362c0c13b8b4d0d6a1514216843107ee2de21a8c30b05c6404402d805f041e15145a6433f807e039418580b50e7609dc0cc86b5187e) (q (ReplayFast.packedGroup 6 0x18ec59f441d8b22165420e8bb48a1f1c6428743338b960fd40cc819107ed0c862b08dd88107020c04c89b10d3a1b0c4e04083936e020c4a9857f1e35020e041869f135d020e3508321058e25c449982c913522634041802f1365020e5f9808286430c8419980070e0e3ef2199c33304a63c22190c33304a626ac350898d136e1adc34f869d079212bc27289af138226cc4998049078e2fcc19089a9034245fc57a89ba8a17142c29d457f800e027229dc55117ea002a193c06b064e2eb220dc7150a6e139424886df08361b6a23eccf513810cce04e800710f900be04e802f053d02764df8ed90006236a017c09d005e2704381837d13761b6c29d89b722262fea017c871013a33d42938333137a11f438c81310dc200bc4b8857f234a26d22bfccf50a4e027419985f6805f098c62d802e88fb027467a85270db5027631689b50bee2a5c38a806f024e1a744e0809d19e90df633383ef0a7a30f42bf806e8307049c54b402f8d8a33d47df852720b225c419989bd135a1b946de871d0e3226a44dd82a7005e149c6b38d9302f2440c1738afb0ad212d44d741318d8a26ec3728dbd19ea3efc2968183136621c430d86e10db604c40178d67076e440c2cf85a31ba104c62968e3f232e16742d8813109fd060e67a8fbf0a5a1b144dd86e51b7a1aac2c48603030638fc7b684070c360d4e296847c830714b44dd8dbd0d56186c1a986e10db60df44b890b105ce1ca457d8ae706fe05e41d883b70092076c0c1461b829600ba1bec6e10db60df4394460389a624ca23ecec50e521b6a00dc25b08ee244c34d86270c6e18fc59c8b8108fa058422c8d4b070e08f400d45fd813e0972135c26b136917de4de826b8bb626da051c0a304d500963ca802481e300ec078825c8b4b12f42d241318a5a04c21b5c00306d517c600190228993000c60f41d38d72074a1d0c28f074107be25881ee82ab12f442f410781fa110a081c4c902a90076001801c816b2b840404075816a01d207bc0f700e903c6078807481fb03f403a40d381a601d206bc10300e9026e04d8074802f005c0834015802a035a2f7c5e11cd517564a185e1128d06062f081808b1f14248ac42898c5a0d7c14443938d3a0e4a29cc69d17b9109e2138a5c89eb40245144243897a090a1fbc53907ed0d7e34e862d02962f72144c6251e2509867a1835e81f303e403a414b800618b402a8f0d00062e1207fc6c5017b17ec4a940b3896a2bbc71d40578c623d0c02b801507ee026202bc83900ae026405b8408813b102404c40578132102402a80030c5a02f42728fbf09ea262a02ac631107203ec1308055013230dc144840907ee02cc687848a80ab052c41c80fb000618c431280550ad23d0c2b7856b001e07c4281840f0c0e2d1c0a08e9f00ae027452b8a5b01fe0dee890807481ff3b8c0c585fb12d902760a580550ade15ac41c80fb0c623d0c0078503081e07c43038b4700ae18bc3e68d8505ce3a7c0a0856904c218b431286b914aa26244d289d714e2036c04e80751dc605e40c580ff0b1d0156001805506f6189400180550d72174e6128a568b8b04941c344ab9faa39cc3754289829620e407d863105110156130862d0c4a052c41c80fb0c6218bc52a8a3114b201545008289986e140c310860905ca0b8c74f8149161212ac1754055924a23740018a5d1312223c2a7810d098e0cc414489a5052a1ab440f881d104e20a45978ad9154a20043a0865d0b8a144c2e9833905e2301c32d8d4700aa2a122e9c925111e0b44086880d040a38f22e2c5950b2204642308ced05e208143fa8092851303ec19882e70916153c73e828913ae2c1c18182a71426141c0948ddb0b7a17e4060839b13da027454743319c5a252a144c0fb0282003c608835702560b9430480f4829720e407d814b091604ac27f414b907203ec57c86310c5a12942e2807519be04a40a54261907203ec31882890c121414318883901f618bc60d87cd000630440078b0704c20c0c7258313058a1aa2144c33120e5098600182210c5e20e460d9061182a04a413b828904c11716252840d0a0a047c081806101ba01d22dec4b5169638ea02cc129187e14b405a820b00b116d624e85890aa216d475a44358f8610d436e43418682089c37445b99b36259a2dbca550d7a2f2c2dac003143d01ae36f854118d101a6034806b0cc908b600189ef149201243e58003045a29222d6c2c9124e1c8412d84e702ca01fc62943ff87fe28c22cfc127042e09cc18f40818b3e000c76980070132020427385ad0d823ab22d6c87b149502062cf80031da636f41228099000e124474980fb0b5a16d404086c1223916d62da8a4b146e17c44b245b58d8219622d6c3b7160635ba2d5c9d10d8227622d4c9830d82262a2d2c597186a2fb22c3cccd0b0e293a2cfc69d0af1164e2ec8a18847334fc61f86431bd506f611c81bc8b1f0ce4598433b867627620cfca33140628940cf894c8b0f1b1c51145858ce219cc00745838a762b9a2c0c05f00b61514846457f841a2ac21b4c9c1129a0da44ec457d80fa01ec33e429f853e36f212ec09d00e9001e003871304ba31e48d9871304ba31e40038627053f000c14f41f9931a07e44d6457987222894068c6c714a100ee068803a853f387c4dc86cb14390976003863f187e2acc14f862717021a7412e869d0722) (ReplayFast.packedGroup 6 0x67c00381bf9492139c65a419f94922974050819f038e02442739130833f02442738a33095e11fc5b689ef129a27640ac8a490a1608b451240918142024405fc02b0835024634f84ea805b29244a689a7095e28cc23f84db09ce2db44f784610ff61ee43cd87730122067c4ec8159174200b452e89c1000e0204126854f017e33ca048c9a7129a0a4c519826301420704470892902f20e0c4ec815902aa2ecc0488265037e0dcc19a833700da1e642f18248870702841e48894833f269c0cf847f09ce2db41c189ee833f269c4a682930132067a1c1c49d1492253414980a105920f6c27584610f36099c17388950e42096c2d6845b070511861e3880518c9116e11e816488a70ab4153893488970ab449e43df94360f5e2f08a1e8793249c164825b09ce21da1dfc81900ce0194031804f009601341d6c5db1a790be647e806700ca018c027804b009a179c69e42db855a2392160c71d18e90aae00182599492008451f82f9030f000c0c38a57004238120c3c0990a5e096400186a1186e148c0af80418006001c05084e7124e2764519825714ba269c34f8a15129a12f406382990fae05644e08675131616cc1958e0f1b32125c1d380d7030e3f6c0ed81a1008209c65df828484b3000c0108eee841301241eb415f84120282010c0210d42057a0e3c2c1184d057e00183ad0042071c12c815f1da5096600183ad1db1071e0e3800314b60aac2838a3304b209c461b81950ba229241da85e713dd09c60018a03098e356440f8adf00062ab45014259875a114a0e3c00312da000c6dc415f8a523d0c32a81eb09f2103413882e48043000c524802114ba14b45598533079202640ca845714b50086010815f038e02640408c3702960b6a0e3c0030725057e0018f1e80431b3c0018a4902be296c010898b08a62c2c22b40218006057c0108a5a82bf000c05081c70131008601082630006057c12c8a03038e112c782425980060084367847f0d7e270412c87d91952003c1a388350a9e16c41df42598d9e072e0018ed282bf000c7a185250e4a096431d86930d3611342d7918302be3a0c00740218006098c33f86cf055613c421b83df1406026452d80211466000c52481cb08af17a44b643df8006292461b853b038e170a010c98b14ba27644708d59103e2cbc01083de875b2acc1d688548043131c01041c7986e14bc0e344538006052c769444b986e14bc42a863b06021be41d78d330416104606b82e287930eb458185d08557000c155814b08210aae00183c913160aac2e58195186e02642258a5a882310440408a5a8823000c1e4841113150aae050896d0556296a1e4c00308a6296c1e480a088a7000c229819712da0ad44a64453851a09d40018cdf0ba2253421882b31c662762225c00308210eb655980030a5a280c2938a33075a0854050896d1316296c15584c70d5a207c56f80031466296c2968a03098e141c1cd8d7d090d1046156894c87f7040456543f388c2154c2c843e9868a3e2c1ecc40721150a5e14b85ca877b367c17584fc872f02dc58143698aae163a035c3691a7601aa1c9c5d314b50da685a86da81eb04ac09380f5081e09721afc52310850bb600c819c8597085c0938060852f062c0ca806101f240c20b1c5c908b6184a038cd670c5a459c2e48c0f07660ea403f8071033902866898081052e172c0508163007e2ff4683808282c73f64689808101420a5c2e585c907520ecc0b182530a1a026427940a19fb2028468942979a260e4c040427182820d5c00741d3929a28544d389d9146633cc0e98369007e2972076ca0301da2922126ca331686295a0b1c1631fb1083e04c83fa837b2ac4245416389d206f45c7861b02c506f6524896d0e3e385a0cec60f0c26114c208416389d21a7435b819d02c60cf412680830d8a257a0b1c4e90d4206740b1846b08e21adc22b869d0a7202648928409074e0b2c1f8826f04e201d403081d51aa23cac7ed81bd1921075666d867a8013002404c419d82c611c427484570d3a067416586a120d6005c050c2530835005e322864f00b60864107821b04f60bb416e83e901420b8c77288a700f6026c47d8016833b337c023816308d611c4274845705961a8434f829707e60f641cb819d10aa0d7c28a8816833b006466f869d03aa0674030827b041e38e429b8645114e0fa4176c08305da1afc76b429799be11c434e854308960a5c1af806f077a1b64894454399be00641d483a703aa067471c827a8897112c062854d16f9112e23584710896094c1af80990a86152a225c64522523d6c20888a682c713a4023844b02c601f430e46218d8a020a225c4e908961876274869f1ca1115e38f84e908ae0b2a20dc09917b902be29b87150836448c5a280ae818b14dc38a91231b96093421987d0818703140618a868c370aec4c54369929a12f41b446038c061f3427f850308a2003a301c10115a514668308519080e18a429585031fce035a2fbc5f708bf30fc18d845e8bef17dc58180b7063a374a2fbc5c9076e416222fcc3f033209ec61f81990a822c0c24785ce88bb08e422f8c3f0a5a1b4c0cc845d0b9d117e5a6845f160509b6575826c883f1c7c20f43ed87a60fb20ecc72504b611dc34d415f82be1c94346847503b116c62bd8577001d15fe349844d0cf90d2e1a5834d001d140628086fc8a77))))) (q (q (q (ReplayFast.packedGroup 6 0x46c41f08121027a04fa07ec00311c203f43f48809034e235400386b911b9069e01a80370cae175a07ec00311c223142ad8033006e129c25e889c81d303e412e40bf91b61b2c511408986ba0b7c16e808501e62a5c30686dd0dfe199c0f580891b262992044ca9700c210c4043c5c914c902160f981eb01fa03cc202806080cf189c38d8087010a019c36e40878e36001c1518a3a810b001c619406795ce1c6c313800708e62b5451d8a450bbe203c4b44043810a010c49286b9086d010e4728067120a010c49080851212021c04080910e2a243405a88f9086e2fcc04440858086021449040898d4223c2043c0431242026448480858d3a1b0c494406780861a7c4904065860a127a031c4d9076a237a027c2290dd1013622f8499076e1f4413d404b832e09d2021c043009610dc36588f48097010c36288f48037076400d863d15cd010e0e4804300960cac05f88f9069224a435c892518fa2dd448689090aaa08c2025c08900ce0194031804f0096013469e84af05b6019c0328063009e012c02680e88087019c0328063009e012c02680431a7a021417c84af0bb624445638088810b08b404289050d4624a40d3808711f1069e12787ff0d82246435c8925034e32ac7cd86c30a9e41344844085845a1ab441387790109093e58f834c849b0c1442584e10db902fe11680879582417a021c087017e010c47e84d511c902fe0438089920213344724043810e010c831890c80870134027806300ca019c025804311d2021c2578ac710320224478824d067223e405f80791a7a176448e81d909c212b2126c4af00ce0194031804f0096013449486a3120a34f425a84bf120223f4074cac7049d021e043877901d1021e04380e9904e0d32045c0f700c1021e04589290d462414042c8e5011223c41168085010e03a2045c801011223c4033806500c6013c043804b0116013419c88f9049a24342cb882d0a9e1554283890909fe03ec27e8d3d04ca40cc30c426589fa13fc07d804311d2176c48885cb10d606547ef424d811223c419c88f904ca069e38e8305067a138436f408980ce0194031804f0096013469e80890bc22472044c06300ca0134033804b009e34f40d388f9055223b411682710d5a20a43a0918f01122494173824d0e321454127424d921a418c118833b0499069e353890504e2069c486833b046308b46ca41a780c6019402680670096013c02188e906d60be469e82bd034e0dcc48e825b0e4a2cec0ec823106d6010c474834f069624a42f0891d0d82096c392844d0c4a24621b9c36b008623a40d385e7123a23f431b81d886d70134027806300ca019c02583be869b08b4356433b8aa2156c21b42db8bce23f2154c04311d2019c0328063009e012c0268299075a206214cc2b9184d09c647284c3049b1a9c482422d845a23e415988e48477065c063422d839208b416d88ec845b08ec3528929008623a4146822d11ca0a84478824d04cb1ae4492424f8bb62062126c25b1cee0c5438d8b6307160d3473c422d845a08ee47882a111c908b647282ad056623b447c81c9008623a4033806500c6013c025804d04b61c9469e85db1222065c59d8ec2839324740d3c5e11229031e18a8ec08087018c032804d00ce012c0278d3d008617a4490404380c6019402680670096013c69e80430bca2472044c2f5231d010e02188ed0112018c032804d00ce012c0278d3d010a021c34f86a111ca0aa448288f1018e069c138408980c6019402680670096013c69e80890d3e239448284b71202094c11d408980c6019402680670096013c1168d3c8087018c032804d00ce012c0278d3d011223e435088f1045a021c04580430d3e1a7448688e5120a24a42ad85a48113022415788e48113022482f86a111e20ce434e89288113018c032804d00ce012c0278d3d011202143de87910bbe244434e8929049a1a840bc88f1034e0722126c06300ca0134033804b009e2d5436087508477177c40c422d8bd623f210ac3a7092103a606380e88267359c09982150c5a17248b38071084a3c5461f9058826704cc5fe406f8e2a01ba020c0412305083e7bf90388413296c010c0211b89074e51984c71405061e01583928083061c02041c782aa28fa020c02b14b601041c941c182961a140dfc1eb05c5067e2078fe71eae3d0a020cdc5004232a43ec80411cea101c1a3908a830f00ac52d815f829637120aac02b049d02fe2718b248143018429a8b22805b03ec301402b814200b4015841b005a02fc52b82531c0900b6777802d14ba0554107402d805a1c54151808082ab27bc05f8dba81db17242e583b7031606541fb8060817f00b4272871f02be1ada020ce3706d500b6020802d14ae292405f8a3f04a6447a05fca49005a382a020c69f014228cc0168a5701da02fc4f7402d805a28cc0508007124e010450180990676262c350869f03a501060038ed3000e2f74050802d124e27645198187092a027c0aa89c10fbe101c4a68159033e262c05b804100c1067e35083a1134d010616386a1008208220aac94d030e1a844d3802d092a027c050892713b2001c52e8a3305321a7c50a81550eea2cbc72d898b016e19d428c90650df63a6a048c06b173d00b604884e70092028401682c9033e096c57a85ad047605920cfc1bf012100b6048819f13161a84016419f8122) (ReplayFast.packedGroup 6 0x287c67a803f12f61a7c5028a1b008637e40408cf3041e1a844f984b102761c5c4258cf1008a122450c413b8cae21cc4e483e3051e301c0ae883f07960f346098152818b0eec50540af85e6240a037c53f187e2b9c695404380de010c438808080df1a7401580af00122cac004820f0d3a00ac34f86a1018a28141f1813b030625ec49e867705ce01bc04041838d3a00ac004813b0e2a04f209dc69d0056002435c8a22818b1a74361802a8187024400b40af815e001c02140af80121a745ee80c309ca374438a80c50a6e1b6c36f8183015d030e27280431ba21c5429b851502761b6a021c0090a7100c601880430185059601880430839053e018814e82a7010c544400d80860032090c04305f9008e0188043004503b601880431ab9024e0188092816b00c4021839c813700c40218a848123010c018875880f300c4021873680db00c4021875480af00c4021806c808f010c39a402d80861d4a00ec0430e65005e021874e80130204016869d0056005c048800900f21882004c02d008e002402b869f003a4494219864f04361a7400b8091081207240158d990c063efa048c69f003a139489283f1058e024421990a1195d0246163869f003a13941f8804703923eb420480090d3a3f9c26482bb00ea101c0c48df3195a0754192401780ae00b4023869f03923eb400e84e5224a1024004869d01220fc400b8fe7099201d42038061031a07546a840178d3a1a8421980610436086413a82c5002d024602b802d008e1a7c0e48fad003a449420480090d3a00ac362808306be003c0f88e9f00f210cc030821b0382414c47d823d118d01e634f81c91f5a00741af800f03e2011c20480090d3a3f9c2648ed5193a0fa4307840717560b2c0ea809a80af00b4023869f03923eb400e912508121a740158057076e03b42e5833311360b2c307867b193a1882023c69f003a139489281c9008e015c6bf83b716aa03b4199889b03fd011e34f801d09ca011c20f8121058e22da023c69f003a44940e48fad02a613940238441116e36fc1f88d9f00a30d84620402d8d3e007404884e7005a1a7403c8081031e014401586a1016901462969059046636b2016c0790d3e007404884e7031e0204129869d00561a840b280070a5a36b4016809f1b3213fc2a7805082cb1a8434f869d00f200ac05ac6b907fd00b634f801d005a08a203cc69f003a024405a82530d3a01e41c7802a80f301e434f801d0122139c0c7808104a6083c34e802b02ca25d45bd8abf0ab6062c61b847b0d8a020c6c283fb20a60cac1a28c71001e304c877883f1c51062e34e80b50d3e007404882530102059411840798d3e007404884e7031e01e40c5418f8a562c8a0c5c69d016a02440408ed90d3e007427382c51c9202d412982ff192e08b47ac8af1186e123c1718219031a17c406b40918102024434f801d0296172c0c78c371fce08941de840700c2062c05b819101d203e4188903083171a7c00e80910296063c61b8225077a101c7f385cb0316018434e819b048a419407d855d1fa9063e048814b0b961a740ca81990416063c10b8aa90822091645180828123024434e802b0d721682118ced9045b1a7c00e869d045a017c2038c091c6213241de8c9308aa10cc3758499151a026a116c69d0d3e422c1a28347001e43a42068fae81231a7c00e8007010214b404886af232e36fc26485030c6a0952107c69d0056188434e802b0d42083c4d2822d057e00b61878245005908b6350820f134a1a74015822d057e001c0408245152e1322116c6a1041e269434e802b0d3e0afc00e8081080e08a63ab8060841f1a7435c802a82cb16b449382c904b619ac273816483170a5c0ca818b062213ec03084c504b907fe34f819d0c1e07241b0820f1a6609820e4c523003902fe1858e0905a5027605f809c827b216c1c840e781ce365c4ad40e79c7636444ac40998d72108a01bc509098e2ba201ac9510bd22672018c8cd013222f434f803111b100ce32885d6806300c447080990d4622f2018c22903fe22a444e82a1006623140e485db1192179c45a80310d822342018c099117a13743128ac7161622e445284cd006100ce01a81ff115200cc1428037006a176c46487ad0f6220244148b270d5a23442f384c70c4a22d459f88b880630ab401a8031006600dc2ed8b971192209441388090ef2178459380e711aa2344054862511722cfc09e404b8586012c0edc2c3032e096c0ed8e330c7217441d980488453178446a41ff81321a9c45e41c98bd2228207ecab103e60c9204cc09901fa1a74470409991b2026446081c90d7a23720e4c5db1192179c45a85e111aa03f4470870115a9069e6c18195187d03f604c86c31181026604c88d901fa231425d800311c200dc019855b094e1d8441385db119200d43f48809164e23440a585e911422c2c4528b59113904f62f388b481fb026446c800311c2127401a8033006e03f446a85e7116a069c45c84b503fe39142f485db0fd222844648809164e23440a581d9161604f20d3c09911b2179c45a8dc70bb6232209ec8b1054e229207ec0990bc2236204cc09901fa1394291813d034e2352004c09909ca1c5400441a78bb2178c4648d81116904f604c86a11152107c1468409013e127401a80310066227409088b509823932090c71f0132148c20484e508ee)) (q (ReplayFast.packedGroup 6 0x20744028aa502f21b3c5ee887323021a947078a1b132e04340d681650ab2024400b82bf0c3e27cc6c18a1882cb1644250843d02c90a166668e2511b509c60458a17000e288426789df098e27cc46982db04e109fe0038a2100962724153808b142e35641e786ad13e6281426782db13be09c64ae80630129091651287e3066504de0a8813706dd08c670e838883d3387417741118e0209c2038ca990c19019633387010c4e2f3c6a0830f15323102025ca1b0222288c0258071069228943608a1d00ca0cca038c00714420f5c0888a2303d2012c045871b060a0b4c729884a8097001c51082dd0592012c0888a230e0a001c51085e10bd2287c4ae863704b62f3c59e8ae6809707a40888a23009626c40038a210116228c19289df00e2178450f871b0c6e096c2c08e430afe2cf411e8ae700c21714371406f8e0a01bc0e141e98222288c0038a210bc22c0450f41118d9e02743678bdd048a111c13f8007011628840ed8a1f0d46234c356881d100a28141a486bb143a04442a783e50945076618a849e83871c1456b410b8a82042a077c08b142e001c0778a20827318b40f4819120b20edc6c7408b800e28845fc808a826f04dc09c8ddc8117287c0e1897b170e022a0e1ca1f0462288c0e181d9139108c61188a1e842b085414241a3842a068a084ce2f1bbe138c0848dd083b3009c63e89b0833b413c0ce41c38666070c0ec808b02c31a2434587250c7a2ce4573853d02c20e1c2dd8241847a052422c800e83b3001c510824113be0764160426f84b62cea120c007048228820e1c1c3143e09bc045c231144502160f881eb010a003c200840b011509be194871d0676070c50f8007144211dc4ef826f120d0cf61a283ea86771a64199c1c3143d0ca60038a2107be096c1544325800e179c510404b800e288416081c3143e001c5108a1b00960b7217ec3ab0345076e15480071442076c192899683b70bf415d8a19000e28840ed82c71391076e0cb8fb3000e28840ed83de864b0a8449e42fd800e2884225897a85f3286c164c00705922882154c2db12b909263808637179e31e42188d40804f070c0138a1e8483179c50d402785a2009a116c6a31409070e003822c804f26c435f8a23004e1b1450b8a250e320df414f40279362009c12086c50d4a2892013c007144212740138b59127902561548a18804f001c51089b105d20a9c33f881f103a20a45978aa50e822e9413486c51a9e28943528997065a312c5e0820106da36840e18027012a033c12487970ee109060038a2105d2098c4cb832d05360d9c50283cf103e20744148b2f154a1d045d28c4b06da05e40d081c3048205dc4ae42ed82b224f2118c23111b50b762ed8a1885b7001c69b42c98bce277a163c2b312790b1615d8a18858334d44ae42bf896a147415385bd0d5a1084685881e8577001c51082a98bb6286a122c00704890a5e50c8003147d0a3e2a7903719e50a16248849507621314030427d809a12342e742798006265c13c86c7133d09c61388b8a84f3001c4d1899d04f2179c4c84279933a000c4cb82791336001c2ed89a284f32cfc31686bd134902c652c89a50162252a13ac271137a000c3658a2084e334ec68640bf86160b4c05f8f3f023e05cc1a8421fa082087a0d6c1ad066a0a02118c6cf17ba33343868667046109be31b85f314310996360896484a7094c3084261812a0a0a129c40d001d093e04890568337066c51640b99c022c0410580b8849b341c23e4235846a082e2d382c11c0218b46b385c9076e0ebc5738353033a364c1058c3e846b380453241098a6e049c10d810900c104ee09d85ed08f1042e29f8c3f0a5a3504085823483d314fc61f852d03d20bb2118cbdd0b0e08c43ee8500848b178451042318d9e2f742c388db06ba0d6c00786710d7a001c3778a211436176c50c8231046717842db42318c4a18342248690845b2fe4510407f80fe01ec17542298452000c55042298e0a2b24532421995ce158a107c46f0ad907fe29f8c3f0dae46520d3c541034d018e6da8063034f2c0c0d341d589b20fb20e4c14b0b9507060c48278834701d424a419b8b6a283a0c7c53f0c7a0ec482d4171876e05c20c6c59f0b9d062e1018120830725ec72089b082eb01fc15e834b16a105c631c85d082a7250c2618a0a827725042618a088013000c03d8101001200640a980eb029204ec27f4153801220bc2078d9f186e07ac7ab821b1c3504ee2968ed2820f040403d8e0705be03ac07a83288013040408384ff0a5a04ec001800904fa1ae41434107820e05240a381a302ba367a083c00900fa05c40a481a31b3e104c02e810105ca041c0ba8c110006040474984990af6051c0a4818304de054a0c1c1011d26218c24c415385161aa209dc10100fa04ec0a98e0705ca30dc8188d9f028e05742098107085205cc2e5415d82020b7c70384071faa03d4030415382a601545548fe703d630da0a9c01902760404221413b82020524818813b10aa04040a49031028a3ccc1d780551a66097209dc101029213fc818848f10a902067c48afa808b035c2814043945e284475285510006288201fc70506920932003c69d00122f74003869d0d3e00240218cf3041e00ac35080811bf233d4361803f143628144bd8a1f008a380409d84b913be094c2c94045800e002434e802b0d86) (q (ReplayFast.packedGroup 6 0x1bac309836102963b32028c01900063b6402880d709f21baa028c00700063b6400c850714b201440958529025214bc3e6848b146203a4056800f13ae2c1c75c80da80a3000c76c805103e606f2028c0070a0e296401989d700a21034282854f0ad60372028c0031db2003c0f88ab10f9900660018ed9081e014400380af0032141c52c803315f2275c2a7807b0ade037651880db8ae2252a03dcaf900063b6406d908311863d0c03d82ea81b7097c7a18ff5033e07ac10d823d05c102be207801900063b6406d803315f215ec2d881f102823e2c30a8cdf015e0b8206dc40f00063b64028c0fb0202020c02886228107040407d840f00aa19547c5806101ba003a019c0031db200cc06d80830159036e1818503067a0f62056ca0100063b64056833d06860d1c58380da815b001c0018ed914b22a4416f898905ce0cc2019c0031db203d404180ad000e027c28380031db22964500812109062ba45838adf067a207c5488032815b09740018ed901ea01ec19e8af9015a0b940f885b0815b001c07a8a131402000c76c8a5904ba103c57c854f00f60cf416f8a91089e02b41cc87610782209c01980b280f72be4001807b0ad608840a587d28243000c058c00714022964509809f1c562b7c40f90d51db22ba4019894b01620acc4eb8343152100ce0038a591312348414a8573134a00cc5d140f5800e000c76c8a590a06101c207825d0c06027c1738d851836275c4c482a71d1d02b62a784a1078222ac12e407b94ba3afc5ee8ca9147a001c7bd8a588067001c76c8bdd00660d84090800f14b2291c654851e8067001c5238a5900f60d5c0048101106a280416f8fd51c0e153c2b781470b62234c0ae80f51426367c61c8061086210b405680b309420a343f4828b10120684019860c815b001c1e080ad205504860f8835508c5046e8828972822f0c5408ac45f0dbd01de0018076822723dc4e6410d82e605a205fc9c706f224d205ac92d06f2256a057c5850785020e2958c371b0a06fa02ccc1b03e9012e04189bc805700ac52d4029987e0852013c029144609c403b8579009627240038a2100b225ec15d8a190052288c13f881f165e0a9c01382e71ad2099a013c0770af2012c4e4805912f6009c4d882bb143202bc0f58029144618b413f881f15be364c2838c3f155a27ca057c029144601dc2bc862d02c5029e17980af04d21b9c08a409584ae087203bc0071442025450d80770052288c02c897b04fe207c597804b1392001c510802713620a9c1eb808b8fc609241738c8880ef00a45118007144218dc1eb4059855201dc0038a2100b2442404a4059932e02d40538077000e288404580590052288c131804b13920cac1968335066e060c4d8830b07ba065c08683890e0202fc686410d93621b940148a230c0a02240f886cd121610e404d40b5800e288402c89f3009627240458a17132e11a44148741053602d4173811a816b029c37280291446265c05a824514320a7c42d87011a8902d60038a2100b227cc02589c90116285c23488290e82207c56f829b00ee131c0148a2304c621cc16883dd032e24f450c815919fe0dbc1b882030242044c08b8ae8814f01dc0038a210116285c02c89f3098e00a4511804b139221cc512824d0af204f418583dd0e5209dc33f8627051a2d346ac8507103e209c4148ae915be20043a080b507c60aa40cb893d14320564053857117d233fc2cc836f06e2157c10180ee816b001c510808b142e01644f984c70052288c12685790096289409e87290c4e2d3428389c900ee0c2c13b828d1ab2207c56f848110521d04413880115d2341c13188730572257449e8159014e15c42cc86e7083237040c5836e80ef001c510808b142e01644f984c70052288c02589c9013e01dc512824d0af204f43948627169a141c0948ae90a8a0a34158843112ba31b41624077826a012c0148a23013e02d428380071442022c50b805913e6131c4e486a5132e11a440f8adf090a0e6c0868a1902ca1b7c380807682cb0c2c3e88633053d04d602c89f3013e001c510808b142e012c4e486a5132e11a40148a23016a141c414874105362d3437089b105ce0cb408dc2ed06dd04360868b4d0dc20a7c2cf8d8e821b2c0c316864102360a7c83586ef161d02d60038a210116285c02c89f3098e012c4e482c715d101660148a23016a117c0f4810d0052288c05a8c3f049a15e402c81eb0ae904360148a23016a30fc22f8a19000e2884086824d07ba064c67d410d800e28840148a23016a117c11840b58052288c05a8b4d049a387419940b5866600a45118e1d0c4e15e2026c499009a0edc2e390588053286c014897b199a001c51083330bd2176c05a895c81df00743ea40b596ae2862014c08b0d9e00a409a85070096272417a81db000e288407786ad103e2cbc134809f1436001c51085e70bb6277c2498a18805302d401482f8816b001c51086cf17ba333433383de8053012c4e482f503b6001c510808b142e03bc57d86ad103e2bfc44482070c2e2cbc13488290e8220745528adf0d9e2f7446d8873050a0434195835906ba3a04057836d13b6265c4858151044635341308439005202d40488764821b1b3c5ee822d199a236c02589c9000e28840458a1703b603bc356881f15fe222430b889704c6183c306808505ea2bec10388271002) (ReplayFast.packedGroup 6 0x9be392826e84ff1b140254275852601e2138c2e90095099e03285e30139098e13b827b032e03a2003c0070fc506a610980d70dc206a46a0414d988a053407d80d7188e17240f284310441053610e815d043608246238413221e018422482570299098669f86dd0412350212cc5eb01c1092e10d824a84a702742f28064849b366424c8495076a1a9c04b424b84120182124d155021b0b8c3e6810c840f03842ef8064837b081c0de800e848f1b7436d820915cd0916360802a848300ac11bc6c1016108ce1108f65004d055e6a4883b1f8e0872075c0eb00fe08720a8c0990bba0192061c15702a2030a0fdc0770d8e02c2087c10f0bfe259a04ac2571a661a4c0fd8195012907ee11b81fa84631b1c03b422d80ee08b44c2803b087508b633f815e82fb1c140be422980b61952112c4f10a89088e2788414804f140c013422189fa009a10ec4ff004d035e06b802681f303e4013421b8a66009a10ac4f9004d084e27b802681f703ec01341018202009a106c52d004d08262988026840f15ec01342038ade009a0fac56b004d07ce2b4802683d314a401341db8a4e009a0e5c525004d07262068026837b15dc01341af881e009a0cfc407004d04d609a8374833b086c89e419383da01f2019c0331f51028627180a0809b117c02640318f3a00c20c5c30b08b9060e123804a82fb0c5421a401b8e3a006a042c1f3010905de42e80dc82e714fc6f6416d82fa037a0b4ca7f01bd036606c804a82cb441c058416394e601f20afca7500f5046e229811a82bb14140134153813a052e03285e501c1001e00382748087001c0214149800e08a20a3c0071f1d021e0038086828b001c217413d800e3baa09ac00718f504860038d08820f001c78c40fd800e3a8a07ac00709a103a600382ce81c3001c4b440df800e28ba06ec0071115036e00389d481a7001c39440b1800e2932057c007059902b600389a2813b001c5294099800e27aa04bc00709dd020e0038a1080fb001c4ff407b800e261a03cc007129101c600386a880cb001c5224055800e28ea028c00714c901164a185db1281010600380968077000c33387010c4e2f3c01d807115cd00ee38083ef00760194333812b063e0834343403b8c4e1c0433386dd00e21f42019c00702a62912010c0071c46268c0b689d48027001c5b489ea8013001c46540038006072c2c34003800e000c0138bdd0d7a29640048667174500260038003004e1af452c8f7d00062f74351800317ba027435280090c1e004c30680850042303c1ca842500fa067401982df024e0dea019c003001218340108c0f0892001c01386bd14b22f743778a470d2208ca010c5c90013000c01386bd0011006603c88148027000c01386bd013a225c004c289000e000c01386bd050d000e0018ed90012040400980d703e6006430a8b47112e23ec206833d1eaa0d9200cc00700063b64004810106c2006435c8392803300240018ed90026035c08080fb00f6006402a8020803300240018ed902020d847668018804341ec1128061001e0a4466d4019800e0e32009c0031db2002427880830026055400380031db2002404180fb0d72296403d8fe718723b32009ca3d0d720a5a004c0030012004c35c802b081e00842814009800e000c76c800900321f3416f82e3091607ac3018f43186e00ec0078b0714be00cc028403b82920514282907904b900ce0018ed90032180c35c82588033001c00480031db2006435c803b00660c1c60d8309080e03f40228cdf1e8610b43938691072500ce0018ed90012006435c802b0066057c44b403380063b6400480190d7200ec12580330082129418180990282003c0a48147020d026618184a500061ae44c589d900560b9c2788099015a0184093825d0182051c00781f105ca0cac34187a9165e099c0bc81af03920a5a056c1eb0436183a020c0190d720aaa01dc003008100ce00180190d7200ac01980411f6d00ce00180190d7200ac76c82ff015e276200cc00714b200cc4eb80190566252a00cc007000600cc52c80091db200641838c1b0612101c60480fd008a280428380ad0a0a014457481470bf900ce00480031db20c046c284070dd601140568032803300240018ed900320504058803b04ba049c5d5829d05aa0d5c129403b800e000c76c80090162050452c803b01a6252c0078a130606130c02840b18dd63f542068f548033001c4eb898914b20b9c00480031db2109c4d280190162225c0a58f7c8163001c0588a5904ba03043418c130f621ef4414836f0d5a03844a540b1800e2964134879b165e2a943dd881f213a0dbc35680df12950066003824b024e0b2c5d5806101fa084c89780da8013000c76c8019080e1034305860705ca0b8c76a824105ce306c0078009016213fa06dc1771a5902c6003800301621ae410440b1800e29644c4833114010066282800700063b6400c8459095601142838f43186e090417281f10b620e34469831104ba027c05886b90082280c4ec8ae9015f0acc4a6401983d60b8c10d86128027000c76c840f15f2140c00c80ad0026420a056c00714b23d0c61b8a31098e2802009c45903d63d5c10d82e11c3608f4009407b80063b6407d84f900f6035c04180ad18824452056c00700063b6403d80d70106040452c83611d9901ee00384f900063b640808a5903e6)))) (q (q (ReplayFast.packedGroup 6 0x146e88d99004e08740e48203001e0084098805c804300843e6407580b2138c0028075158e052a046c13b15c501d629b84911ba201966cc808880b300c402ac50f009b31f414f403183fa00c401540098d860022018c0050a6e1b0c36080b10ebe364c13f80218a6e350404a8a990f4235ac01340098a6e02340f98d990439001600280091c3a1f4429f812d00a10026002830b017e016402680050fa200c40b9800907b6105c18582e700aa0084356881d104e0284402880100ea0a7c19386c301a6270450a8a330cfe0cbc071805f02b23174127859680b300143e88031076214fc18584990466067c14f403180b21a9c02680f5000a1f4429f830b05ce0154010809705fa05ac03286ad006202fe19f89a88063207440280f5014201d436189c113de2854519832f0aa23a245c88db7078a00c2050c8290e8201d43618e7f06dd019629f806501ee125203ac9330d8a253202cc0050fa214fc096830b05ce0154010807500ee3874050805902e602fc08580e8817f00244c789cb0d5a2fbc05f40e98012044c54e80e915c5044e5168947162a283a02cc0050fa201d470e8058821707842f6810a81d320a43a080e882173e544dd40e986de17b408940a180ea387400287d10a7e04b4050875e80eb00143e8830b00aa008403a8327009a034c0748173031e0024085819e81d300143e8853f025a02dc074410b8d5a207455286c300b903a60268075064e034c00287d10c660c2c29f812d063a067c1198221004e126424a81430856025c39781bd1cc6051a026c075000a1f4429f812d009a02de36181c680bb27644a6805d134d01363e8853f0616067c119804c80eb0014185829e80cb04f424a405d93822f0c50a40598a7e04b43af404d8a7e126403284331c250016002845f0556001422f820d0a6e141c02a804d0d8628fa026c1550bb6273c5148c5f1285001600286e10c4e364c028400581d2001408a820c800b013402c81b900b2013403a805d00aa01c400282768113009c6a4821c80eb14dc2718494809b01640268089016e055c14f848f041a05cc085807507a6075423682230731055e02e8050816f02dc02680458dbe0114370408980aa013402e808900e230fc87e8cee811302dc02a8a6316721b82026c0590996013429b805909c604f45c3808882971b0c76f413d8466055c248404d8a6e2d340268c7d00a102263618f2c80b3016422f826f00b214dc07a845f041a141c02a80210d5a209c4008dff01121b0c3a68594822b1b0c06840898aaa371202fc5510aaa285202cc0591b261b84313875e80b3016470e808880b301643708b870ebe01361cb804c80b3016437086df01a62ce405b80970929016602c820f00be1d7a02cc05500ba1b7c37080d300b22ce46df8dc5053e1b0c144405d822a017406940598932124405b84d70089015602c80550d4a0c2c0834055843e016409e80550a6e143c271803d013a068c05b81c10295015602c86a500a904e6365804a80ab016410f832701a6189c02e86e100aa04e461f413d843e04f470e86270056065c3704139a1fa081a096c7d1061619041db818d093103a60c582aa8113062c3af4059843e016429b808909c6068c07480a186360c7405040e9807a02dc13d8277031203a2044c21f064e0164381802b0a6e04e404480b7007a0c2c3e886c301ef067c11940898e0600ac29b86c31ba212642d18dbf04410166139821f064e034c03b80df015a036c03c80590a0e090c5e3405984e6087c19380d3015a036c02c804b0d4601e4041800900862d6a02cc30b169a022401e86350c6601640b380b701d204b4797818901ee095424c86a3074e025a139ce1d0056087c3138197169a09fa10fc2370056387409c8050832f1b0c106413988be062c01582371b2618b4026813906161f442cf827d05f9062e22f8549009a062c05b8b0320b21b841db818c80bf023405b8b0307e9017631b845f20b20134370805d00be09cc62b40459672034a010c021032e087c14c804505660d8a12cc9d9056225b20cbc02101b6096403c82af01c244240cb917b016e33743e8425981b6096407082af00f109660a88021051a096461f82ab00560aa405b80a100c21b0c15680d3031e067c12042ad8dbe2a6418582328557387402842a984ee12641d887d084df38743af4259863643f20a8c15100a902560328d99004e0874212859c80cb125424c85a3084a0882009c71900ca18141548099002630f42c1863f0bba015463e8094802702640098637043209bc12c42a980ca006c07088910bbe0152153cdb500a1011e29080470fe10a960cf8612853b03ec0d78c4d01ad06be0d7860c830b061414ac1eb1eae0cf410a8ff88517145c28982fb008e1ed213acf8b001e080c11041cb839208a40e541f58516243c13a807a8397072c0e481f504410a4e0cf822085230c6417b428b921e02b2144c0fb004d06060af81a713c606043608a48834f054c0afc3b50006132c0d38493167e173432082cb02be02c414481c304890a2611880d30dbd057e1458003034e124c1da85cd02f229dc04f828909960024576815e85170ed453b828b14ea0ab42ea428b8006069c24983b514ee366403d8079054a0a4c06d80ad109e0a7a144c06300050a1e361802a850b035c10e41e9840e015204ac09504b1072e0e581e900c1) (ReplayFast.packedGroup 6 0x2c313806900160284313805900da011476a8b18808b350417081eb008a1b82036c62700b235040df80468003071c03680a10016000402b86c5036501b6050800b00023e0c02bc62700b2015c034c20900e9015e0a08d4105be0b8c1ab81eb001e01840e4821b0511011e05f821d008b086c0304001800e00040ee8005032500060e3804706c6031400382d7001602843138059011e046c302867f011a0004128800b0142189c02c86ad10521d0440e8805154a2b64302867f00122a8c14181ad018200343748651035e225c12e809f15d2141c14280751a822c7416f400d8abe158403680570ee21e6402281590b1a36bc57440018d5a20a43a0881d100a2a9456c881f165e2b7c0578a35133a260467f800905020a0c8568201003a1dbc3c788110bea003406186e9068201a400081b08187153c2b0821d1b5e391a047c0a10016011c313805906162d34171821b0412413a044c8a3009501c6289811c8017090400580710d862942038c6c70017001c00280410015013e4fd84c71455002e14f800b0d4e0b440038071145600144fd89d114a2220c05080c30c6e28342ad8a41009e046c4c186ad01662c1440f881d104e20a41e683c7165e2b6440288010e82279c33180eb01c6026c4b28793011e077c0bd80ec809f2d3428385711289002e14f8071000e028433f8a51000a27ec5158fdd133e05944e88469103a2b6455288050012283440f8b2f01862904005898301120842005c071000e028433f8a51000a27ec5158fdd133e05944e88469103a2b645528805001228340618637019a034c0de40098ab6002c37480b3088a089c027800880e301c4353829f0d82032c0388a49142a001c05080c301aa046c356881d100a03a425989ef01c6115a075d1811b8604da071c637188a038c72a81a905d6097c23684510d2a009c12b824a81ab073422b40718196030c05080070d82276451980d5131601c414f8a49134e11a440f8b2f0112115a000c001019d022604a8637029a31140de81a90f9a0b9c36b8b9301122ada074c54f08ae038e31b814c81ab001c51989d9134e11a440e8aa5018601c406a80cd053d03560508637037a034c585849a81a70c2c5a682130f99033605080c30c6e0c2c5a6814d0436082403081990241032e0028f408187030c120400d904e1de440f8b2f15be17cc00640c381863712062c33904a23f5a061c7090d82312205fc20905250286050800701a60a8c02840af82ee2162053cbad043608243e88c688143028412040179a46005c2898da281430144003818701a61b1409786c3012a08aa04cc30b0db9025669f826104362c0a046c00503d900662888f02800f001c38c808d0c4e006456486db187a017610b88ba8033017400c81c6811b0a7c02ecc7d000f001c0158019011a001e2e9801900a2001c02e4091800a058a046c02b00a2001c1204065938204cc6b380d51315001e361800680bb3acc2f0812e808b0dc43d3836e805f10f421f80b2803f1db4048833501990066362802e801715940658dda800f18b40e581db000e09d40cf8d4080130064332400783b61b82002c009000a007c003800b1a2e069a005c009000a026400f800704cd0026002802b04fe0024002802b008a0904002c065003e00141da800b00ba007c0328005001602340af85ee811b057c2dc400b89be1f8c31b8c3f042e360a002cb8900ca1a8c002800900ca05b408d801f11a61ab440e8805011a27a40058a0e811b137c3f1863703fd002e03b800b036d019600f80650c6e2cfc790808d0d8a43da046c01f00ca18dc59f8f210d86023400f80650c6e001408d820d0dc20b9c6a083b70932124404f84af04da05e40b8408d800a262c81d800513161b0c04640658012007c0698c5104720a7a00fc065003e0a7c040c03b00a101ae2ca859107e611940614065803e0444028401f838e007c13f801f008f1b14135401f838e002400f80458d8601aa00fc2370d8601540048005041a01ac00f84d91b62019424a401f801201540358005023611fc36788d301021ab440f882710522cbc3bc88010e82023404a801f008a0cac3608ebd0b56029c20182f1008d0116035820d000a01146a0830f076212646cc886301d50116106804501f60b7a046c00900d600142d4406b841a01ac0698627011a1b8204ac0091bf1023603a8d4081030834002854f043a03ec022830d1a820ec414740478b2a36740234075833e009c02cc29d02020d8202ac6f502a100c604b8d9901121242004c0090d4a015401884e3158e0142010c0fb1605002629b80091c5e223438186a300422ce4091805909c605fa02cc0090d46008428781fb00121a8c0108c7d000a14dc26f81f5028a1ab440e8aa507aa176c0624021801204240048537111a38bc03b802103f62ae409c40298d9600ba010c005001208b429b8e2f05ce1c0c0fa80af028a1ab440e8aa50ebe34fc017827921f60a040d08145010205e402481d7021d002629b805909c6002438c8477027e16fc0918de08013016400281f50042036c056802b00520024041402980f601e4271853707fa1ea459786c10162374404f802904e209a2010c0590a6e0a9c02c807500420ed402ec62d010d00860e3808d103a1b0c01040299b320174093830d10c600a202ec03d0916016c0144021954a01d402c84e30a6e)) (q (ReplayFast.packedGroup 6 0x1cc8b381d0801b0834000824d109d002e02180510302010c0114009801204bc0108009000e00344d0894705421ab440e8aa5103e2cbc56f89fd00a200a44c2800b12ce1b0c01e89bb0022290a014c0a917321fd4173802c80430024028801f025d002602880070012008401880410d8600a401cc6c517e100a60008315007200a41bb82df22aa03ec7e48b03049603f2020c03100420144361803d026500c601880090bf60992018c0090042001c451800100a218b4361804119c61ab440f8b2f0062092c10480ff00670a540e482288063364c00b82e703f100b66c981790a0e02946c7402180a217dc0288043030200840218007012e1b0c10680310929008600480510d8608346da810e803f082c000400980a2000400480070042234c00f80331bf200b42ad80528067007c028815f0045007e003802111a607d4028804d009e1ab440e880500660074362801e806715542f0803280af0a446c9404f8c5a000459f80b880430144003804f009a015c02086c3005a153c01085e11f0500860108059032a092a02cc09500421b4c2e5402180020c1410e80210dc100b60fa86ad104e200440e8aa515b2207c597802d0001015e028806303f900b677b86c5005a1eaa027c1f500a2001c02b80410d5a207c597804f0bc2058c6b38c191285013e362804e80af000403180b8809f1b0c00e8970809b001c0b4404780020d0c254404580020d0c4278cab095207c4042810101f6003c54b80610c1a116405f4043846a000201ec001060a029c00b821b041201840f58cab05c60ddc1c2402d815e07d400083670d9e1b044cf894513060d047168c1702060814145814e8053000418a8b4f04922d92011c5f9039d007e7dc851a803b005c000821b04122a5c03081eb0309005e00083050dc200f414481c90c120cf4254400d928e134c516400b8002002618a8be6800f00044488050800b045c000c00100ee00240028c7d005100160008007000a1a8c6804009800e0014020800d00021c0c28a804d0016000400380050d460022003c001008e00b400386a50001001e0008007045a01dc002804700fa07d40228509002e35840548078802f013c022800703ea011c056809d00ae1ea43f287fd008e036c0008077000a01f4284800d000e08b417880171af61f843d28d690145005e02380db000201dc002807d0a120034003822d00461704351850907e60da42c480dd0106010c05d86b308ce239c00b806b003e11940d68281003a0694405860080af00340008047009e18b403b800500fa01142848adf09020e6c043404f808e002a022c0470002011406f4047808e003400087e309be04ac31b8007045a046c03b8005009e162411286ad18b6207c597808a809f011c027800d0002137c31b803b0e0201dc2f385e90d8e28ac4f38965187a11dc072404f8002003402387e309be04ac5148c3d042e1be2023c001000e08b4023807702361ab440f809115be0fe42ea4047808e05a2026c62d111a01742a340478002011603b800d0e060b64014402f8aae04642ca400d801a0004028802d807607ea011c0ab05e63582006c00101020004002800d004601dc363804e8047001c0068001045a01dc00286a3023601143638be11bfe1b1c284888313a228dc50685f315d216f46ad8d590aa202ac1d1839f0046209c0598afb10020bc4473802d005e0e92022c6c713f500260048a72801b0004040804d00a1001e00086a3000d002e0fd8000800f000435280070106000403b800500fa036c056800b01be010c28480bb00f1002e0008b870a920142004c4b51b65001e00386a30001001e0038001000a34045c38549019212d4681400780021a94003800b001204ca005c29f001300240058007061629ac574809f04c5002600080070a9200144e2899305361ab440e88050011002e00080070a9201dc28384df001614240b4400b800e000428384df0121001e00080810002001c380829f1bde0c2c04c8b391e7e047c0864009800a27d400080770d4624e41bc89f0800f000403b8c1d000201dc2f684ec800300140038001001a002406d80df005601f403d85550a12166c03c4009800e0014020800d000e046c00080a10016189c00286ad103e2b7c0048a0314661424240839b0b92071a006c001050e002c0508009001a09645ab8dc4801b002c00680010142001c0028009140628cc0e98d590a12207c56f816f0901003605b800080131b0c000c00b0142001c00280010012015c09980451146003402540458d4e015c3138c4522d2359c2e4858b22ce06541d481e50392086c07c86e1008e0b2c07882ea801b0014050800b0002002402b8133000e046c35388d30d5a20a43a08827100220744028ad9103e2cbc56f8627138226a44d689b312e23ee44d780eb136e198c4d690ad136e21844d7807103de026c6b3801d02f2389a004c045020e002c00080450266002400686c513b10036002800b00020114099800700121b144d381d300ca2ad45714009800e046c1f3800b0c0a028433f80051382263406c8861135226b44d9897108d2207c40e882710522b7c5978ad9154a20144008741040207147108283001226dc2f481ad0356003437491690cc20f6c03880ed01de0c82006c46910521d040064001800200ac050800b00b2015c13f4059800200ac13f80458142) (q (ReplayFast.packedGroup 5 0x2cf457387e30029001e0068001000e006c02a4007801a005c00c801d000e000400f803f053d007e00c800d002e007406880078002001c58081d90076280c4c58a330a12017c09a401d802e01dc0aa82968033005c35281c6802f1b0c006800980021c6c004400d80020014006802b00ee05241828138801b001400682368023001400083150291003600286c500961b0c00e40078002001c38d825b0d46003431b82a3101e004400a801380021c6c31b9193085a3792008c0010e360a8c31b80131c85003635181c7000e1a8c00680550022005431f800104b61c6c59e8ae70d86092c36f40158002096c38d8b3d15ce390c2bf86e30afa08f408240118002096c38d8b3d15ce127a006c0070002006c00686f50021004e000825b0e3605842bf880f047a11d457390050431004600080130161003600380010036000437a80668013091c31f8b3904962dc2003c6a3000a001c05880050489001e002802b00a21b0c004827e800b0004008800511220c8a002c0110002001c007817d062a1f0c3828077000a089402d8129024a08bc73b828d001a16e401a84f501ce207440285fb016900160088001000e003c3828005064500460008007001e05f454d82c30022067403040118002001c00787c305860c4a007c007000201440e18507112201bc11686a5001a003c4d08a2d141e27f40cd8fe4801f001c028800103862244352806f001a234c0fa85070b8208b403b86ad103e20744138adf154a20144008a7d001e15446d5400f8b2211942fc83f306ce36341fc8019090235ec53c8595005e024c0ad8df10f061e143b687c9004a033a006c6a3000f001c2e9400b826600263168001002e092c1048032800f014400080090016003418a80c70332001c1258d93025d001e005894700a20004004800d0476259c15a8e77013e001c51680370bee27f2006c00b00120144361800d00423e12006c00b001a1b0c0048051002204ba006c6c3000e0024028801f001a0a7a005c00900a2001c000800b001e08ec73b80c7056e45540c881990d86092c3538027043a1144188807f069606ea007c0070012014400a88a30d86008c0c18001109e011c07d8101160603f4125821503c6079c00780d707a232da011c015021d0086000884f008e03ec44d8b030b9500560108007001201440fe829f00020af41828343109e011c6418175070207dc17b81b501e61a9c00a88688043001c005800900a21b0c0228011114602f2008c04500020af40088d67032a092c02b40118c5a000412380490022364c125821b04123e9478a83b90c1a3f2c66384590ace0572008c00115ce0c5c1bf82a5033e) (ReplayFast.packedGroup 3 0x18001000a224400a4005801a001c004800b000a0034003828700020c543f18010800f001400380010026002600280b104620904002c007001a00140008009062a1f8c6774009801a001400081d9000e0024132896c801334bc00286c3001100360078017001a001c07082530002070c31b801a802f003c0038089001e0034003815300021c6c31b80168027019c191400d801a003e0078013000218dc00c81c300371f8c11f8ae68033003c00980010e3618dc00b8007007234c200bcc95000100560068013800e33ba006c1e9000f00040038891000200340038637101e1c6c151825b0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h52 h58 h59 h61 h64 h76 h115 h122 h123 h125
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u6 Z1069 6),Z4121,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1881,(R u52 Z2671 52)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3928 u115 115),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2138 u41 41) u58 58),Z2869⟩,⟨⟨Z622,Z3993,Z622,Z622⟩,Z1509,(R Z2326 u125 125),Z3292⟩,⟨⟨Z856,(R Z4057 u115 115),Z856,Z856⟩,Z1634,Z2430,Z3446⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3860,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u7 Z1116 7),Z4137,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1924 6),Z2771⟩,⟨⟨Z424,Z3945,Z424,Z424⟩,Z1385,(R (R Z2191 u41 41) u59 59),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u70 Z670 70),Z4009,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1529,Z2354,Z3308⟩,⟨⟨Z898,Z4073,Z898,Z898⟩,Z1707,Z2466,Z3568⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨Z1163,(R Z4153 u115 115),Z1163,Z1163⟩,(R u7 Z1973 7),Z2796⟩,⟨⟨Z474,Z3961,Z474,Z474⟩,Z1410,Z2232,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u71 Z726 71),(R Z4025 u76 76),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1552,Z2374,Z3339⟩,⟨⟨Z951,Z4089,Z951,Z951⟩,Z1746,Z2541,Z3619⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3911,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1213,Z2019,Z2823⟩,⟨⟨Z540,Z3977,Z540,Z540⟩,(R Z1478 u125 125),Z2257,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z781,Z4041,Z781,Z781⟩,Z1581,Z2392,Z3388⟩,⟨⟨Z1031,Z4105,Z1031,Z1031⟩,Z1829,(R u52 Z2652 52),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1086 70),Z4125,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1889,Z2736⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3932,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u123 Z1355 123),Z2154,Z2888⟩,⟨⟨(R Z630 u69 69),Z3997,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1513,Z2330,Z3296⟩,⟨⟨Z873,Z4061,Z873,Z873⟩,Z1638,Z2435,Z3477⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3864,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u7 Z1130 7),(R Z4141 u115 115),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1941 70),Z2782⟩,⟨⟨Z437,Z3949,Z437,Z437⟩,Z1389,(R (R Z2196 u41 41) u59 59),(R u123 (R Z3050 u115 115) 123)⟩,⟨⟨(R u70 Z677 70),Z4013,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1533,Z2359,Z3315⟩,⟨⟨Z909,Z4077,Z909,Z909⟩,Z1722,Z2472,Z3574⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3897,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1186,(R Z4157 u115 115),Z1186,Z1186⟩,(R u71 Z1988 71),Z2802⟩,⟨⟨Z490,Z3965,Z490,Z490⟩,Z1419,Z2236,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u71 Z732 71),(R Z4029 u76 76),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1564,Z2379,Z3353⟩,⟨⟨Z972,Z4093,Z972,Z972⟩,Z1757,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3633⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3916,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1292 u25 25) u58 58),Z2034,Z2835⟩,⟨⟨Z552,Z3981,Z552,Z552⟩,Z1482,Z2266,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z791 u76 76),Z4045,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1590,Z2409,Z3415⟩,⟨⟨Z1037,Z4109,Z1037,Z1037⟩,Z1840,(R u52 Z2656 52),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1095 70),Z4129,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1900 u69 69),(R Z2750 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3936,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1377,(R (R Z2164 u105 105) u122 122),(R Z2906 u116 116)⟩,⟨⟨(R u6 Z648 6),Z4001,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1518,Z2336,Z3300⟩,⟨⟨Z880,Z4065,Z880,Z880⟩,(R (R Z1661 u41 41) u49 49),(R Z2456 u64 64),Z3510⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1146 71),Z4145,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1949 70),Z2786⟩,⟨⟨Z453,Z3953,Z453,Z453⟩,Z1393,Z2224,(R u123 Z3085 123)⟩,⟨⟨(R u7 Z694 7),(R Z4017 u76 76),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1537,Z2363,Z3319⟩,⟨⟨Z921,Z4081,Z921,Z921⟩,Z1730,Z2478,Z3579⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3903 u76 76),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1196,Z4161,Z1196,Z1196⟩,(R u71 Z1999 71),Z2806⟩,⟨⟨Z512,Z3969,Z512,Z512⟩,Z1428,Z2241,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z749,Z4033,Z749,Z749⟩,Z1569,Z2383,Z3373⟩,⟨⟨Z998,Z4097,Z998,Z998⟩,Z1773,(R (R Z2593 u116 116) u122 122),Z3670⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3920,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1309,Z2048,Z2846⟩,⟨⟨Z607,Z3985,Z607,Z607⟩,Z1492,Z2276,Z3245⟩,⟨⟨(R u65 Z821 65),Z4049,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1612 u64 64),Z2414,Z3427⟩,⟨⟨Z1045,Z4113,Z1045,Z1045⟩,(R Z1848 u116 116),(R u52 Z2660 52),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1102 70),Z4133,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1918 6),Z2755⟩,⟨⟨(R u65 Z396 65),Z3941,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1381,(R (R Z2168 u105 105) u122 122),(R Z2910 u116 116)⟩,⟨⟨(R u70 Z661 70),Z4005,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1523,Z2343,Z3304⟩,⟨⟨Z889,Z4069,Z889,Z889⟩,(R (R Z1687 u105 105) u113 113),(R Z2461 u64 64),Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3878,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1153 71),Z4149,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1958,Z2791⟩,⟨⟨(R Z468 u76 76),Z3957,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1403,Z2228,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u7 Z706 7),(R Z4021 u76 76),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1541,Z2368,Z3331⟩,⟨⟨Z935,Z4085,Z935,Z935⟩,Z1741,Z2484,Z3614⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3907,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1204,Z4165,Z1204,Z1204⟩,(R u71 Z2004 71),Z2812⟩,⟨⟨(R Z524 u76 76),Z3973,(R Z524 u76 76),(R Z524 u76 76)⟩,Z1462,Z2251,Z3204⟩,⟨⟨Z758,Z4037,Z758,Z758⟩,Z1573,Z2387,Z3382⟩,⟨⟨(R Z1002 u116 116),Z4101,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R Z1798 u115 115),(R u52 Z2648 52),Z3707⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3924,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1319 u89 89) u122 122),Z2059,(R Z2855 u115 115)⟩,⟨⟨Z613,Z3989,Z613,Z613⟩,Z1500,Z2311,(R u123 Z3256 123)⟩,⟨⟨Z845,Z4053,Z845,Z845⟩,Z1621,Z2420,Z3437⟩,⟨⟨(R Z1055 u69 69),(R Z4117 u115 115),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1857,(R u52 Z2664 52),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1071 6),Z4122,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1883,(R u52 Z2673 52)⟩,⟨⟨Z315,Z3929,Z315,Z315⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2140 u41 41) u58 58),(R u52 Z2878 52)⟩,⟨⟨Z625,Z3994,Z625,Z625⟩,Z1510,(R (R Z2327 u105 105) u125 125),Z3293⟩,⟨⟨Z860,Z4058,Z860,Z860⟩,Z1635,Z2432,Z3469⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3861,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u7 Z1118 7),Z4138,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1935 70),Z2776⟩,⟨⟨Z431,Z3946,Z431,Z431⟩,Z1386,(R (R Z2193 u41 41) u59 59),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u70 Z673 70),Z4010,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1530,Z2356,Z3309⟩,⟨⟨Z902,Z4074,Z902,Z902⟩,Z1710,Z2467,Z3569⟩⟩,⟨⟨⟨Z161,Z3885,Z161,Z161⟩,⟨Z1172,(R Z4154 u115 115),Z1172,Z1172⟩,(R u7 Z1976 7),Z2797⟩,⟨⟨Z478,Z3962,Z478,Z478⟩,Z1412,Z2233,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u71 Z727 71),(R (R Z4026 u76 76) u115 115),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1561,Z2376,Z3341⟩,⟨⟨Z952,Z4090,Z952,Z952⟩,Z1748,(R u52 Z2554 52),Z3620⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3912,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1269,Z2022,Z2824⟩,⟨⟨Z548,Z3978,Z548,Z548⟩,(R (R Z1479 u89 89) u125 125),Z2260,(R Z3210 u122 122)⟩,⟨⟨(R Z786 u76 76),(R Z4042 u115 115),(R Z786 u76 76),(R Z786 u76 76)⟩,Z1584,Z2394,Z3390⟩,⟨⟨Z1032,Z4106,Z1032,Z1032⟩,Z1834,(R u52 Z2653 52),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1089 70),(R Z4126 u115 115),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1890,Z2742⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3933,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1369 u89 89),Z2156,Z2889⟩,⟨⟨(R Z631 u69 69),Z3998,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1514,Z2332,Z3297⟩,⟨⟨Z875,Z4062,Z875,Z875⟩,Z1639,Z2437,Z3479⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3866,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u71 Z1139 71),Z4142,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1944 70),Z2783⟩,⟨⟨Z440,Z3950,Z440,Z440⟩,Z1390,(R u123 Z2202 123),Z3052⟩,⟨⟨(R u70 Z679 70),Z4014,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1534,Z2360,Z3316⟩,⟨⟨Z913,Z4078,Z913,Z913⟩,Z1724,Z2473,Z3575⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3900,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1191,Z4158,Z1191,Z1191⟩,(R u71 Z1993 71),Z2803⟩,⟨⟨Z493,Z3966,Z493,Z493⟩,(R Z1422 u76 76),Z2237,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z735,(R Z4030 u76 76),Z735,Z735⟩,Z1565,Z2380,Z3357⟩,⟨⟨Z985,Z4094,Z985,Z985⟩,Z1760,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3639⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3917,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R Z1293 u25 25) u58 58),Z2042,Z2836⟩,⟨⟨Z553,Z3982,Z553,Z553⟩,Z1483,(R Z2271 u76 76),(R u123 Z3242 123)⟩,⟨⟨Z792,Z4046,Z792,Z792⟩,Z1601,Z2410,Z3417⟩,⟨⟨Z1039,Z4110,Z1039,Z1039⟩,Z1843,(R u52 Z2657 52),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1097 70),Z4130,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1901 u69 69),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3937,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1378,(R Z2165 u105 105),(R Z2907 u116 116)⟩,⟨⟨(R u6 Z650 6),Z4002,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1519,Z2340,Z3301⟩,⟨⟨Z882,Z4066,Z882,Z882⟩,(R u65 Z1670 65),Z2457,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1148 71),Z4146,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1950 70),Z2787⟩,⟨⟨Z454,Z3954,Z454,Z454⟩,Z1394,Z2225,(R u123 Z3088 123)⟩,⟨⟨(R u7 Z695 7),(R Z4018 u76 76),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1538,Z2365,Z3320⟩,⟨⟨Z925,Z4082,Z925,Z925⟩,Z1731,Z2479,Z3591⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3904 u76 76),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1198,Z4162,Z1198,Z1198⟩,(R u71 Z2000 71),Z2807⟩,⟨⟨Z516,Z3970,Z516,Z516⟩,(R Z1449 u25 25),Z2242,Z3198⟩,⟨⟨Z751,Z4034,Z751,Z751⟩,Z1570,Z2384,Z3375⟩,⟨⟨(R Z999 u116 116),Z4098,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1774,(R u52 Z2604 52),Z3689⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3921,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1312,Z2049,Z2847⟩,⟨⟨Z609,Z3986,Z609,Z609⟩,Z1493,(R Z2298 u41 41),Z3247⟩,⟨⟨(R u65 Z824 65),Z4050,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1613 u64 64),Z2416,Z3432⟩,⟨⟨Z1048,Z4114,Z1048,Z1048⟩,(R Z1849 u116 116),(R u52 Z2661 52),Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3854,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1103 70),(R Z4134 u115 115),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1920 6),Z2758⟩,⟨⟨(R u65 Z399 65),Z3942,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1382,(R Z2169 u122 122),(R Z2911 u116 116)⟩,⟨⟨(R u70 Z664 70),Z4006,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1525,Z2345,Z3305⟩,⟨⟨Z892,Z4070,Z892,Z892⟩,Z1693,Z2462,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1155 71),Z4150,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1962 7),Z2792⟩,⟨⟨(R Z469 u76 76),Z3958,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1405,Z2229,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R u71 Z714 71),(R Z4022 u76 76),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1543,Z2369,Z3333⟩,⟨⟨(R Z947 u115 115),Z4086,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1742,Z2485,Z3615⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3908,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1207,Z4166,Z1207,Z1207⟩,Z2005,Z2814⟩,⟨⟨(R Z525 u76 76),Z3974,(R Z525 u76 76),(R Z525 u76 76)⟩,Z1468,Z2252,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z760,Z4038,Z760,Z760⟩,Z1575,Z2388,Z3384⟩,⟨⟨(R Z1003 u116 116),Z4102,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1799,(R u52 Z2649 52),Z3708⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3925,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1320 u89 89) u122 122),Z2060,(R Z2857 u115 115)⟩,⟨⟨Z616,Z3990,Z616,Z616⟩,Z1505,Z2317,Z3257⟩,⟨⟨Z847,Z4054,Z847,Z847⟩,Z1625,Z2421,Z3439⟩,⟨⟨(R Z1056 u69 69),Z4118,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1876 u5 5),(R u52 Z2665 52),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1074 6),Z4123,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1884,Z2700⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3930,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1346 u25 25) u59 59),(R (R Z2141 u41 41) u58 58),(R Z2883 u64 64)⟩,⟨⟨(R Z627 u69 69),Z3995,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1511,(R (R Z2328 u105 105) u125 125),Z3294⟩,⟨⟨Z863,Z4059,Z863,Z863⟩,Z1636,Z2433,Z3470⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3862,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1127 7),Z4139,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1938 70),Z2780⟩,⟨⟨Z433,Z3947,Z433,Z433⟩,Z1387,(R (R Z2194 u41 41) u59 59),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u70 Z674 70),Z4011,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1531,Z2357,Z3310⟩,⟨⟨Z903,Z4075,Z903,Z903⟩,Z1716,Z2469,Z3570⟩⟩,⟨⟨⟨Z164,Z3886,Z164,Z164⟩,⟨Z1178,(R Z4155 u115 115),Z1178,Z1178⟩,(R u7 Z1977 7),Z2800⟩,⟨⟨Z481,Z3963,Z481,Z481⟩,Z1414,Z2234,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u71 Z729 71),(R Z4027 u76 76),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1562,Z2377,Z3351⟩,⟨⟨(R u52 Z958 52),Z4091,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1751,(R (R Z2566 u49 49) u58 58),Z3627⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3913,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1286,Z2025,Z2829⟩,⟨⟨Z550,(R Z3979 u76 76),Z550,Z550⟩,(R (R Z1480 u89 89) u125 125),Z2261,Z3211⟩,⟨⟨(R Z787 u76 76),Z4043,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1585,Z2401,Z3412⟩,⟨⟨Z1034,(R Z4107 u115 115),Z1034,Z1034⟩,Z1836,(R u52 Z2654 52),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1091 70),Z4127,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1892,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3934,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1375,Z2158,Z2895⟩,⟨⟨Z633,Z3999,Z633,Z633⟩,Z1516,Z2333,Z3298⟩,⟨⟨Z876,Z4063,Z876,Z876⟩,Z1640,Z2439,Z3498⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3867,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u71 Z1142 71),Z4143,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1946 70),Z2784⟩,⟨⟨Z442,Z3951,Z442,Z442⟩,Z1391,(R Z2218 u105 105),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z682,(R Z4015 u76 76),Z682,Z682⟩,Z1535,Z2361,Z3317⟩,⟨⟨Z916,Z4079,Z916,Z916⟩,Z1725,Z2475,Z3577⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3901,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1193,Z4159,Z1193,Z1193⟩,(R u71 Z1994 71),Z2804⟩,⟨⟨Z495,(R Z3967 u115 115),Z495,Z495⟩,(R Z1424 u76 76),Z2239,(R u61 Z3129 61)⟩,⟨⟨Z739,(R Z4031 u76 76),Z739,Z739⟩,Z1566,Z2381,Z3359⟩,⟨⟨Z988,Z4095,Z988,Z988⟩,Z1763,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3641⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3918,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1295 u58 58),Z2043,Z2840⟩,⟨⟨(R Z601 u5 5),Z3983,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1485,(R Z2272 u76 76),(R u123 Z3243 123)⟩,⟨⟨(R u1 Z795 1),Z4047,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1609 u64 64),Z2411,Z3422⟩,⟨⟨Z1041,Z4111,Z1041,Z1041⟩,(R Z1846 u116 116),(R u52 Z2658 52),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1099 70),Z4131,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1902 u69 69),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3938,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1379,(R (R Z2166 u105 105) u122 122),(R Z2908 u116 116)⟩,⟨⟨(R u6 Z651 6),(R Z4003 u115 115),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1520,Z2341,Z3302⟩,⟨⟨Z884,Z4067,Z884,Z884⟩,(R u65 Z1673 65),(R Z2458 u64 64),Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1150 71),(R Z4147 u115 115),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1951 70),Z2788⟩,⟨⟨Z457,Z3955,Z457,Z457⟩,Z1395,Z2226,Z3097⟩,⟨⟨(R u7 Z697 7),(R Z4019 u76 76),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1539,Z2366,Z3321⟩,⟨⟨Z926,Z4083,Z926,Z926⟩,Z1733,Z2482,Z3602⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3905,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1200,Z4163,Z1200,Z1200⟩,(R u71 Z2002 71),Z2808⟩,⟨⟨(R Z521 u76 76),Z3971,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1456,Z2243,Z3199⟩,⟨⟨Z752,Z4035,Z752,Z752⟩,Z1571,Z2385,Z3376⟩,⟨⟨(R Z1000 u116 116),Z4099,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R Z1796 u115 115),Z2613,Z3690⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3922,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1317 u89 89) u122 122),Z2051,(R Z2853 u115 115)⟩,⟨⟨Z610,Z3987,Z610,Z610⟩,Z1494,Z2304,(R u123 Z3254 123)⟩,⟨⟨(R u65 Z830 65),Z4051,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1619,Z2418,Z3433⟩,⟨⟨(R Z1051 u69 69),Z4115,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1850 u116 116),(R u52 Z2662 52),Z3754⟩⟩⟩,⟨⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨Z1105,Z4135,Z1105,Z1105⟩,(R u6 Z1921 6),Z2764⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3943 u76 76),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1383,Z2170,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u70 Z667 70),Z4007,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1526,Z2346,Z3306⟩,⟨⟨Z894,(R Z4071 u115 115),Z894,Z894⟩,Z1698,Z2464,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1156 71),Z4151,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1965 7),Z2793⟩,⟨⟨(R Z471 u76 76),Z3959,(R Z471 u76 76),(R Z471 u76 76)⟩,Z1406,Z2230,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R u71 Z720 71),(R Z4023 u76 76),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1544,Z2371,Z3335⟩,⟨⟨(R Z949 u115 115),Z4087,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1744,Z2486,Z3616⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3909,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1210,Z4167,Z1210,Z1210⟩,Z2011,Z2815⟩,⟨⟨Z528,Z3975,Z528,Z528⟩,(R (R Z1476 u89 89) u125 125),Z2254,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z769,Z4039,Z769,Z769⟩,Z1576,Z2389,Z3385⟩,⟨⟨Z1011,Z4103,Z1011,Z1011⟩,Z1803,(R u52 Z2650 52),Z3710⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3926,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1321 u122 122),Z2061,(R Z2858 u115 115)⟩,⟨⟨Z618,Z3991,Z618,Z618⟩,Z1506,(R (R Z2323 u105 105) u125 125),(R Z3261 u125 125)⟩,⟨⟨Z850,Z4055,Z850,Z850⟩,Z1626,Z2422,Z3441⟩,⟨⟨Z1057,Z4119,Z1057,Z1057⟩,Z1879,(R u52 Z2666 52),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3780,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u6 Z1076 6),Z4124,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1886,Z2729⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3931,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1347 u59 59),(R Z2143 u58 58),Z2887⟩,⟨⟨(R Z628 u69 69),Z3996,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1512,Z2329,Z3295⟩,⟨⟨Z872,Z4060,Z872,Z872⟩,Z1637,Z2434,Z3472⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3863,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u7 Z1129 7),Z4140,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1940 70),Z2781⟩,⟨⟨Z434,Z3948,Z434,Z434⟩,Z1388,(R Z2195 u59 59),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u70 Z676 70),Z4012,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1532,Z2358,Z3313⟩,⟨⟨Z907,Z4076,Z907,Z907⟩,Z1721,Z2470,Z3572⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3896,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1181,(R Z4156 u115 115),Z1181,Z1181⟩,(R u7 Z1978 7),Z2801⟩,⟨⟨Z484,Z3964,Z484,Z484⟩,Z1416,Z2235,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u71 Z730 71),(R Z4028 u76 76),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1563,Z2378,Z3352⟩,⟨⟨(R u52 Z967 52),Z4092,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1754,Z2586,Z3629⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3914,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1291 u25 25) u58 58),Z2028,Z2834⟩,⟨⟨Z551,(R Z3980 u76 76),Z551,Z551⟩,Z1481,Z2263,(R u61 Z3227 61)⟩,⟨⟨(R Z790 u76 76),Z4044,(R Z790 u76 76),(R Z790 u76 76)⟩,Z1587,Z2406,Z3413⟩,⟨⟨Z1035,Z4108,Z1035,Z1035⟩,Z1838,(R u52 Z2655 52),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1093 70),Z4128,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1895,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3935,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1376,Z2161,Z2901⟩,⟨⟨(R u6 Z644 6),Z4000,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1517,Z2335,Z3299⟩,⟨⟨Z878,Z4064,Z878,Z878⟩,(R u1 Z1644 1),Z2450,Z3500⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R u71 Z1144 71),Z4144,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1947 70),Z2785⟩,⟨⟨Z443,Z3952,Z443,Z443⟩,Z1392,Z2223,(R u123 Z3084 123)⟩,⟨⟨(R u7 Z691 7),(R Z4016 u76 76),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1536,Z2362,Z3318⟩,⟨⟨Z919,Z4080,Z919,Z919⟩,Z1727,Z2476,Z3578⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3902,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1194,Z4160,Z1194,Z1194⟩,(R u71 Z1997 71),Z2805⟩,⟨⟨Z496,(R Z3968 u115 115),Z496,Z496⟩,(R Z1426 u76 76),Z2240,Z3158⟩,⟨⟨Z746,Z4032,Z746,Z746⟩,Z1567,Z2382,Z3372⟩,⟨⟨Z994,(R Z4096 u115 115),Z994,Z994⟩,Z1769,(R (R Z2592 u113 113) u122 122),Z3645⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3919,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1307,Z2045,Z2841⟩,⟨⟨(R Z602 u5 5),Z3984,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1488,(R Z2274 u76 76),(R u123 Z3244 123)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4048,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R Z1610 u64 64),Z2412,Z3424⟩,⟨⟨Z1043,Z4112,Z1043,Z1043⟩,Z1847,(R u52 Z2659 52),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1100 70),Z4132,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1905,Z2753⟩,⟨⟨(R u1 Z379 1),Z3940,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1380,(R (R Z2167 u105 105) u122 122),Z2909⟩,⟨⟨(R u6 Z653 6),(R Z4004 u115 115),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1522,Z2342,Z3303⟩,⟨⟨Z886,Z4068,Z886,Z886⟩,(R u65 Z1679 65),(R Z2460 u64 64),Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1152 71),Z4148,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1952,Z2790⟩,⟨⟨Z466,Z3956,Z466,Z466⟩,Z1402,Z2227,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u7 Z703 7),(R Z4020 u76 76),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1540,Z2367,Z3328⟩,⟨⟨Z929,(R Z4084 u115 115),Z929,Z929⟩,Z1736,Z2483,Z3613⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3906,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1202,Z4164,Z1202,Z1202⟩,(R u71 Z2003 71),Z2811⟩,⟨⟨(R Z522 u76 76),Z3972,(R Z522 u76 76),(R Z522 u76 76)⟩,Z1457,Z2250,Z3200⟩,⟨⟨Z755,Z4036,Z755,Z755⟩,Z1572,Z2386,Z3380⟩,⟨⟨(R Z1001 u116 116),Z4100,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R Z1797 u115 115),(R (R Z2620 u49 49) u59 59),Z3696⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3923,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1318 u89 89) u122 122),Z2054,(R Z2854 u115 115)⟩,⟨⟨Z612,Z3988,Z612,Z612⟩,Z1496,Z2306,(R u123 Z3255 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4052,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1620,Z2419,Z3434⟩,⟨⟨(R Z1053 u69 69),Z4116,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1851 u116 116),(R u52 Z2663 52),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3859,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1110,Z4136,Z1110,Z1110⟩,(R u6 Z1923 6),Z2770⟩,⟨⟨Z421,(R Z3944 u76 76),Z421,Z421⟩,Z1384,Z2188,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u70 Z668 70),Z4008,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1528,Z2353,Z3307⟩,⟨⟨Z896,Z4072,Z896,Z896⟩,Z1701,Z2465,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3883,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1158,Z4152,Z1158,Z1158⟩,(R u7 Z1967 7),Z2794⟩,⟨⟨(R Z473 u76 76),Z3960,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1408,Z2231,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u71 Z721 71),(R Z4024 u76 76),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1547,Z2372,Z3337⟩,⟨⟨(R Z950 u115 115),Z4088,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1745,Z2487,Z3617⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3910,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1212,Z2016,Z2817⟩,⟨⟨Z534,Z3976,Z534,Z534⟩,(R (R Z1477 u89 89) u125 125),Z2255,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z775,Z4040,Z775,Z775⟩,Z1578,Z2390,Z3386⟩,⟨⟨(R Z1028 u5 5),Z4104,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u52 Z1811 52),(R u52 Z2651 52),Z3713⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3927 u115 115),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1322,Z2117,Z2859⟩,⟨⟨Z619,Z3992,Z619,Z619⟩,Z1508,(R (R Z2325 u105 105) u125 125),Z3291⟩,⟨⟨Z854,Z4056,Z854,Z854⟩,Z1628,Z2424,Z3443⟩,⟨⟨(R u6 Z1060 6),Z4120,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1880,(R u52 Z2667 52),Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
